module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.DiskSingleton
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWGeneralCoef
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathBlend
import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.CoefficientExtension

set_option doc.verso true

/-!
# 一般负曲率的峰质量与边界势的切向位置条件
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h H v : Scalar} {p : ℂ} {y : ℕ → ℂ} {G : ℕ → Scalar}

/-- **超临界峰极限的面积和边长**　设圆盘弱解列的系数在闭盘和圆周
$`C^1` 收敛至 $`K<0,h>0`，$`p\in S_1`，在 $`p` 有去点峰极限 $`v`。
记 $`A=\int_D e^v\,dA`，$`L=\int_Y e^{v/2}\,ds` 和
$`P=h(p)+\sqrt{h(p)^2+K(p)}`。则 $`A>0`，$`PA=L`，且
$`\sqrt{h(p)^2+K(p)}\,L=2\pi`。 -/
theorem PeakLimit.kw_quantization (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    (hp : p ∈ S₁ s K h) :
    0 < (∫ z, exp (v z) ∂area) ∧
    Phi K h p * (∫ z, exp (v z) ∂area) = (∫ z, exp (v z / 2) ∂ds) ∧
    √((h p)^2+K p) * (∫ z, exp (v z / 2) ∂ds) = 2*π := by
  obtain ⟨r,L,hr,hL⟩ := supercritical_local_bound cv hp
  have hk := cv.neg p hp.1.1
  have hs : √|K p| < h p := by
    simpa using (lt_div_iff₀ (sqrt_pos.mpr (abs_pos.mpr hk.ne))).mp hp.2.2
  obtain ⟨_,_,d⟩ := hl.development hp.2.1 hk hs
  have hi := (hl.length_of_local hr (C := L) (hL.mono fun _ h ↦ h.2)).1
  obtain ⟨_,hb⟩ := d.bounded hi
  have hb' := bounded_core_mass d.boundary hl.reg hb hl.weak
  have he := d.kw_area_ratio hi
  rw [integral_const_mul,integral_const_mul,abs_of_neg hk] at hb'
  rw [abs_of_neg hk,sub_neg_eq_add] at he
  have h₁ : Phi K h p * (∫ z, exp (v z) ∂area) = ∫ z, exp (v z / 2) ∂ds := he
  have h₂ : √((h p)^2+K p) * (∫ z, exp (v z / 2) ∂ds) = 2*π := by
    rw [← he] at hb' ⊢
    have h₃ := congrArg (fun x ↦ x * (∫ z, exp (v z) ∂area)) (sq_sqrt (Phi_bounds hk hs).1.le)
    linear_combination hb' + h₃
  refine ⟨?_,h₁,h₂⟩
  rw [← h₁,← mul_assoc] at h₂
  have h₄ := (cv.pos p hp.2.1).trans (Phi_bounds hk hs).2.1
  exact pos_of_mul_pos_right ((by positivity : 0 < 2*π).trans_eq h₂.symm)
    (mul_nonneg (sqrt_nonneg _) h₄.le)

/-- **峰极限的曲率矩恒等式**　设圆盘弱解列的系数在闭盘和圆周
$`C^1` 收敛至 $`K<0,h>0`，$`p\in S_1`，在 $`p` 有去点峰极限 $`v`。
设 $`K_n,K,G_n,H` 在闭盘各点附近为 $`C^1`，
且 $`G_n=h_n,H=h` 于圆周。则对任意 $`a\in\mathbb C`，
$`DK_p[V_a(p)]\int_D e^v=-2DH_p[V_a(p)]\int_Y e^{v/2}`。 -/
theorem PeakLimit.kw_moment (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    (hp : p ∈ S₁ s K h) (hk : ∀ n, Test (s n).K) (hK : Test K)
    (hg : ∀ n, Test (G n)) (hH : Test H)
    (hG : ∀ n, EqOn (s n).h (G n) Y) (hh : EqOn h H Y) (a : ℂ) :
    kwDir K a p * (∫ z, exp (v z) ∂area) =
      -2*(kwDir H a p * ∫ z, exp (v z / 2) ∂ds) := by
  obtain ⟨b,hb⟩ := hl.pulled_upper cv hp
  have h₁ := hl.kw_area hb (fun n ↦ kw_deriv_cont (hk n) a)
    (kw_deriv_cont hK a) (cv.kw_K hk hK a)
  have h₂ := hl.kw_length hb
    (fun n ↦ (kw_deriv_cont (hg n) a).mono sphere_subset_closedBall)
    ((kw_deriv_cont hH a).mono sphere_subset_closedBall) (cv.kw_h hg hH hG hh a)
  obtain ⟨c,_,hc,_,hs⟩ := cv.signed_bounds
  refine tendsto_nhds_unique h₁ ((h₂.const_mul (-2)).congr' ?_)
  filter_upwards [hs] with n hn
  exact ((s n).kw_general (hk n) (hg n)
    (fun z hz ↦ neg_nonneg.mp (hc.le.trans (hn.1 z hz).1)) (hG n) a).symm

/-- **用环境导数表示的切向恒等式**　考虑系数在闭盘和圆周
$`C^1` 收敛至 $`K<0,h>0` 的任意圆盘弱解列。设 $`K_n,K,H` 在闭盘各点
附近为 $`C^1`，$`H=h` 于圆周。
则对每个 $`p\in S_1`，势函数 $`\Phi=H+\sqrt{H^2+K}`
满足 $`D\Phi_p[ip]=0`。 -/
theorem kw_general_tangent_of_extensions (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    (hk : ∀ n, Test (s n).K) (hK : Test K) (hH : Test H) (hh : EqOn h H Y) :
    fderiv ℝ (Phi K H) p (p * Complex.I) = 0 := by
  choose G hg hG' using fun n ↦ extend_circle_c1 (s n).regh
  obtain ⟨σ,y,v,hσ,hl⟩ := extract_peak_limit cv hp.1
  have hp' : p ∈ S₁ (s ∘ σ) K h := ⟨S_subseq hσ hp.1,hp.2⟩
  obtain ⟨ha,he,_⟩ := hl.kw_quantization (cv.subseq hσ) hp'
  have hw := hl.kw_moment (cv.subseq hσ) hp' (fun n ↦ hk (σ n)) hK
    (fun n ↦ hg (σ n)) hH (fun n ↦ hG' (σ n)) hh (p * Complex.I)
  have hi : (star (p*Complex.I)*p).im = -1 := by
    have h₁ : star p * p = 1 := by
      rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hp.2.1]
      norm_num
    rw [star_mul,mul_assoc,h₁,mul_one,show star Complex.I = -Complex.I from Complex.conj_I]
    simp
  rw [kwDir_boundary _ hp.2.1,kwDir_boundary _ hp.2.1,hi,← he] at hw
  have hk' := cv.neg p hp.1.1
  have hs : √|K p| < h p := by
    simpa using (lt_div_iff₀ (sqrt_pos.mpr (abs_pos.mpr hk'.ne))).mp hp.2.2
  have h₁ : 0 < (H p)^2+K p := by rw [← hh hp.2.1]; exact (Phi_bounds hk' hs).1
  have h₂ : kwTang K p + 2 * Phi K H p * kwTang H p = 0 := by
    apply (mul_left_inj' ha.ne').mp
    rw [zero_mul,Phi,← hh hp.2.1]
    unfold Phi at hw
    linarith
  rw [← inner_gradient_left,gradient_Phi ((hH _ hp.1.1).differentiableAt one_ne_zero)
    ((hK _ hp.1.1).differentiableAt one_ne_zero) h₁,inner_add_left,real_inner_smul_left,
    inner_add_left,real_inner_smul_left,inner_gradient_left,inner_gradient_left]
  unfold kwTang Phi at h₂
  have h₃ := sqrt_pos.mpr h₁
  field_simp
  linarith

/-- **超临界爆破点的切向必要条件**　若系数在闭盘和圆周分别一阶收敛，且
爆破点处的测地曲率严格大于高斯曲率绝对值的平方根，则边界势沿正向单位
切向量的导数存在且为零。只使用原系数在圆周上的值。 -/
theorem kw_general_tangent (cv : Converges s K h) (hp : p ∈ S₁ s K h) :
    HasDerivAt (fun θ : ℝ ↦ Phi K h (p * circleMap 0 1 θ)) 0 0 := by
  obtain ⟨F, hF, eF⟩ := fixed_extension cv.regK
  obtain ⟨H, hH, eH⟩ := extend_circle_c1 cv.regh
  choose G hG eG using fun n ↦ fixed_extension (s n).regK
  let t := fun n ↦ (s n).withK (eG n)
  have ht : Converges t F h := cv.withK eF eG
  have hp' : p ∈ S₁ t F h := by
    refine ⟨hp.1, hp.2.1, ?_⟩
    simpa only [ratio, eF hp.1.1] using hp.2.2
  have htan := kw_general_tangent_of_extensions ht hp' hG hF hH eH
  have hk := ht.neg p hp.1.1
  have hgap : √|F p| < h p := by
    simpa only [one_mul] using (lt_div_iff₀ (sqrt_pos.mpr (abs_pos.mpr hk.ne))).mp hp'.2.2
  have hpos : 0 < (H p)^2 + F p := by
    rw [← eH hp.2.1]
    exact (Phi_bounds hk hgap).1
  let γ : ℝ → ℂ := fun θ ↦ p * circleMap 0 1 θ
  have dγ : HasDerivAt γ (p * Complex.I) 0 := by
    simpa [γ, circleMap] using (hasDerivAt_circleMap 0 1 0).const_mul p
  have dΦ : HasFDerivAt (Phi F H) (fderiv ℝ (Phi F H) p) (γ 0) := by
    rw [show γ 0 = p by simp [γ, circleMap]]
    exact ((smooth_Phi (hH p hp.1.1) (hF p hp.1.1) hpos).differentiableAt
      one_ne_zero).hasFDerivAt
  refine ((dΦ.comp_hasDerivAt 0 dγ).congr_deriv htan).congr_of_eventuallyEq ?_
  refine Filter.Eventually.of_forall fun θ ↦ ?_
  have hy : γ θ ∈ Y := by
    rw [mem_sphere_zero_iff_norm]
    simp [γ, norm_circleMap_zero, mem_sphere_zero_iff_norm.mp hp.2.1]
  change Phi K h (γ θ) = Phi F H (γ θ)
  simp only [Phi, eH hy, eF (sphere_subset_closedBall hy)]

/-- **定理二：无 Morse 指数上界的爆破二择一**　固定一列解。若存在爆破点，
则所有爆破点均为临界点且总面积趋于无穷，或仅有一个超临界爆破点，
总面积有界，边界势在该点切向导数为零，解在该点外局部一致趋于负无穷。 -/
theorem blowup_dichotomy (cv : Converges s K h) (hs : (S s).Nonempty) :
    (S s = S₀ s K h ∧ Tendsto (fun n ↦ (s n).volumeOn X) atTop atTop) ∨
    (∃ p ∈ S₁ s K h, S s = {p} ∧
      BddAbove (range fun n ↦ (s n).volumeOn X) ∧
      HasDerivAt (fun θ : ℝ ↦ Phi K h (p * circleMap 0 1 θ)) 0 0 ∧
      ∀ δ > 0, ∀ M : ℝ, ∀ᶠ n in atTop, ∀ z ∈ X, δ ≤ dist z p → (s n).u z < M) := by
  by_cases h₁ : (S₁ s K h).Nonempty
  · obtain ⟨hb, _, he, p, hsingle⟩ := disk_singleton_without_index cv h₁
    have hp : p ∈ S₁ s K h := by rw [← he, hsingle]; exact mem_singleton _
    exact Or.inr ⟨p, hp, hsingle, hb, kw_general_tangent cv hp,
      fun _ hδ M ↦ supercritical_exterior_low cv hp hδ M⟩
  · have he : S s = S₀ s K h := by
      rw [blowup_split cv, Set.not_nonempty_iff_eq_empty.mp h₁, union_empty]
    obtain ⟨p, hp⟩ := hs
    exact Or.inl ⟨he, volume_diverges_of_S₀ cv (he ▸ hp : p ∈ S₀ s K h)⟩

end GeometricAnalysis.NegativeLiouville
end
