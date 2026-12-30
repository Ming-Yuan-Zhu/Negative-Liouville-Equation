module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWGeneral
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathFamily

set_option doc.verso true

/-!
# 保势路径在退化参数端点的切向爆破条件
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K H G v : Scalar} {p : ℂ} {c a r : ℝ} {t : ℕ → ℝ}

/-- **保势路径的两个导数**　设 $`K,H,G` 在闭盘每点附近为 $`C^1`，
$`r,a,c\in\mathbb R`，$`z\in X`，$`w\in\mathbb C`。
则 $`DK_r(z)[w]=r(DK_z[w]-(1-r)DG_z[w])`，
$`DH_r(z)[w]=rDH_z[w]`。 -/
theorem kw_path_derivatives (hK : Test K) (hH : Test H) (hG : Test G)
    (c a r : ℝ) {z : ℂ} (hz : z ∈ X) (w : ℂ) :
    fderiv ℝ (pathK c a K G r) z w =
      r*(fderiv ℝ K z w - (1-r)*fderiv ℝ G z w) ∧
    fderiv ℝ (pathH c H r) z w = r*fderiv ℝ H z w := by
  have hk := (((hK z hz).differentiableAt one_ne_zero).hasFDerivAt.const_mul r).const_add
    ((1-r)*(a^2-2*a*c))
  have hg := ((hG z hz).differentiableAt one_ne_zero).hasFDerivAt.const_mul (r*(1-r))
  have hh := (((hH z hz).differentiableAt one_ne_zero).hasFDerivAt.const_mul r).const_add
    ((1-r)*c)
  constructor
  · unfold pathK
    erw [(hk.sub hg).fderiv]
    change r*fderiv ℝ K z w - r*(1-r)*fderiv ℝ G z w = _
    ring
  · unfold pathH
    erw [hh.fderiv]
    rfl

/-- **保势路径上的消参矩恒等式**　设 $`K,H,G` 在闭盘每点附近为 $`C^1`，
$`c,a,r\in\mathbb R` 且 $`r\ne0`。若弱解 $`u` 的内部曲率为 $`K_r`，
$`K_r\le0` 在闭盘成立，且边界曲率在圆周上等于 $`H_r`，则对任一共形场
$`V_w` 有 $`\int_D(DK[V_w]-(1-r)DG[V_w])e^u\,dA=
-2\int_Y DH[V_w]e^{u/2}\,ds`。 -/
theorem Solution.kw_path (u : Solution) (hK : Test K) (hH : Test H) (hG : Test G)
    (hr : r ≠ 0) (hk : u.K = pathK c a K G r) (hh : EqOn u.h (pathH c H r) Y)
    (hn : ∀ z ∈ X, u.K z ≤ 0) (w : ℂ) :
    (∫ z, (kwDir K w z - (1-r)*kwDir G w z)*exp (u.u z) ∂area) =
      -2*(∫ z, kwDir H w z * exp (u.u z / 2) ∂ds) := by
  have hK' : Test u.K := by
    rw [hk]
    exact fun z hz ↦ (contDiffAt_const.add (contDiffAt_const.mul (hK z hz))).sub
      (contDiffAt_const.mul (hG z hz))
  have hH' : Test (pathH c H r) :=
    fun z hz ↦ contDiffAt_const.add (contDiffAt_const.mul (hH z hz))
  have hw := u.kw_general hK' hH' hn hh w
  rw [hk] at hw
  apply (mul_right_inj' hr).mp
  rw [← integral_const_mul,mul_left_comm r (-2),← integral_const_mul]
  refine Eq.trans ?_ (hw.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [area_mem] with z hz
    simp only [kwDir,← mul_assoc,(kw_path_derivatives hK hH hG c a r hz (kwField w z)).1]
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [ds_mem] with z hz
    rw [kwDir,(kw_path_derivatives hK hH hG c a r (sphere_subset_closedBall hz) _).2,
      mul_assoc,kwDir]

/-- **保势路径的一阶关系**　设 $`c<a<2c`，$`K,H,G` 在闭盘各点附近为
$`C^1`，$`p\in Y`，$`K(p)<0`，$`\sqrt{|K(p)|}<H(p)`，且 $`G` 在
$`p` 附近等于二次修正。给定 $`r\in(0,1]`，记 $`P_r=(1-r)a+r\Phi`，
$`H_r=(1-r)c+rH`。则对 $`w\in\mathbb C`，
$`DK_p[w]-(1-r)DG_p[w]+2P_r(p)DH_p[w]=2(P_r(p)-H_r(p))D\Phi_p[w]`。 -/
theorem kw_path_relation (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hH : Test H) (hG : Test G)
    (hp : p ∈ Y) (hk : K p < 0) (hh : √|K p| < H p)
    (he : G =ᶠ[𝓝 p] pathCorrection c a K H) (hr : r ∈ Ioc 0 1) (w : ℂ) :
    fderiv ℝ K p w - (1-r)*fderiv ℝ G p w +
      2*pathH a (Phi K H) r p * fderiv ℝ H p w =
      2*(pathH a (Phi K H) r p - pathH c H r p)*fderiv ℝ (Phi K H) p w := by
  have hr' : r ∈ Icc 0 1 := ⟨hr.1.le,hr.2⟩
  have hx := sphere_subset_closedBall hp
  have hu := gradient_path hca hac hr' (hK p hx).continuousAt (hH p hx).continuousAt
    hk hh he
  have hK' : Test (pathK c a K G r) :=
    fun z hz ↦ (contDiffAt_const.add (contDiffAt_const.mul (hK z hz))).sub
      (contDiffAt_const.mul (hG z hz))
  have hH' : Test (pathH c H r) :=
    fun z hz ↦ contDiffAt_const.add (contDiffAt_const.mul (hH z hz))
  obtain ⟨hk',hh',hp'⟩ := path_branch hca hac hr' hk hh he.eq_of_nhds
  have hd := (Phi_bounds hk' hh').1
  have h₁ := congrArg (fun v ↦ inner ℝ v w) hu
  obtain ⟨h₂,h₃⟩ := kw_path_derivatives hK hH hG c a r hx w
  rw [gradient_Phi ((hH' p hx).differentiableAt one_ne_zero)
    ((hK' p hx).differentiableAt one_ne_zero) hd,inner_add_left,real_inner_smul_left,
    inner_add_left,real_inner_smul_left,inner_gradient_left,inner_gradient_left,
    real_inner_smul_left,inner_gradient_left,h₂,h₃] at h₁
  have h₄ := sqrt_pos.mpr hd
  rw [← hp',Phi]
  apply (mul_right_inj' hr.1.ne').mp
  field_simp at h₁
  linarith

/-- **保势路径消参后的一阶关系延至端点**　设 $`c<a<2c`，
$`K,H,G` 在闭盘各点附近为 $`C^1`，$`p\in Y`，$`K(p)<0`，
$`\sqrt{|K(p)|}<H(p)`，且 $`G` 在 $`p` 附近等于二次修正。对任意实数
$`r`，记 $`P_r=(1-r)a+r\Phi`，$`H_r=(1-r)c+rH`，则任意 $`w\in\mathbb C` 有
$`DK_p[w]-(1-r)DG_p[w]+2P_r(p)DH_p[w]=2(P_r(p)-H_r(p))D\Phi_p[w]`。 -/
theorem kw_path_affine_relation (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hH : Test H) (hG : Test G)
    (hp : p ∈ Y) (hk : K p < 0) (hh : √|K p| < H p)
    (he : G =ᶠ[𝓝 p] pathCorrection c a K H) (r : ℝ) (w : ℂ) :
    fderiv ℝ K p w - (1-r)*fderiv ℝ G p w +
      2*pathH a (Phi K H) r p * fderiv ℝ H p w =
      2*(pathH a (Phi K H) r p - pathH c H r p)*fderiv ℝ (Phi K H) p w := by
  have h₁ := kw_path_relation hca hac hK hH hG hp hk hh he
    (show (1:ℝ) ∈ Ioc 0 1 by simp) w
  have h₂ := kw_path_relation hca hac hK hH hG hp hk hh he
    (show (1:ℝ)/2 ∈ Ioc 0 1 by constructor <;> norm_num) w
  unfold pathH at *
  linear_combination (2*r-1)*h₁ + (2-2*r)*h₂

/-- **保势路径的超临界爆破点切向必要条件，包括退化极限**　设 $`c<a<2c`，
$`K,H,G` 在闭盘各点附近为 $`C^1`，$`0<t_n\le1` 且
$`t_n\to r\in[0,1]`。设弱解列的内部、边界曲率分别为 $`K_{t_n}`、
$`H_{t_n}|_Y`，且在闭盘和圆周 $`C^1` 收敛至 $`K_r<0,H_r>0`。
若 $`p\in S_1`，$`K(p)<0`，$`\sqrt{|K(p)|}<H(p)`，
且 $`G` 在 $`p` 附近等于二次修正，则 $`D\Phi_p[ip]=0`。 -/
theorem kw_path_tangent (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hH : Test H) (hG : Test G)
    (ht : ∀ n, t n ∈ Ioc 0 1) (hr : r ∈ Icc 0 1) (ht' : Tendsto t atTop (𝓝 r))
    (hsk : ∀ n, (s n).K = pathK c a K G (t n))
    (hsh : ∀ n, EqOn (s n).h (pathH c H (t n)) Y)
    (cv : Converges s (pathK c a K G r) (pathH c H r))
    (hp : p ∈ S₁ s (pathK c a K G r) (pathH c H r))
    (hk : K p < 0) (hh : √|K p| < H p)
    (he : G =ᶠ[𝓝 p] pathCorrection c a K H) :
    fderiv ℝ (Phi K H) p (p * Complex.I) = 0 := by
  obtain ⟨σ,y,v,hσ,hl⟩ := extract_peak_limit cv hp.1
  have hp' : p ∈ S₁ (s ∘ σ) (pathK c a K G r) (pathH c H r) :=
    ⟨S_subseq hσ hp.1,hp.2⟩
  obtain ⟨ha,hq,_⟩ := hl.kw_quantization (cv.subseq hσ) hp'
  obtain ⟨b,hb⟩ := hl.pulled_upper (cv.subseq hσ) hp'
  let w := p * Complex.I
  let D := fun u z ↦ kwDir K w z - (1-u)*kwDir G w z
  have hD : ContinuousOn ↿D (Icc (0:ℝ) 1 ×ˢ X) := by
    have h₁ : ContinuousOn (fun x : ℝ × ℂ ↦ kwDir K w x.2) (Icc 0 1 ×ˢ X) :=
      (kw_deriv_cont hK w).comp continuousOn_snd fun _ hx ↦ hx.2
    have h₂ : ContinuousOn (fun x : ℝ × ℂ ↦ kwDir G w x.2) (Icc 0 1 ×ˢ X) :=
      (kw_deriv_cont hG w).comp continuousOn_snd fun _ hx ↦ hx.2
    exact h₁.sub ((continuousOn_const.sub continuousOn_fst).mul h₂)
  have hd (u : ℝ) : ContinuousOn (D u) X :=
    (kw_deriv_cont hK w).sub (continuousOn_const.mul (kw_deriv_cont hG w))
  have hu := path_uniform (f := D) (isCompact_closedBall _ _) hD
    (t := t ∘ σ) (fun n ↦ ⟨(ht (σ n)).1.le,(ht (σ n)).2⟩) hr (ht'.comp hσ.tendsto_atTop)
  have hA := hl.kw_area hb (fun n ↦ hd (t (σ n))) (hd r) hu
  have hL : ContinuousOn (kwDir H w) Y := (kw_deriv_cont hH w).mono sphere_subset_closedBall
  have hB := hl.kw_length hb (F := fun _ ↦ kwDir H w) (fun _ ↦ hL) hL
    (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      .of_forall fun _ _ _ ↦ by simpa using hε)
  have hm : D r p * (∫ z, exp (v z) ∂area) =
      -2*(kwDir H w p * ∫ z, exp (v z / 2) ∂ds) := by
    obtain ⟨d,_,hd',_,hs⟩ := (cv.subseq hσ).signed_bounds
    refine tendsto_nhds_unique hA ((hB.const_mul (-2)).congr' ?_)
    filter_upwards [hs] with n hn
    exact ((s (σ n)).kw_path hK hH hG (ht (σ n)).1.ne' (hsk _) (hsh _)
      (fun z hz ↦ neg_nonneg.mp (hd'.le.trans (hn.1 z hz).1)) w).symm
  have hi : (star w*p).im = -1 := by
    have h₁ : star p * p = 1 := by
      rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hp.2.1]
      norm_num
    rw [show w = p * Complex.I from rfl,star_mul,mul_assoc,h₁,mul_one,
      show star Complex.I = -Complex.I from Complex.conj_I]
    simp
  obtain ⟨hneg,hge,hphi⟩ := path_branch hca hac hr hk hh he.eq_of_nhds
  rw [hphi] at hq
  unfold D at hm
  rw [kwDir_boundary _ hp.2.1,kwDir_boundary _ hp.2.1,kwDir_boundary _ hp.2.1,hi,← hq] at hm
  have h₁ : kwTang K p - (1-r)*kwTang G p + 2*pathH a (Phi K H) r p*kwTang H p = 0 := by
    apply (mul_left_inj' ha.ne').mp
    linarith
  have h₂ : pathH c H r p < pathH a (Phi K H) r p := by
    rw [← hphi]
    exact (Phi_bounds hneg hge).2.1
  have h₃ := kw_path_affine_relation hca hac hK hH hG hp.2.1 hk hh he r (p * Complex.I)
  unfold kwTang at h₁
  rw [h₁] at h₃
  exact (mul_eq_zero.mp h₃.symm).resolve_left (mul_pos zero_lt_two (sub_pos.mpr h₂)).ne'

end GeometricAnalysis.NegativeLiouville
end
