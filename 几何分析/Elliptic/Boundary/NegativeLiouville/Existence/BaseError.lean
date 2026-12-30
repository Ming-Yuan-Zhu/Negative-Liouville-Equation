module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWAreaError
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWWeightedField

set_option doc.verso true

/-!
# 常数据微扰的共形场与面积误差

记 $`V_b(z)=\bar b z^2-b`，$`m_a(z)=(z-a)/(1-\bar a z)`。
-/

public noncomputable section

open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **给定方向的共形场参数**　$`b(a,w)=(w+a^2\bar w)/(1+|a|^2)`。 -/
@[expose] def initialField (a w : ℂ) : ℂ :=
  (w + a^2 * star w) / ((1 + ‖a‖^2 : ℝ) : ℂ)

/-- **共形场的基点值**　任取 $`a,w\in\mathbb C`，均有
$`V_{b(a,w)}(a)=-(1-|a|^2)w`。 -/
theorem kwField_initialField (a w : ℂ) :
    kwField (initialField a w) a = -(1-‖a‖^2 : ℝ) • w := by
  have h₁ : (star a * a)^2 = ((‖a‖ ^ 2 : ℝ) : ℂ)^2 := by
    rw [Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]
  have h₂ : ((1+‖a‖^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [kwField,initialField,Complex.star_def,map_div₀,map_add,map_mul,map_pow,
    Complex.conj_ofReal,Complex.real_smul,div_mul_eq_mul_div,← sub_div,div_eq_iff h₂]
  simp only [starRingEnd_apply,star_star,
    Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one]
  linear_combination w * h₁

/-- **法向和固定方向分解**　给定 $`y\in Y,\ r\in\mathbb R,\ w,z\in\mathbb C`，
有 $`(1+r^2)V_{b(ry,w)}(z)
=2r^2\operatorname{Re}(\bar y w)V_y(z)+(1-r^2)V_w(z)`。 -/
theorem initialField_decompose {y : ℂ} (hy : y ∈ Y) (r : ℝ) (w z : ℂ) :
    (1 + r^2 : ℝ) • kwField (initialField (r • y) w) z =
      (2 * r^2 * (star y * w).re) • kwField y z + (1-r^2 : ℝ) • kwField w z := by
  have hu : star y*y = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hy]
    norm_num
  have h : ((2 * (star y * w).re : ℝ) : ℂ) = star y*w + star w * y := by
    rw [← Complex.add_conj,← Complex.star_def,
      star_mul,star_star]
  have hm : (1+r^2 : ℝ) • initialField (r • y) w =
      (2*r^2*(star y*w).re) • y + (1-r^2 : ℝ) • w := by
    have hd : ((1+r^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [initialField,norm_smul,mem_sphere_zero_iff_norm.mp hy,mul_one,Real.norm_eq_abs,sq_abs,
      Complex.real_smul,mul_div_cancel₀ _ hd,Complex.real_smul,
      show 2*r^2*(star y*w).re = r^2*(2*(star y*w).re) by ring,
      Complex.real_smul,Complex.real_smul,Complex.ofReal_mul,h,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
    linear_combination -(r:ℂ)^2*w*hu
  have hl (s : ℝ) (v : ℂ) : kwField (s • v) z = s • kwField v z := by
    rw [kwField,kwField,star_smul,star_trivial,smul_mul_assoc,smul_sub]
  have ha (v b : ℂ) : kwField (v+b) z = kwField v z + kwField b z := by
    unfold kwField
    rw [star_add]
    ring
  rw [← hl,hm,ha,hl,hl]

/-- **未放大的共形场的面积误差**　若 $`y_n\in Y,\ y_n\to p,\ r_n\to1` 且
$`|r_ny_n|<1`，令 $`m_n=m_{-r_n y_n}`。对闭盘连续的实函数 $`f`，
实线性泛函场 $`D` 及 $`w\in\mathbb C`，
$`\int_D f(z)\big(D(m_n(z))[V_w(m_n(z))]-D(p)[V_w(m_n(z))]\big)\,dA(z)\to0`。 -/
theorem initial_unscaled_error {y : ℕ → ℂ} {r : ℕ → ℝ} {p : ℂ}
    (hy : ∀ n, y n ∈ Y) (hyp : Tendsto y atTop (𝓝 p))
    (hr : ∀ n, ‖r n • y n‖ < 1) (ht : Tendsto r atTop (𝓝 1))
    {f : Scalar} (hf : ContinuousOn f X) {D : ℂ → ℂ →L[ℝ] ℝ} (hd : ContinuousOn D X) (w : ℂ) :
    Tendsto (fun n ↦ ∫ z, f z * (D (mob (-(r n • y n)) z)
        (kwField w (mob (-(r n • y n)) z)) - D p (kwField w (mob (-(r n • y n)) z))) ∂area)
      atTop (𝓝 0) := by
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hyp (.of_forall hy)
  let H (z : ℂ) := D z (kwField w z) - D p (kwField w z)
  have hw : Continuous (kwField w) := by unfold kwField; fun_prop
  have hc : ContinuousOn H X := (hd.clm_apply hw.continuousOn).sub
    ((D p).continuous.comp hw).continuousOn
  have hmo (n : ℕ) : ‖-(r n • y n)‖ < 1 := by rw [norm_neg]; exact hr n
  let m (n : ℕ) := mob (-(r n • y n))
  have hm (n : ℕ) : ContinuousOn (m n) X :=
    fun z hz ↦ (mob_reg (hmo n) z hz).continuousAt.continuousWithinAt
  have hmX (n : ℕ) : MapsTo (m n) X X := fun _ hz ↦ mob_X (hmo n) hz
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  change Tendsto (fun n ↦ ∫ z, f z * H (m n z) ∂area) _ _
  rw [← integral_zero (μ := area) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B * C)
    (.of_forall fun n ↦ (int_area (hf.mul (hc.comp (hm n) (hmX n)))).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · refine .of_forall fun n ↦ ?_
    filter_upwards [area_mem] with z hz
    rw [norm_mul]
    exact mul_le_mul (hB z hz) (hC _ (hmX n hz)) (norm_nonneg _)
      ((norm_nonneg _).trans (hB _ hz))
  filter_upwards [show ∀ᵐ z ∂area, z ∈ ball (0 : ℂ) 1 from ae_restrict_mem measurableSet_ball]
    with z hz
  have hn : z ≠ -p := by
    intro he
    simpa [he,mem_sphere_zero_iff_norm.mp hp] using mem_ball_zero_iff.mp hz
  have hp' := sphere_subset_closedBall hp
  have h₁ := (hc p hp').tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨kw_normal_mob_tendsto hy hyp ht hn,.of_forall fun n ↦ hmX n (ball_subset_closedBall hz)⟩)
  have he : H p = 0 := sub_self _
  simpa only [he,mul_zero,Function.comp_def] using h₁.const_mul (f z)

/-- **共形场误差的径向分解**　设 $`y\in Y,\ 0\le r<1,\ p,w\in\mathbb C`，
$`m=m_{-ry}`。给定闭盘连续的 $`f:X\to\mathbb R` 与
$`D:X\to\mathcal L_{\mathbb R}(\mathbb C,\mathbb R)`，记
$`J_v(z)=f(z)(D(m(z))-D(p))[V_v(m(z))]`。则
$`\int_D J_{b(ry,w)}/(1-r^2)=(2r^2\operatorname{Re}(\bar y w)
\int_D J_y/(1-r^2)+\int_D J_w)/(1+r^2)`。 -/
theorem initial_integral_decompose {y : ℂ} {r : ℝ} (hy : y ∈ Y)
    (hr : 0 ≤ r) (hr' : r < 1) {f : Scalar} (hf : ContinuousOn f X)
    {D : ℂ → ℂ →L[ℝ] ℝ} (hd : ContinuousOn D X) (p w : ℂ) :
    let m := mob (-(r • y))
    let J := fun v z ↦ f z * D (m z) (kwField v (m z)) / (1-r^2) -
      f z * D p (kwField v (m z)) / (1-r^2)
    (∫ z, J (initialField (r • y) w) z ∂area) =
      (2*r^2*(star y*w).re * (∫ z, J y z ∂area) +
        ∫ z, f z * (D (m z) (kwField w (m z)) - D p (kwField w (m z))) ∂area) / (1+r^2) := by
  intro m J
  have ha : ‖-(r • y)‖ < 1 := by
    rw [norm_neg,norm_smul,Real.norm_of_nonneg hr,mem_sphere_zero_iff_norm.mp hy,mul_one]
    exact hr'
  have hm : ContinuousOn m X :=
    fun z hz ↦ (mob_reg ha z hz).continuousAt.continuousWithinAt
  have hmX : MapsTo m X X := fun _ hz ↦ mob_X ha hz
  have hV (v : ℂ) : ContinuousOn (kwField v ∘ m) X :=
    (show Continuous (kwField v) by unfold kwField; fun_prop).comp_continuousOn hm
  have hd' := hd.comp hm hmX
  have hi : Integrable (J y) area :=
    int_area (((hf.mul (hd'.clm_apply (hV y))).div_const _).sub
      ((hf.mul ((D p).continuous.comp_continuousOn (hV y))).div_const _))
  have hw : Integrable (fun z ↦ f z * (D (m z) (kwField w (m z)) -
      D p (kwField w (m z)))) area :=
    int_area (hf.mul ((hd'.clm_apply (hV w)).sub ((D p).continuous.comp_continuousOn (hV w))))
  rw [← integral_const_mul,← integral_add (hi.const_mul _) hw,← integral_div]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  let L := D (m z) - D p
  have he := congrArg L (initialField_decompose hy r w (m z))
  rw [map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
  have hL (u : ℂ) : L u = D (m z) u - D p u := rfl
  simp only [hL] at he
  have hδ : 0 < 1-r^2 := by nlinarith
  have hδ' : 0 < 1+r^2 := by positivity
  unfold J
  rw [eq_div_iff hδ'.ne']
  field_simp [hδ.ne']
  linear_combination f z * he

/-- **常数据微扰的面积误差极限**　设 $`a_n\in D,\ a_n\to p\in Y`，
$`f:X\to\mathbb R,\ D:X\to\mathcal L_{\mathbb R}(\mathbb C,\mathbb R)` 连续。
对任意 $`w\in\mathbb C`，记 $`m_n=m_{-a_n},\ b_n=b(a_n,w)`，则
$`\int_D f(z)(D(m_n(z))-D(p))[V_{b_n}(m_n(z))]/(1-|a_n|^2)\,dA(z)\to0`。 -/
theorem initial_error {a : ℕ → ℂ} {p : ℂ} (ha : ∀ n, ‖a n‖ < 1) (hp : p ∈ Y)
    (ht : Tendsto a atTop (𝓝 p)) {f : Scalar} (hf : ContinuousOn f X)
    {D : ℂ → ℂ →L[ℝ] ℝ} (hd : ContinuousOn D X) (w : ℂ) :
    Tendsto (fun n ↦ ∫ z, f z * D (mob (-a n) z)
        (kwField (initialField (a n) w) (mob (-a n) z)) / (1-‖a n‖^2) -
      f z * D p (kwField (initialField (a n) w) (mob (-a n) z)) / (1-‖a n‖^2) ∂area)
      atTop (𝓝 0) := by
  let r (n : ℕ) := ‖a n‖
  let y (n : ℕ) := if a n = 0 then p else ‖a n‖⁻¹ • a n
  have hy (n : ℕ) : y n ∈ Y := by
    unfold y
    split_ifs with h
    · exact hp
    exact mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm h)
  have he (n : ℕ) : r n • y n = a n := by
    unfold r y
    split_ifs with h
    · simp [h]
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  have hr1 : Tendsto r atTop (𝓝 1) := (mem_sphere_zero_iff_norm.mp hp) ▸ ht.norm
  have hr : ∀ᶠ n in atTop, 1/2 ≤ r n ∧ r n < 1 :=
    (hr1.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).mono fun n hn ↦ ⟨hn.le,ha n⟩
  have hyp : Tendsto y atTop (𝓝 p) := by
    have hu := (hr1.inv₀ one_ne_zero).smul ht
    rw [inv_one,one_smul] at hu
    refine hu.congr' ?_
    filter_upwards [hr] with n hn
    have hne : a n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hn.1)
    exact (ite_eq_right hne).symm
  have hnormal := kw_area_error (F := fun _ ↦ f) (G := fun _ ↦ D) hy hyp hr hr1
    (fun _ ↦ hf) hf (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      .of_forall fun _ _ _ ↦ by rwa [dist_self])
    (fun _ ↦ hd) hd (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      .of_forall fun _ _ _ ↦ by rwa [dist_self])
  have hrest := initial_unscaled_error hy hyp (r := r)
    (fun n ↦ by rw [he n]; exact ha n) hr1 hf hd w
  have hcoeff := ((hr1.pow 2).const_mul 2).mul
    (Complex.continuous_re.continuousAt.tendsto.comp (hyp.star.mul_const w))
  have hlim := ((hcoeff.mul hnormal).add hrest).div ((hr1.pow 2).const_add 1) (by norm_num)
  rw [mul_zero,add_zero,zero_div] at hlim
  refine hlim.congr (fun n ↦ ?_)
  have h := initial_integral_decompose (hy n) (r := r n) (norm_nonneg _) (ha n) hf hd p w
  dsimp only at h
  refine h.symm.trans ?_
  rw [he n]

end GeometricAnalysis.NegativeLiouville
end
