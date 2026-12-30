module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWWeightedMean

set_option doc.verso true

/-!
# 自同构拉回的法向共形场极限
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {p z : ℂ}

/-- **法向共形场在圆周的切向表示**　若 $`z\in Y,\ y\in\mathbb C`，
则 $`V_y(z)=2\operatorname{Im}(\bar y z)\,iz`。 -/
theorem kw_field_tangent (hz : z ∈ Y) (y : ℂ) :
    kwField y z = (2*(star y*z).im) • (z*Complex.I) := by
  have h₁ : star z * z = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hz]
    norm_num
  have h₂ : ((star y * z) - star (star y * z)) = (2 * (star y * z).im) • Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [← mul_smul_comm,← h₂,kwField,star_mul,star_star]
  linear_combination y * h₁

/-- **拉回切向系数**　若 $`y\in Y,z\in\mathbb C,\rho\in\mathbb R`，
则 $`\operatorname{Im}(\bar y m_{-\rho y}(z))=
(1-\rho^2)\operatorname{Im}(\bar y z)/|1+\rho\bar y z|^2`。 -/
theorem kw_mob_im {y : ℂ} (hy : y ∈ Y) (z : ℂ) (ρ : ℝ) :
    (star y * mob (-(ρ • y)) z).im =
      (1-ρ^2)*(star y*z).im/‖1+(ρ:ℂ)*(star y*z)‖^2 := by
  have h₁ : star y*y = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hy]
    norm_num
  have h₂ : star y * mob (-(ρ • y)) z =
      (star y*z+ρ)/(1+(ρ:ℂ)*(star y*z)) := by
    rw [mob,star_neg,neg_mul,sub_neg_eq_add,sub_neg_eq_add,star_smul,show star ρ = ρ from rfl,
      smul_mul_assoc,Complex.real_smul,Complex.real_smul,mul_div_assoc',mul_add,
      mul_left_comm (star y) (ρ:ℂ),h₁,mul_one]
  rw [h₂,Complex.div_im,Complex.sq_norm]
  simp only [Complex.add_im,Complex.add_re,Complex.one_im,Complex.one_re,
    Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
  ring

/-- **归一化法向场的切向表达**　取 $`y,z\in Y,\frac12\le\rho<1`，
$`m=m_{-\rho y}`，则
$`V_y(m(z))/(1-\rho^2)=2\operatorname{Im}(\bar y z)\,i m(z)/|1+\rho\bar y z|^2`。 -/
theorem kw_normal_formula {y : ℂ} {ρ : ℝ} (hy : y ∈ Y) (hz : z ∈ Y)
    (hr : 1/2 ≤ ρ ∧ ρ < 1) :
    (1-ρ^2 : ℝ)⁻¹ • kwField y (mob (-(ρ • y)) z) =
      (2*(star y*z).im/‖1+(ρ:ℂ)*(star y*z)‖^2) • (mob (-(ρ • y)) z*Complex.I) := by
  have ha : ‖-(ρ • y)‖ < 1 := by rw [norm_neg]; exact kw_radius hy hr
  have hδ : 0 < 1-ρ^2 := by nlinarith [hr.1,hr.2]
  rw [kw_field_tangent (mob_Y ha hz),kw_mob_im hy,smul_smul]
  congr 1
  rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm (2:ℝ) (1-ρ^2),inv_mul_cancel_left₀ hδ.ne']

/-- **归一化法向场的边界界**　取 $`y,z\in Y,\frac12\le\rho<1`，则
$`|V_y(m_{-\rho y}(z))|/(1-\rho^2)\le4/|z+y|`，在 $`z=-y` 时两侧约定为零。 -/
theorem kw_normal_bound {y : ℂ} {ρ : ℝ} (hy : y ∈ Y) (hz : z ∈ Y)
    (hr : 1/2 ≤ ρ ∧ ρ < 1) :
    ‖kwField y (mob (-(ρ • y)) z)‖ / (1-ρ^2) ≤ 4/dist z (-y) := by
  have ha : ‖-(ρ • y)‖ < 1 := by rw [norm_neg]; exact kw_radius hy hr
  have hδ : 0 < 1-ρ^2 := by nlinarith [hr.1,hr.2]
  have hy' : -y ∈ Y := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_neg,mem_sphere_zero_iff_norm.mp hy])
  have hd : |(star y*z).im| ≤ ‖z- -y‖ := by
    simpa only [star_neg,neg_mul,Complex.neg_im,abs_neg] using (kw_chord hy' z).1
  rw [kw_field_tangent (mob_Y ha hz),norm_smul,norm_mul (mob (-(ρ • y)) z),
    mem_sphere_zero_iff_norm.mp (mob_Y ha hz),Complex.norm_I,mul_one,mul_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos zero_lt_two,dist_eq_norm]
  have hm : (star y * mob (-(ρ • y)) z).im = jac (ρ • -y) z * (star y*z).im := by
    rw [kw_mob_im hy,jac,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hr.1] : 0 ≤ ρ),
      mem_sphere_zero_iff_norm.mp hy',mul_one,smul_neg,star_neg,neg_mul,sub_neg_eq_add,
      star_smul,show star ρ = ρ from rfl,
      smul_mul_assoc,Complex.real_smul,div_mul_eq_mul_div]
  have hj := jac_pos (kw_radius hy' hr) (sphere_subset_closedBall hz)
  rw [hm,abs_mul,abs_of_pos hj]
  rcases (norm_nonneg (z- -y)).eq_or_lt with he|he
  · rw [← he] at hd ⊢
    rw [le_antisymm hd (abs_nonneg _)]
    simp
  rw [div_le_div_iff₀ hδ he]
  calc
    _ ≤ 2*(jac (ρ • -y) z * ‖z- -y‖) * ‖z- -y‖ := by gcongr
    _ = 2*(‖z- -y‖^2 * jac (ρ • -y) z) := by ring
    _ ≤ _ := by linarith [kw_radius_bound hy' hz hr]

variable {y : ℕ → ℂ} {ρ : ℕ → ℝ}

/-- **退化自同构的极限分母非零**　若 $`p\in Y,z\ne-p`，
则 $`1+\bar p z\ne0`。 -/
theorem kw_mob_den (hp : p ∈ Y) (hne : z ≠ -p) : 1+star p*z ≠ 0 := by
  have h₁ : star p*p = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hp]
    norm_num
  intro he
  apply hne
  linear_combination p*he - z*h₁

/-- **退化自同构的去点极限**　若 $`y_n\in Y`，$`y_n\to p`，$`\rho_n\to1`，
则每个 $`z\in\mathbb C\setminus\{-p\}` 满足 $`m_{-\rho_n y_n}(z)\to p`。 -/
theorem kw_normal_mob_tendsto (hy : ∀ n, y n ∈ Y) (hp : Tendsto y atTop (𝓝 p))
    (hr1 : Tendsto ρ atTop (𝓝 1)) (hne : z ≠ -p) :
    Tendsto (fun n ↦ mob (-(ρ n • y n)) z) atTop (𝓝 p) := by
  have h₀ : p ∈ Y := isClosed_sphere.mem_of_tendsto hp (.of_forall hy)
  have h₁ : star p*p = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp h₀]
    norm_num
  have h₂ : 1 - star (-p)*z ≠ 0 := by
    rw [star_neg,neg_mul,sub_neg_eq_add]
    exact kw_mob_den h₀ hne
  have he : mob (-p) z = p := by
    rw [mob,div_eq_iff h₂,star_neg]
    linear_combination -z*h₁
  have ht : Tendsto (fun n ↦ -(ρ n • y n)) atTop (𝓝 (-p)) := by
    simpa using (hr1.smul hp).neg
  rw [← he]
  exact (ht.const_sub z).div ((ht.star.mul_const z).const_sub 1) h₂

/-- **法向共形场的归一化极限沿切向**　若 $`y_n\in Y,\ y_n\to p`，
$`\rho_n\to1` 且最终 $`\frac12\le\rho_n<1`，则对任意 $`z\in Y\setminus\{-p\}`，
$`V_{y_n}(m_{-\rho_n y_n}(z))/(1-\rho_n^2)\to
2\operatorname{Im}(\bar pz)\,ip/|1+\bar pz|^2`。 -/
theorem kw_normal_tendsto (hy : ∀ n, y n ∈ Y) (hp : Tendsto y atTop (𝓝 p))
    (hr : ∀ᶠ n in atTop, 1/2 ≤ ρ n ∧ ρ n < 1)
    (hr1 : Tendsto ρ atTop (𝓝 1)) (hz : z ∈ Y) (hne : z ≠ -p) :
    Tendsto (fun n ↦ (1-ρ n^2 : ℝ)⁻¹ • kwField (y n) (mob (-(ρ n • y n)) z))
      atTop (𝓝 ((2*(star p*z).im/‖1+star p*z‖^2) • (p*Complex.I))) := by
  have h₀ : p ∈ Y := isClosed_sphere.mem_of_tendsto hp (.of_forall hy)
  have h₁ := hp.star.mul_const z
  have h₂ : Tendsto (fun n ↦ 1+(ρ n:ℂ)*(star (y n)*z)) atTop (𝓝 (1+star p*z)) := by
    simpa only [Complex.ofReal_one,one_mul,Function.comp_apply] using
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hr1).mul h₁).const_add 1)
  have h₃ := Complex.continuous_im.continuousAt.tendsto.comp h₁
  have h₄ := (h₃.const_mul 2).div (h₂.norm.pow 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (kw_mob_den h₀ hne)))
  refine (h₄.smul ((kw_normal_mob_tendsto hy hp hr1 hne).mul_const Complex.I)).congr' ?_
  filter_upwards [hr] with n hn
  exact (kw_normal_formula (hy n) hz hn).symm

/-- **消去切向分量的法向场极限**　设 $`D` 是闭盘上的连续实线性泛函场，
$`D_p[ip]=0`，$`y_n\in Y,\ y_n\to p`，$`\rho_n\to1` 且最终
$`1/2\le\rho_n<1`。令 $`m_n=m_{-\rho_ny_n}`，则对任意 $`z\in Y\setminus\{-p\}`，
$`D_{m_n(z)}[V_{y_n}(m_n(z))]/(1-\rho_n^2)\to 0`。 -/
theorem kw_normal_apply_tendsto {D : ℂ → ℂ →L[ℝ] ℝ} (hc : ContinuousOn D X)
    (hd : D p (p*Complex.I) = 0)
    (hy : ∀ n, y n ∈ Y) (hp : Tendsto y atTop (𝓝 p))
    (hr : ∀ᶠ n in atTop, 1/2 ≤ ρ n ∧ ρ n < 1)
    (hr1 : Tendsto ρ atTop (𝓝 1)) (hz : z ∈ Y) (hne : z ≠ -p) :
    Tendsto (fun n ↦ D (mob (-(ρ n • y n)) z) (kwField (y n) (mob (-(ρ n • y n)) z)) /
      (1-ρ n^2)) atTop (𝓝 0) := by
  have h₀ : p ∈ Y := isClosed_sphere.mem_of_tendsto hp (.of_forall hy)
  have hm := kw_normal_mob_tendsto hy hp hr1 hne
  have hv := kw_normal_tendsto hy hp hr hr1 hz hne
  have he : ∀ᶠ n in atTop, mob (-(ρ n • y n)) z ∈ X := by
    filter_upwards [hr] with n hn
    exact mob_X (by rw [norm_neg]; exact kw_radius (hy n) hn) (sphere_subset_closedBall hz)
  have hD := (hc p (sphere_subset_closedBall h₀)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hm,he⟩)
  have hct : Continuous (fun x : (ℂ →L[ℝ] ℝ) × ℂ ↦ x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  have ht := hct.continuousAt.tendsto.comp (hD.prodMk_nhds hv)
  simp only [Function.comp_def,map_smul,hd,mul_zero,smul_eq_mul] at ht
  simpa only [div_eq_inv_mul] using ht

end GeometricAnalysis.NegativeLiouville
end
