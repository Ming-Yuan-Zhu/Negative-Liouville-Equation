module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWKernel
public import «几何分析».Elliptic.Boundary.NegativeLiouville.MobiusArea
import TauCeti.MeasureTheory.Integral.NormRpow

set_option doc.verso true

/-!
# Kazdan–Warner 法向矩的面积误差
-/

public noncomputable section

open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {z y : ℂ} {ρ : ℝ}

/-- **单位圆旋转保持面积积分**　对 $`y\in Y` 与 $`f\in C(X)` 有
$`\int_D f(yz)\,dA(z)=\int_D f\,dA`。 -/
theorem kw_rotate_area (hy : y ∈ Y) {f : Scalar} (hf : ContinuousOn f X) :
    (∫ z, f (y*z) ∂area) = ∫ z, f z ∂area := by
  have h := mem_sphere_zero_iff_norm.mp hy
  have hn : y ≠ 0 := norm_pos_iff.mp (h.symm ▸ zero_lt_one)
  have hb : BijOn (fun z ↦ y*z) (ball 0 1) (ball 0 1) := by
    refine ⟨fun z hz ↦ ?_,fun _ _ _ _ he ↦ mul_left_cancel₀ hn he,?_⟩
    · simpa [mem_ball_zero_iff,norm_mul,h] using hz
    intro z hz
    exact ⟨y⁻¹*z,by simpa [mem_ball_zero_iff,norm_mul,h] using hz,mul_inv_cancel_left₀ hn z⟩
  have hd (x : ℂ) (_ : x ∈ ball 0 1) :
      ∃ c : ℂ, HasDerivAt (fun z ↦ y*z) c x ∧ ‖c‖ = 1 :=
    ⟨y,by simpa using (hasDerivAt_id' x).const_mul y,h⟩
  simpa using (disk_conformal_integral (J := fun _ ↦ 1) hb hd hf).2

/-- **固定反极点的可积主函数**　$`z\mapsto |1+z|^{-1}` 在 $`D` 上可积。 -/
theorem kw_area_integrable : Integrable (fun z : ℂ ↦ ‖1+z‖⁻¹) area := by
  have hs : -(Module.finrank ℝ ℂ : ℝ) < (-1:ℝ) := by norm_num [Complex.finrank_real_complex]
  have hi := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs (-1:ℂ) (R := 2)
  have hsub : ball (0 : ℂ) 1 ⊆ ball (-1) 2 := by
    intro z hz
    rw [mem_ball,dist_eq_norm,sub_neg_eq_add]
    exact (norm_add_le z 1).trans_lt (by rw [norm_one]; linarith [mem_ball_zero_iff.mp hz])
  have he (z : ℂ) : -1 - z = -(1+z) := by ring
  simpa only [area,IntegrableOn,he,norm_neg,Real.rpow_neg_one]
    using hi.mono_set hsub

/-- **旋转后的法向场**　取 $`y\in Y,\ 1/2\le\rho<1,\ z\in X`，
令 $`m=T_{-\rho y}`。则
$`m(yz)=y(z+\rho)/(1+\rho z)`，
$`V_y(m(yz))=(1-\rho^2)y(z^2-1)/(1+\rho z)^2`。 -/
theorem kw_area_field (hy : y ∈ Y) (hz : z ∈ X) (hr : 1/2 ≤ ρ ∧ ρ < 1) :
    mob (-(ρ • y)) (y*z) = y * (z+ρ) / (1 + ρ*z) ∧
    kwField y (mob (-(ρ • y)) (y*z)) =
      (1-ρ^2 : ℝ) • (y * (z^2-1) / (1 + ρ*z)^2) := by
  have hu : star y * y = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hy]
    norm_num
  have he : 1 - star (-(ρ • y)) * (y*z) = 1 + ρ*z := by
    rw [star_neg,neg_mul,sub_neg_eq_add,star_smul,star_trivial,smul_mul_assoc,← mul_assoc,
      hu,one_mul,Complex.real_smul]
  have hm : mob (-(ρ • y)) (y*z) = y * (z+ρ) / (1 + ρ*z) := by
    rw [mob,he,sub_neg_eq_add,Complex.real_smul,mul_add,mul_comm y (ρ : ℂ)]
  have hd : 1 + (ρ:ℂ)*z ≠ 0 := he ▸ mob_den
    (show ‖-(ρ • y)‖ < 1 by rw [norm_neg]; exact kw_radius hy hr)
    (mem_closedBall_zero_iff.mpr (by rw [norm_mul,mem_sphere_zero_iff_norm.mp hy,one_mul]
                                     exact mem_closedBall_zero_iff.mp hz))
  refine ⟨hm,?_⟩
  rw [kwField,hm,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,sub_eq_iff_eq_add,
    div_eq_iff (pow_ne_zero 2 hd),add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
  linear_combination y * (z + ρ)^2 * hu

/-- **旋转后法向场的可积上界**　取 $`y\in Y,\ 1/2\le\rho<1,\ |z|<1`，则
$`|y(z^2-1)/(1+\rho z)^2|\le 8/|1+z|`。 -/
theorem kw_area_field_bound (hy : y ∈ Y) (hz : z ∈ ball (0 : ℂ) 1)
    (hr : 1/2 ≤ ρ ∧ ρ < 1) :
    ‖y * (z^2-1) / (1 + (ρ:ℂ)*z)^2‖ ≤ 8 * ‖1+z‖⁻¹ := by
  have hz' := mem_ball_zero_iff.mp hz
  have hr' : 0 < ρ := by linarith [hr.1]
  have hrz : ‖(ρ:ℂ)*z‖ = ρ * ‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr'.le]
  have h₀ : 0 < ‖1+z‖ := by
    have h := norm_sub_le (1+z) z
    rw [add_sub_cancel_right,norm_one] at h
    linarith
  have h₁ : ‖1+z‖ ≤ 2 * ‖1+(ρ:ℂ)*z‖ := by
    have h := norm_sub_le (1+(ρ:ℂ)*z) ((ρ:ℂ)*z)
    rw [add_sub_cancel_right,norm_one,hrz] at h
    have h' := norm_add_le (1+(ρ:ℂ)*z) ((1-(ρ:ℂ))*z)
    rw [show 1+(ρ:ℂ)*z + (1-(ρ:ℂ))*z = 1+z by ring,norm_mul,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le),
      Complex.ofReal_one] at h'
    linarith
  have h₂ : ‖z-1‖ ≤ 2 := by linarith [norm_sub_le z 1,norm_one (α := ℂ)]
  have hD : 0 < ‖1+(ρ:ℂ)*z‖ := by linarith
  rw [show z^2-1 = (z-1)*(1+z) by ring,norm_div,norm_mul,norm_mul,norm_pow,
    mem_sphere_zero_iff_norm.mp hy,one_mul,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) h₀]
  calc
    _ ≤ 2 * (2 * ‖1+(ρ:ℂ)*z‖) * (2 * ‖1+(ρ:ℂ)*z‖) := by gcongr
    _ = _ := by ring

/-- **一致收敛的移动点取值**　实赋范空间 $`E` 中，若 $`F_n:X\to E` 一致收敛于
连续的 $`F`，$`z_n\in X,\ z_n\to z\in X`，则 $`F_n(z_n)\to F(z)`。 -/
theorem kw_moving_value {E : Type*} [NormedAddCommGroup E] {F : ℕ → ℂ → E} {f : ℂ → E}
    (hf : ContinuousOn f X) (ht : TendstoUniformlyOn F f atTop X)
    {w : ℕ → ℂ} (hw : ∀ n, w n ∈ X) (hz : z ∈ X) (hwz : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun n ↦ F n (w n)) atTop (𝓝 (f z)) := by
  have h := (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hwz,Eventually.of_forall hw⟩)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos hε),
    Metric.tendsto_nhds.mp h _ (half_pos hε)] with n hn hfn
  refine (dist_triangle _ (f (w n)) _).trans_lt ?_
  rw [dist_comm (F n (w n))]
  exact (add_lt_add (hn _ (hw n)) hfn).trans_eq (add_halves _)

/-- **一致极限给出共同上界**　赋范加法群 $`E` 中，若 $`F_n:X\to E` 一致收敛于
连续的 $`F`，则有 $`B>0` 使 $`\|F\|_\infty\le B` 且最终
$`\|F_n\|_\infty\le B`。 -/
theorem kw_uniform_bound {E : Type*} [NormedAddCommGroup E] {F : ℕ → ℂ → E} {f : ℂ → E}
    (hf : ContinuousOn f X) (ht : TendstoUniformlyOn F f atTop X) :
    ∃ B : ℝ, 0 < B ∧ (∀ z ∈ X, ‖f z‖ ≤ B) ∧ ∀ᶠ n in atTop, ∀ z ∈ X, ‖F n z‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf
  refine ⟨|B|+1,by positivity,fun z hz ↦
    (hB z hz).trans ((le_abs_self _).trans (lt_add_one _).le),?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ zero_lt_one] with n hn
  intro z hz
  have h := dist_triangle (F n z) (f z) 0
  rw [dist_zero_right,dist_zero_right,dist_comm] at h
  linarith [hn z hz,hB z hz,le_abs_self B]

/-- **旋转消去移动反极点后的面积余项**　取 $`y_n\in Y,\ 1/2\le\rho_n<1`，
$`m_n=T_{-\rho_n y_n}`。设 $`A_n:X\to\mathcal L_{\mathbb R}(\mathbb C,\mathbb R)` 连续，
最终在 $`X` 上范数不超过常数 $`B`，且对每个 $`z\in D` 有 $`A_n(y_nz)\to0`。
则 $`\int_D A_n(z)[V_{y_n}(m_n(z))]/(1-\rho_n^2)\,dA(z)\to0`。 -/
theorem kw_area_error_of_rotated {u : ℕ → ℂ} {r : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Y) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1)
    {A : ℕ → ℂ → ℂ →L[ℝ] ℝ} (hc : ∀ n, ContinuousOn (A n) X)
    {B : ℝ} (hB : ∀ᶠ n in atTop, ∀ z ∈ X, ‖A n z‖ ≤ B)
    (ht : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ A n (u n*z)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, A n z (kwField (u n) (mob (-(r n • u n)) z)) /
      (1 - r n^2) ∂area) atTop (𝓝 0) := by
  let I (n : ℕ) (z : ℂ) := A n z (kwField (u n) (mob (-(r n • u n)) z)) / (1 - r n^2)
  have hI (n : ℕ) : ContinuousOn (I n) X := by
    have hM : ContinuousOn (mob (-(r n • u n))) X :=
      fun z hz ↦ (mob_reg (by rw [norm_neg]; exact kw_radius (hu n) (hr n)) z hz).continuousAt
        |>.continuousWithinAt
    exact ((hc n).clm_apply
       ((continuousOn_const.mul (hM.pow 2)).sub continuousOn_const)).div_const _
  let J (n : ℕ) (z : ℂ) := I n (u n*z)
  have hm (n : ℕ) : MapsTo (u n * ·) X X := by
    intro z hz
    simpa [X,mem_closedBall_zero_iff,norm_mul,mem_sphere_zero_iff_norm.mp (hu n)] using hz
  have hj (n : ℕ) : (∫ z, J n z ∂area) = ∫ z, I n z ∂area :=
    kw_rotate_area (hu n) (hI n)
  have hdom (n : ℕ) (z : ℂ) (hz : z ∈ ball 0 1) :
      ‖J n z‖ ≤ ‖A n (u n*z)‖ * (8 * ‖1+z‖⁻¹) := by
    have hpos : 0 < 1 - r n ^ 2 := by nlinarith [(hr n).1,(hr n).2]
    unfold J I
    rw [(kw_area_field (hu n) (ball_subset_closedBall hz) (hr n)).2,map_smul,
      smul_eq_mul,mul_div_cancel_left₀ _ hpos.ne']
    exact ((A n (u n*z)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (kw_area_field_bound (hu n) hz (hr n)) (norm_nonneg _))
  have ha : ∀ᵐ z ∂area, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  change Tendsto (fun n ↦ ∫ z, I n z ∂area) _ _
  simp_rw [← hj]
  rw [← integral_zero (μ := area) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ B * (8 * ‖1+z‖⁻¹))
    (Eventually.of_forall fun n ↦
      (int_area ((hI n).comp (by fun_prop) (hm n))).aestronglyMeasurable)
    ?_ ((kw_area_integrable.const_mul 8).const_mul B) ?_
  · filter_upwards [hB] with n hn
    filter_upwards [ha] with z hz
    exact (hdom n z hz).trans
      (mul_le_mul_of_nonneg_right (hn _ (hm n (ball_subset_closedBall hz))) (by positivity))
  filter_upwards [ha] with z hz
  exact squeeze_zero_norm (fun n ↦ hdom n z hz) (by
    simpa using (ht z hz).norm.mul_const (8 * ‖1+z‖⁻¹))

/-- **旋转后自同构的点态极限**　设 $`y_n\in Y,\ y_n\to p,\ 1/2\le r_n<1,\ r_n\to1`。
对每个 $`z\in D`，有 $`T_{-r_n y_n}(y_n z)\to p`。 -/
theorem kw_area_mob_tendsto {u : ℕ → ℂ} {r : ℕ → ℝ} {p : ℂ}
    (hu : ∀ n, u n ∈ Y) (ht : Tendsto u atTop (𝓝 p))
    (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1) (hr1 : Tendsto r atTop (𝓝 1))
    (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n ↦ mob (-(r n • u n)) (u n*z)) atTop (𝓝 p) := by
  have hn : 1+z ≠ 0 := by
    intro h
    have he : z = -1 := by linear_combination h
    simpa [he] using mem_ball_zero_iff.mp hz
  have hc : Tendsto (fun n ↦ (r n : ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((Complex.continuous_ofReal.tendsto 1).comp hr1)
  have hden := (hc.mul_const z).const_add (1:ℂ)
  have hnum := ht.mul (hc.const_add z)
  have hlim := hnum.div hden (by simpa using hn)
  simp only [one_mul,add_comm z (1:ℂ),mul_div_cancel_right₀ _ hn] at hlim
  exact hlim.congr fun n ↦ (kw_area_field (hu n) (ball_subset_closedBall hz) (hr n)).1.symm

/-- **法向面积矩的加权误差消失**　设 $`y_n\in Y,\ y_n\to p`，$`\rho_n\to1`
且最终 $`1/2\le\rho_n<1`，令 $`m_n=T_{-\rho_n y_n}`。
设 $`F_n,F:X\to\mathbb R` 与 $`G_n,G:X\to\mathcal L_{\mathbb R}(\mathbb C,\mathbb R)` 连续，
分别在 $`X` 上一致收敛。则
$`\int_D\left(F_n(z)G_n(m_n(z))[V_{y_n}(m_n(z))]/(1-\rho_n^2)
-F(z)G(p)[V_{y_n}(m_n(z))]/(1-\rho_n^2)\right)\,dA(z)\to0`。 -/
theorem kw_area_error {p : ℂ} {y : ℕ → ℂ} {ρ : ℕ → ℝ}
    {F : ℕ → Scalar} {f : Scalar} {G : ℕ → ℂ → ℂ →L[ℝ] ℝ} {g : ℂ → ℂ →L[ℝ] ℝ}
    (hy : ∀ n, y n ∈ Y) (hyp : Tendsto y atTop (𝓝 p))
    (hr : ∀ᶠ n in atTop, 1/2 ≤ ρ n ∧ ρ n < 1) (hr1 : Tendsto ρ atTop (𝓝 1))
    (hF : ∀ n, ContinuousOn (F n) X) (hf : ContinuousOn f X)
    (hFt : TendstoUniformlyOn F f atTop X)
    (hG : ∀ n, ContinuousOn (G n) X) (hg : ContinuousOn g X)
    (hGt : TendstoUniformlyOn G g atTop X) :
    Tendsto (fun n ↦ ∫ z, F n z * G n (mob (-(ρ n • y n)) z)
        (kwField (y n) (mob (-(ρ n • y n)) z)) / (1 - ρ n^2) -
      f z * g p (kwField (y n) (mob (-(ρ n • y n)) z)) / (1 - ρ n^2) ∂area)
      atTop (𝓝 0) := by
  let r (n : ℕ) := if 1/2 ≤ ρ n ∧ ρ n < 1 then ρ n else 1/2
  have he : ρ =ᶠ[atTop] r := hr.mono fun _ hn ↦ (ite_eq_left hn).symm
  have hr' (n : ℕ) : 1/2 ≤ r n ∧ r n < 1 := by
    unfold r
    split_ifs with h
    · exact h
    norm_num
  let m (n : ℕ) := mob (-(r n • y n))
  have hm (n : ℕ) : ‖-(r n • y n)‖ < 1 := by rw [norm_neg]; exact kw_radius (hy n) (hr' n)
  have hc (n : ℕ) : ContinuousOn (m n) X :=
    fun z hz ↦ (mob_reg (hm n) z hz).continuousAt.continuousWithinAt
  have hmX (n : ℕ) : MapsTo (m n) X X := fun _ hz ↦ mob_X (hm n) hz
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hyp (Eventually.of_forall hy)
  have hpX : p ∈ X := sphere_subset_closedBall hp
  let A (n : ℕ) (z : ℂ) := F n z • G n (m n z) - f z • g p
  have hA (n : ℕ) : ContinuousOn (A n) X :=
    ((hF n).smul ((hG n).comp (hc n) (hmX n))).sub (hf.smul continuousOn_const)
  obtain ⟨C,hC,hf',hF'⟩ := kw_uniform_bound hf hFt
  obtain ⟨D,hD,hg',hG'⟩ := kw_uniform_bound hg hGt
  have hB : ∀ᶠ n in atTop, ∀ z ∈ X, ‖A n z‖ ≤ C*D + C*D := by
    filter_upwards [hF',hG'] with n hn hm'
    intro z hz
    unfold A
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact add_le_add (mul_le_mul (hn z hz) (hm' _ (hmX n hz)) (norm_nonneg _) hC.le)
      (mul_le_mul (hf' z hz) (hg' p hpX) (norm_nonneg _) hC.le)
  have ht (z : ℂ) (hz : z ∈ ball 0 1) : Tendsto (fun n ↦ A n (y n*z)) atTop (𝓝 0) := by
    have hrot (u : ℂ) (hu : u ∈ Y) : u*z ∈ X := by
      rw [mem_closedBall_zero_iff,norm_mul,mem_sphere_zero_iff_norm.mp hu,one_mul]
      exact (mem_ball_zero_iff.mp hz).le
    have h₁ := kw_moving_value hf hFt (w := fun n ↦ y n*z) (fun n ↦ hrot _ (hy n))
      (hrot p hp) (hyp.mul_const z)
    have h₂ := kw_moving_value hg hGt (w := fun n ↦ m n (y n*z))
      (fun n ↦ hmX n (hrot _ (hy n))) hpX
      (kw_area_mob_tendsto hy hyp hr' (hr1.congr' he) hz)
    have h₃ := (hf _ (hrot p hp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hyp.mul_const z,Eventually.of_forall (fun n ↦ hrot _ (hy n))⟩)
    simpa only [sub_self,Function.comp_def] using ((h₁.smul h₂).sub (h₃.smul_const (g p)))
  refine (kw_area_error_of_rotated hy hr' hA hB ht).congr' ?_
  filter_upwards [he] with n hn
  simp only [hn,← sub_div]
  rfl

end GeometricAnalysis.NegativeLiouville
end
