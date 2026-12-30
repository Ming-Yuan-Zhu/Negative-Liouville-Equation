module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWKernel

set_option doc.verso true

/-!
# 常负曲率圆盘的边界峰与调和延拓的全梯度必要条件
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {H : Scalar} {y : ℂ} {A L ρ C M : ℝ}

/-- **切向临界条件的定量版本**　设 $`H` 在闭盘各点附近为 $`C^1`，
$`T(z)=DH_z[iz]` 在闭盘以 $`L>0` 为绝对值和 Lipschitz 上界。
设弱解 $`s` 满足 $`h\le M` 于边界，其中 $`M>0`。给定
$`y\in Y,\frac12\le\rho<1`，若 $`\int_Y DH_z[V_{iy}(z)] e^{u/2}\,ds=0`，
$`\int_Y(e^{u/2}/J_{\rho y}-A)^2\,ds\le 1`，则
$`T(y)^2\le8L^2(2\pi)(2+4\pi A^2)(2\pi/M)^{-2}(1-\rho^2)`。 -/
theorem kw_peak_tangential (s : Solution) (hH : Test H)
    (hL : 0 < L) (ht : ∀ x ∈ X, |kwTang H x| ≤ L)
    (hl : ∀ x ∈ X, ∀ w ∈ X, |kwTang H x - kwTang H w| ≤ L * ‖x-w‖)
    (hM : 0 < M) (hm : ∀ z ∈ Y, s.h z ≤ M) (hy : y ∈ Y)
    (hr : 1/2 ≤ ρ ∧ ρ < 1)
    (hw : (∫ z, kwDir H (y*Complex.I) z * exp (s.u z / 2) ∂ds) = 0)
    (hn : (∫ z, (exp (s.u z / 2) / jac (ρ • y) z - A)^2 ∂ds) ≤ 1) :
    kwTang H y^2 ≤ (8*L^2*(2*π)*(2+4*π*A^2)/(2*π/M)^2)*(1-ρ^2) := by
  let J := jac (ρ • y)
  let Q := kwDir H (y*Complex.I)
  let U := fun z ↦ exp (s.u z / 2)
  let P := fun z ↦ U z / J z
  let R := fun z ↦ kwTang H y + Q z / 2
  have ha := kw_radius hy hr
  have hj : ContinuousOn J Y := (jac_reg ha).trace
  have hq : ContinuousOn Q Y := (kw_deriv_cont hH _).mono sphere_subset_closedBall
  have hu : ContinuousOn U Y := (s.reg.trace.div_const 2).rexp
  have hp : ContinuousOn P Y :=
    hu.div hj (fun _ hz ↦ (jac_pos ha (sphere_subset_closedBall hz)).ne')
  have he : ContinuousOn R Y := continuousOn_const.add (hq.div_const 2)
  have hw' : (∫ z, Q z * U z ∂ds) = 0 := hw
  have hid : (∫ z, R z * J z * P z ∂ds) = kwTang H y * ∫ z, U z ∂ds := by
    calc
      _ = ∫ z, kwTang H y * U z + (Q z * U z) / 2 ∂ds := by
        refine integral_congr_ae ?_
        filter_upwards [ds_mem] with z hz
        have h₁ : 0 < J z := jac_pos ha (sphere_subset_closedBall hz)
        unfold P R
        field_simp
      _ = _ := by
        erw [integral_add ((int_ds hu).const_mul _) ((int_ds (hq.mul hu)).div_const 2),
          integral_const_mul,integral_div]
        change _ + (∫ z, Q z * U z ∂ds) / 2 = _
        rw [hw',zero_div,add_zero]
  have hb : (kwTang H y * ∫ z, U z ∂ds)^2 ≤
      (8*L^2*(1-ρ^2) + 0)*(2*π)*(∫ z, P z ^ 2 ∂ds) := by
    rw [← hid]
    refine kw_weighted_sq ha (f := fun z ↦ R z * J z) (he.mul hj) hp (fun z hz ↦ ?_)
    rw [add_zero]
    exact kw_tangent_sq hy hz hr ht hl
  have hδ : 0 < 1-ρ^2 := by nlinarith [hr.1,hr.2]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ kwTang H y^2*(∫ z, U z ∂ds)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (s.kw_length_lower hM hm) 2) (sq_nonneg _)
    _ = (kwTang H y * ∫ z, U z ∂ds)^2 := (mul_pow _ _ _).symm
    _ ≤ (8*L^2*(1-ρ^2) + 0)*(2*π)*(2+4*π*A^2) := hb.trans
      (mul_le_mul_of_nonneg_left (kw_profile_sq hp hn) (by positivity))
    _ = _ := by ring

/-- **法向临界条件的定量版本**　设 $`H` 在开盘调和、在闭盘各点附近为
$`C^1`，$`T(z)=DH_z[iz]` 在闭盘的 Lipschitz 常数至多为 $`L`。
给定弱解 $`s`，$`y\in Y,\frac12\le\rho<1` 和 $`A,C\in\mathbb R`，
若 $`T(y)^2\le C(1-\rho^2)`，$`\int_Y DH_z[V_y(z)]e^{u/2}\,ds=0`，则
$`(2\pi A\,DH_{\rho y}[y])^2\le
(16C+32L^2)2\pi\int_Y(e^{u/2}/J_{\rho y}-A)^2\,ds`。 -/
theorem kw_peak_normal (s : Solution) (hH : Test H)
    (hh : HarmonicContOnCl H (ball (0:ℂ) 1))
    (hl : ∀ x ∈ X, ∀ w ∈ X, |kwTang H x - kwTang H w| ≤ L * ‖x-w‖)
    (hy : y ∈ Y) (hr : 1/2 ≤ ρ ∧ ρ < 1)
    (ht : kwTang H y^2 ≤ C*(1-ρ^2))
    (hw : (∫ z, kwDir H y z * exp (s.u z / 2) ∂ds) = 0) (A : ℝ) :
    (2*π*A*fderiv ℝ H (ρ • y) y)^2 ≤
      (16*C+32*L^2)*(2*π)*(∫ z, (exp (s.u z / 2) / jac (ρ • y) z - A)^2 ∂ds) := by
  let J := jac (ρ • y)
  let Q := kwDir H y
  let U := fun z ↦ exp (s.u z / 2)
  let W := fun z ↦ U z / J z - A
  have ha := kw_radius hy hr
  have hj : ContinuousOn J Y := (jac_reg ha).trace
  have hq : ContinuousOn Q Y := (kw_deriv_cont hH _).mono sphere_subset_closedBall
  have hu : ContinuousOn U Y := (s.reg.trace.div_const 2).rexp
  have hp : ContinuousOn W Y :=
    (hu.div hj (fun _ hz ↦ (jac_pos ha (sphere_subset_closedBall hz)).ne')).sub
      continuousOn_const
  have hw' : (∫ z, Q z * U z ∂ds) = 0 := hw
  have hid : (∫ z, Q z * J z * W z ∂ds) =
      (2*π*A*fderiv ℝ H (ρ • y) y)*(1-ρ^2) := by
    calc
      _ = ∫ z, Q z * U z - A * (Q z * J z) ∂ds := by
        refine integral_congr_ae ?_
        filter_upwards [ds_mem] with z hz
        have h₁ : 0 < J z := jac_pos ha (sphere_subset_closedBall hz)
        unfold W
        field_simp
      _ = _ := by
        have hj' : (∫ z, Q z * J z ∂ds) = 2 * π * kwDir H y (ρ • y) :=
          kw_harmonic_weight hH hh y ha
        erw [integral_sub (int_ds (hq.mul hu)) ((int_ds (hq.mul hj)).const_mul A),
          integral_const_mul]
        change (∫ z, Q z * U z ∂ds) - A*(∫ z, Q z * J z ∂ds) = _
        rw [hw',hj',kwDir_radial H hy]
        ring
  have hδ : 0 < 1-ρ^2 := by nlinarith [hr.1,hr.2]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hδ)).mp
  rw [← mul_pow,← hid]
  calc
    _ ≤ ((1-ρ^2)^2*(16*C) + (1-ρ^2)^2*(32*L^2))*(2*π)*(∫ z, W z ^ 2 ∂ds) := by
      refine kw_weighted_sq ha (f := fun z ↦ Q z * J z) (hq.mul hj) hp (fun z hz ↦ ?_)
      exact (kw_normal_sq hy hz hr hl ht).trans_eq (by ring)
    _ = _ := by unfold W U J; ring

/-- **两方向导数为零蕴涵梯度为零**　若 $`p\in Y`，$`H:\mathbb C\to\mathbb R`
满足 $`DH_p[p]=DH_p[ip]=0`，则 $`\nabla H(p)=0`。 -/
theorem kw_grad_zero {p : ℂ} (hp : p ∈ Y)
    (hn : fderiv ℝ H p p = 0) (ht : kwTang H p = 0) : ∇ H p = 0 := by
  apply ext_inner_right ℝ
  intro v
  have h₁ : star p * p = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hp]
    norm_num
  have h₂ : v = (star p*v).re • p + (star p*v).im • (p*Complex.I) := by
    calc
      _ = p*(star p*v) := by linear_combination -v*h₁
      _ = p*((star p*v).re • (1:ℂ) + (star p*v).im • Complex.I) := by
        have he (z : ℂ) : z = z.re • (1:ℂ) + z.im • Complex.I := by simp
        exact congrArg (p * ·) (he _)
      _ = _ := by rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one]
  unfold kwTang at ht
  rw [inner_gradient_left,inner_zero_left,h₂,map_add,map_smul,map_smul,hn,ht,
    smul_zero,smul_zero,add_zero]

/-- **边界单峰的全梯度必要条件**　设 $`H` 在开盘调和、闭盘各点附近为
$`C^2`，弱解列的 $`h_n` 在圆周最终一致有上界，并且对任意 $`n` 和
$`a\in\mathbb C` 有 $`\int_Y DH_z[V_a(z)]e^{u_n/2}\,ds=0`。
若 $`y_n\in Y,\ y_n\to p,\ \rho_n\to1` 且最终 $`1/2\le\rho_n<1`，
并且对某 $`A>0` 有 $`\int_Y(e^{u_n/2}/J_{\rho_n y_n}-A)^2\,ds\to0`，
则 $`\nabla H(p)=0`。 -/
theorem kw_peak_critical {s : ℕ → Solution} {p : ℂ} {y : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hH : ∀ z ∈ X, ContDiffAt ℝ 2 H z) (hh : HarmonicContOnCl H (ball (0:ℂ) 1))
    (hw : ∀ n a, (∫ z, fderiv ℝ H z (kwField a z) * exp ((s n).u z / 2) ∂ds) = 0)
    (hm : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ z ∈ Y, (s n).h z ≤ M)
    (hy : ∀ n, y n ∈ Y) (hyp : Tendsto y atTop (𝓝 p))
    (hr : ∀ᶠ n in atTop, 1/2 ≤ ρ n ∧ ρ n < 1) (hr1 : Tendsto ρ atTop (𝓝 1))
    (hA : 0 < A)
    (hL : Tendsto (fun n ↦ ∫ z, (exp ((s n).u z / 2) / jac (ρ n • y n) z - A)^2 ∂ds)
      atTop (𝓝 0)) :
    ∇ H p = 0 := by
  obtain ⟨M,hM,hb⟩ := hm
  obtain ⟨L,hLp,ht,hl⟩ := kwTang_bound hH
  have hH' : Test H := fun z hz ↦ (hH z hz).of_le (by decide)
  let C := 8*L^2*(2*π)*(2+4*π*A^2)/(2*π/M)^2
  have he : ∀ᶠ n in atTop, kwTang H (y n)^2 ≤ C*(1-ρ n^2) := by
    filter_upwards [hr,hb,hL.eventually (gt_mem_nhds zero_lt_one)] with n hn hb' h₁
    exact kw_peak_tangential (s n) hH' hLp ht hl hM hb' (hy n) hn (hw n _) (le_of_lt h₁)
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hyp (.of_forall hy)
  have hd := (hH' p (sphere_subset_closedBall hp)).continuousAt_fderiv (by decide)
  have hc : Continuous (fun x : (ℂ →L[ℝ] ℝ) × ℂ ↦ x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  apply kw_grad_zero hp
  · have h₁ : Tendsto (fun n ↦ ρ n • y n) atTop (𝓝 p) := by simpa using hr1.smul hyp
    have h₂ : Tendsto (fun n ↦ fderiv ℝ H (ρ n • y n) (y n)) atTop
        (𝓝 (fderiv ℝ H p p)) := hc.continuousAt.tendsto.comp ((hd.tendsto.comp h₁).prodMk_nhds hyp)
    have h₃ := le_of_tendsto_of_tendsto
      ((h₂.const_mul (2*π*A)).pow 2) (hL.const_mul ((16*C+32*L^2)*(2*π)))
      ((hr.and he).mono fun n hn ↦ kw_peak_normal (s n) hH' hh hl (hy n)
        hn.1 hn.2 (hw n _) A)
    rw [mul_zero] at h₃
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h₃ (sq_nonneg _)))).resolve_left
      (by positivity)
  · have h₁ : Tendsto (fun n ↦ kwTang H (y n)) atTop (𝓝 (kwTang H p)) :=
      hc.continuousAt.tendsto.comp ((hd.tendsto.comp hyp).prodMk_nhds (hyp.mul_const Complex.I))
    have h₂ := le_of_tendsto_of_tendsto (h₁.pow 2)
      ((tendsto_const_nhds (x := (1:ℝ)) |>.sub (hr1.pow 2)).const_mul C) he
    rw [one_pow,sub_self,mul_zero] at h₂
    exact sq_eq_zero_iff.mp (le_antisymm h₂ (sq_nonneg _))

end GeometricAnalysis.NegativeLiouville
end
