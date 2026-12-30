module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWIdentity
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Moment
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option doc.verso true

/-!
# 调和函数沿共形场的导数与 Poisson 再生公式
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {H : Scalar} {z y : ℂ}

/-- **角向导数**　对 $`H:\mathbb C\to\mathbb R,z\in\mathbb C` 置 $`D H_z[iz]`。 -/
@[expose] def kwTang (H : Scalar) (z : ℂ) := fderiv ℝ H z (z * Complex.I)

/-- **共形场方向导数**　对 $`H:\mathbb C\to\mathbb R,a,z\in\mathbb C` 置 $`D H_z[V_a(z)]`。 -/
@[expose] def kwDir (H : Scalar) (a z : ℂ) := fderiv ℝ H z (kwField a z)

/-- **圆盘调和函数的共形方向导数再生公式**　设 $`H` 在开盘调和、在闭盘各点
附近为 $`C^1`，则对 $`a\in\mathbb C,\ |b|<1` 有
$`\int_Y DH_z[V_a(z)]J_b(z)\,ds_z=2\pi DH_b[V_a(b)]`。 -/
theorem kw_harmonic_weight (hH : Test H) (hh : HarmonicContOnCl H (ball (0:ℂ) 1))
    (a : ℂ) {b : ℂ} (hb : ‖b‖ < 1) :
    (∫ z, kwDir H a z * jac b z ∂ds) = 2 * π * kwDir H a b := by
  refine harmonic_weight (H := kwDir H a) ⟨?_,?_⟩ (fun _ _ ↦ rfl) hb
  · intro x hx
    have ha : AnalyticAt ℂ (kwField a) x := by unfold kwField; fun_prop
    have hg :=
      ((_root_.HarmonicAt.analyticAt_complex_partial (hh.harmonicOnNhd x hx)).mul ha).harmonicAt_re
    refine (harmonicAt_congr_nhds (.of_forall fun z ↦ ?_)).mp hg
    simp only [Pi.mul_apply,kwDir]
    have he : kwField a z =
        (kwField a z).re • (1:ℂ) + (kwField a z).im • Complex.I := by simp
    conv_rhs => rw [he,map_add,map_smul,map_smul]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  · rw [closure_ball (0:ℂ) one_ne_zero]
    exact kw_deriv_cont hH a

/-- **单位圆上的共形方向导数**　设 $`H:\mathbb C\to\mathbb R`，
$`|z|=1` 且 $`a\in\mathbb C`。则 $`DH_z[V_a(z)]
=2\operatorname{Im}(\bar a z)\,DH_z[iz]`。 -/
theorem kwDir_boundary (H : Scalar) {z : ℂ} (hz : z ∈ Y) (a : ℂ) :
    kwDir H a z = 2 * (star a * z).im * kwTang H z := by
  have h₁ : star z * z = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hz]
    norm_num
  have h₂ : ((star a * z) - star (star a * z)) = (2 * (star a * z).im) • Complex.I := by
    apply Complex.ext <;> simp
    ring
  have h₃ : kwField a z = (2 * (star a * z).im) • (z * Complex.I) := by
    rw [← mul_smul_comm,← h₂,kwField,star_mul,star_star]
    linear_combination a * h₁
  rw [kwDir,h₃,map_smul,smul_eq_mul,kwTang]

/-- **射线上的共形方向导数**　若 $`y\in Y,\rho\in\mathbb R`，
则任意函数 $`H:\mathbb C\to\mathbb R` 满足
$`DH_{\rho y}[V_y(\rho y)]=(\rho^2-1)\,DH_{\rho y}[y]`。 -/
theorem kwDir_radial (H : Scalar) (hy : y ∈ Y) (ρ : ℝ) :
    kwDir H y (ρ • y) = (ρ^2 - 1) * fderiv ℝ H (ρ • y) y := by
  have h₁ : star y * y = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hy]
    norm_num
  have he : kwField y (ρ • y) = (ρ ^ 2 - 1) • y := by
    simp only [kwField,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one]
    linear_combination (ρ : ℂ) ^ 2 * y * h₁
  rw [kwDir,he,map_smul,smul_eq_mul]

/-- **切向导数的 Lipschitz 控制**　若 $`H` 在闭盘各点附近为 $`C^2`，
$`T(z)=DH_z[iz]`，则存在 $`L>0` 使得 $`|T(z)|\le L` 且
$`|T(z)-T(y)|\le L|z-y|` 对所有 $`z,y\in X` 成立。 -/
theorem kwTang_bound (hH : ∀ z ∈ X, ContDiffAt ℝ 2 H z) :
    ∃ L : ℝ, 0 < L ∧ (∀ z ∈ X, |kwTang H z| ≤ L) ∧
      ∀ z ∈ X, ∀ y ∈ X, |kwTang H z - kwTang H y| ≤ L * ‖z - y‖ := by
  have hc : ContDiffOn ℝ 1 (kwTang H) X := by
    intro z hz
    have h₁ : ContDiffAt ℝ 1 (fderiv ℝ H) z := (hH _ hz).fderiv_right (by decide)
    have h₂ : ContDiffAt ℝ 1 (fun x : ℂ ↦ x * Complex.I) z := by fun_prop
    exact (h₁.clm_apply h₂).contDiffWithinAt
  obtain ⟨L,hL⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨(L:ℝ) + |B| + 1,by positivity,fun z hz ↦ ?_,fun z hz y hy ↦ ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hB z hz).trans (by linarith [L.coe_nonneg,le_abs_self B])
  · rw [← Real.dist_eq]
    refine (hL.dist_le_mul z hz y hy).trans ?_
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) (norm_nonneg _)

/-- **常高斯曲率下仿射边界同伦的矩恒等式**　设 $`s` 是弱解，
$`K=-t` 于闭盘，且对某 $`c,r\in\mathbb R,\ r\ne0`，有
$`h=(1-r)c+rH` 于圆周，其中 $`H` 在闭盘各点附近为 $`C^1`。
则每个 $`a\in\mathbb C` 满足 $`\int_Y DH_z[V_a(z)] e^{u/2}\,ds=0`。 -/
theorem Solution.kw_affine (s : Solution) (hH : Test H) {t c r : ℝ}
    (hK : ∀ z ∈ X, s.K z = -t) (hb : ∀ z ∈ Y, s.h z = (1-r)*c+r*H z)
    (hr : r ≠ 0) (a : ℂ) :
    (∫ z, fderiv ℝ H z (kwField a z) * exp (s.u z / 2) ∂ds) = 0 := by
  let G := fun z ↦ (1-r)*c+r*H z
  have hG : Test G := fun z hz ↦ contDiffAt_const.add (contDiffAt_const.mul (hH z hz))
  have hw := s.kw_constant hG hK (fun z hz ↦ hb z hz) a
  apply (mul_right_inj' hr).mp
  rw [mul_zero]
  rw [← integral_const_mul,← hw]
  refine integral_congr_ae ?_
  filter_upwards [ds_mem] with z hz
  have hd := (hH z (sphere_subset_closedBall hz)).differentiableAt one_ne_zero
  have hg := (hd.hasFDerivAt.const_mul r).const_add ((1-r)*c)
  have hge : fderiv ℝ G z = r • fderiv ℝ H z := hg.fderiv
  rw [hge,← mul_assoc]
  rfl

end GeometricAnalysis.NegativeLiouville
end
