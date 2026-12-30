module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.InteriorStress
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedRegularInverse
import «几何分析».DiskAnalysis.ComplexDerivatives

set_option doc.verso true

/-!
# 常曲率基准解的全纯应力与圆周导数
-/

public noncomputable section
open Metric Filter Real Set InnerProductSpace
open scoped Topology ContDiff Laplacian Gradient ComplexConjugate
open GeometricAnalysis.ComplexDerivatives
namespace GeometricAnalysis.NegativeLiouville

/-- **基准解的反指数与全纯应力**　设 $`c<a<2c` 且 $`s` 是系数为
$`K=a^2-2ac`、边界值 $`h|_Y=c` 的圆盘弱解，令 $`q=e^{-u_s/2}`。
则 $`q` 在闭盘各点附近为 $`C^1`，在开盘光滑，在圆周有
$`q(z)-Dq(z)[z]=c`，且 $`q_{zz}/q` 在开盘全纯。 -/
theorem Solution.orbit_stress {c a : ℝ} (s : Solution) (hca : c < a) (hac : a < 2*c)
    (hK : s.K = fun _ ↦ a^2-2*a*c) (hh : EqOn s.h (fun _ ↦ c) Y) :
    let q := invFactor s.u
    Test q ∧ (∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ q z) ∧
      (∀ z ∈ Y, q z - fderiv ℝ q z z = c) ∧
      DifferentiableOn ℂ (stressCoeff (liftReal q)) (ball (0:ℂ) 1) := by
  have ha : 0 < a := by linarith
  obtain ⟨hi,hb⟩ := s.classical (by rw [hK]; exact contDiffOn_const)
    (by intro x hx; rw [hK]; nlinarith) (fun _ _ ↦ contDiffAt_const) hh
  have hq (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : ContDiffAt ℝ ∞ (invFactor s.u) z :=
    ((hi z hz).1.neg.div_const 2).exp
  refine ⟨fun z hz ↦ ((s.reg z hz).neg.div_const 2).exp, hq, ?_, ?_⟩
  · intro z hz
    have hv := (s.reg z (sphere_subset_closedBall hz)).differentiableAt one_ne_zero
    have hd := (hv.hasFDerivAt.neg.const_mul (1/2)).exp.fderiv
    rw [← show invFactor s.u = fun x ↦ exp ((1/2 : ℝ) * (-s.u) x) by
      ext x; simp only [invFactor,Pi.neg_apply]; ring_nf] at hd
    rw [hd]
    change exp (-s.u z / 2) - exp (1/2 * -s.u z) * (1/2 * -fderiv ℝ s.u z z) = c
    have he := hb z hz
    rw [hh hz] at he
    rw [show 1/2 * -s.u z = -(s.u z / 2) by ring, neg_div, exp_neg]
    field_simp
    linarith only [he]
  refine stressCoeff_holomorphic (κ := (↑(2*a*c-a^2 : ℝ) : ℂ)/4) isOpen_ball
    (fun z hz ↦ ConformalCalculus.liftReal_smooth (hq z hz))
    (fun _ _ ↦ Complex.ofReal_ne_zero.mpr (exp_pos _).ne') ?_
  intro z hz
  rw [ConformalCalculus.dbar_liftReal]
  apply invFactor_mixed_eq
  refine ⟨(hi z hz).1.of_le (by simp),?_⟩
  have he := (hi z hz).2
  rw [hK] at he
  linarith only [he]

open ConformalCalculus (rotateFrom rotateFrom_zero rotateFrom_deriv diskSlope_parts
  rotateFrom_real_deriv rotateFrom_slope_deriv)

/-- **加权极坐标应力的虚部**　设实函数 $`q` 在 $`z\in\mathbb C` 处光滑。
任取 $`d\in\mathbb R`，令 $`b(w)=Dq(w)[w]-q(w)`，则
$`\operatorname{Im}(z^2q_{zz}(z)/d)=-Db(z)[zi]/(2d)`，
分母为零时按零取值。 -/
theorem orbit_weighted_stress_im (d : ℝ) {q : Scalar} {z : ℂ} (hq : ContDiffAt ℝ ∞ q z) :
    (z^2 * (dz (dz (liftReal q)) z / (d:ℂ))).im =
      -(fderiv ℝ (fun w ↦ fderiv ℝ q w w - q w) z (z * Complex.I)) / (2*d) := by
  have hd := hq.differentiableAt (by simp)
  let b := fun w ↦ fderiv ℝ q w w - q w
  have hb : DifferentiableAt ℝ b z :=
    (((hq.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).clm_apply
      differentiableAt_id).sub hd
  have hr : HasFDerivAt b (fderiv ℝ b z) (rotateFrom z 0) := by
    rw [rotateFrom_zero]; exact hb.hasFDerivAt
  have h₁ := hr.comp_hasDerivAt 0 (rotateFrom_deriv z)
  have h₂ := ((rotateFrom_slope_deriv hq).const_mul 2).sub (rotateFrom_real_deriv hd)
  have ht : Tendsto (rotateFrom z) (𝓝 0) (𝓝 z) := by
    simpa only [rotateFrom_zero] using (rotateFrom_deriv z).continuousAt.tendsto
  have he : (b ∘ rotateFrom z) =ᶠ[𝓝 0] (fun θ ↦
      2 * (rotateFrom z θ * dz (liftReal q) (rotateFrom z θ)).re - q (rotateFrom z θ)) := by
    filter_upwards [ht.eventually ((hq.of_le (show 1 ≤ ∞ by simp)).eventually
      (by simp))] with θ hθ
    exact congrArg (fun r ↦ r - q (rotateFrom z θ))
      (diskSlope_parts (hθ.differentiableAt one_ne_zero)).1.symm
  have heq := h₁.unique (h₂.congr_of_eventuallyEq he)
  change (z^2 * (dz (dz (liftReal q)) z / (d:ℂ))).im =
      -fderiv ℝ b z (z * Complex.I) / (2*d)
  rw [← mul_div_assoc, Complex.div_ofReal_im, heq, Complex.add_im]
  ring

/-- **极坐标应力的虚部**　设实函数 $`q` 在 $`z\in\mathbb C` 处光滑。
令 $`b(w)=Dq(w)[w]-q(w)`，则
$`\operatorname{Im}(z^2q_{zz}(z)/q(z))=-Db(z)[zi]/(2q(z))`，
分母为零时按零取值。 -/
theorem orbit_stress_im {q : Scalar} {z : ℂ} (hq : ContDiffAt ℝ ∞ q z) :
    (z^2 * stressCoeff (liftReal q) z).im =
      -(fderiv ℝ (fun w ↦ fderiv ℝ q w w - q w) z (z * Complex.I)) / (2*q z) := by
  exact orbit_weighted_stress_im (q z) hq


end GeometricAnalysis.NegativeLiouville
end

