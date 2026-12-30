module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.InteriorStress
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 展开映射商的导数与共形因子
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped ComplexConjugate
open GeometricAnalysis.ComplexDerivatives

/-- **展开标架的 Wronski 行列式**　设 $`\kappa,b>0`，$`g,g',u,R,R'\in\mathbb C`，
$`R=\overline{bg'-ug}`，$`R'=uR/b+\kappa\bar g/(4b)`，则
$`R'g-Rg'=\kappa(|g|^2-4|R|^2/\kappa)/(4b)`。 -/
theorem frame_wronskian {κ b : ℝ} {g g' u R R' : ℂ} (hk : 0 < κ) (hb : 0 < b)
    (hr : R = conj (g' * b - g * u))
    (hr' : R' = u / b * R + (κ:ℂ) * conj g / (4*b)) :
    R' * g - R * g' = ((κ * (‖g‖^2 - 4/κ * ‖R‖^2) / (4*b) : ℝ) : ℂ) := by
  have hc : conj R = g' * b - g * u := by rw [hr,starRingEnd_self_apply]
  have he (z : ℂ) : (↑(‖z‖^2) : ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [hr',Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_mul (4/κ),he,he,hc]
  push_cast
  field_simp
  ring

@[expose] def devQuot (κ : ℝ) (R g : ℂ → ℂ) (z : ℂ) := ((2 / √κ : ℝ) : ℂ) * R z / g z

/-- **全纯商给出双曲度量**　设 $`\kappa>0,t\in\mathbb R,z\in\mathbb C`，
$`g,R` 在 $`z` 复可微。若在 $`z` 有
$`W=|g|^2-4|R|^2/\kappa>0` 且 $`R'g-Rg'=\kappa W/(4e^{-t/2})`，
则 $`F=2R/(\sqrt\kappa g)` 在 $`z` 复可微且 $`|F(z)|<1`，
$`\kappa e^t=4|F'(z)|^2/(1-|F(z)|^2)^2`。 -/
theorem quotient_metric {κ t : ℝ} {R g : ℂ → ℂ} {z R' : ℂ} (hk : 0 < κ)
    (hg : DifferentiableAt ℂ g z) (hr : HasDerivAt R R' z)
    (hw : 0 < ‖g z‖^2 - 4/κ * ‖R z‖^2)
    (hd : R' * g z - R z * deriv g z =
      ((κ * (‖g z‖^2 - 4/κ * ‖R z‖^2) / (4*exp (-t/2)) : ℝ) : ℂ)) :
    let F := devQuot κ R g
    DifferentiableAt ℂ F z ∧ ‖F z‖ < 1 ∧
      κ * exp t = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2 := by
  intro F
  have hgs : 0 < ‖g z‖^2 := lt_of_le_of_lt (by positivity) (sub_pos.mp hw)
  have hn : g z ≠ 0 := by intro h; simp [h] at hgs
  let w := ‖g z‖^2 - 4/κ * ‖R z‖^2
  have hp : (2 / √κ)^2 = 4 / κ := by
    rw [div_pow,sq_sqrt hk.le]; norm_num
  have hd' : 1 - ‖F z‖^2 = w / ‖g z‖^2 := by
    unfold F devQuot w
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,div_pow,mul_pow,sq_abs,hp,
      sub_div,div_self hgs.ne']
  have hlt := div_pos hw hgs
  have H : HasDerivAt F ((((2/√κ : ℝ) : ℂ) * R' * g z -
      ((2/√κ : ℝ) : ℂ) * R z * deriv g z) / g z ^ 2) z :=
    (hr.const_mul _).div hg.hasDerivAt hn
  refine ⟨H.differentiableAt,?_,?_⟩
  · rw [← show 1-‖F z‖^2 = _ from hd'] at hlt
    nlinarith [norm_nonneg (F z)]
  · have he : exp (-t/2) ^ 2 = (exp t)⁻¹ := by
      rw [sq,← exp_add,add_halves,exp_neg]
    change 0 < w at hw
    change R' * g z - R z * deriv g z = ((κ * w / (4*exp (-t/2)) : ℝ) : ℂ) at hd
    rw [hd',H.deriv,mul_assoc,mul_assoc _ (R z),← mul_sub,hd,norm_div,norm_mul,
      Complex.norm_real,Complex.norm_real,norm_pow,div_pow,mul_pow,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,hp,
      div_pow (κ*w),mul_pow 4,he]
    have hg' := norm_pos_iff.mpr hn
    field_simp

end GeometricAnalysis.NegativeLiouville
end
