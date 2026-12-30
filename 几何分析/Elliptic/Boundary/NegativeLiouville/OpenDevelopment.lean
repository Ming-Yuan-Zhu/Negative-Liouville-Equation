module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.QuotientMetric
public import «几何分析».Elliptic.Boundary.NegativeLiouville.InteriorFrame
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DiskODE
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Conditional
import «几何分析».DiskAnalysis.ComplexDerivatives
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 从圆盘弱解的去点极限构造开盘展开
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.ComplexDerivatives
open scoped ComplexConjugate ContDiff Laplacian

variable {s : ℕ → Solution} {K h v : Scalar} {p : ℂ} {y : ℕ → ℂ}

/-- **常负曲率圆盘的全纯展开**　设 $`\kappa>0`，$`v` 在开盘光滑并满足
$`\Delta v=2\kappa e^v`。则存在 $`F:D\to D` 全纯，$`F(0)=0`，
且 $`\kappa e^v=4|F'|^2/(1-|F|^2)^2` 于 $`D`。 -/
theorem disk_development {κ : ℝ} (hκ : 0 < κ)
    (hv : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ v z ∧ Δ v z = 2 * κ * exp (v z)) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ < 1 ∧
        κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2 := by
  have hm (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :=
    invFactor_mixed_eq (v := v) (κ := κ) ⟨(hv z hz).1.of_le (by simp),(hv z hz).2⟩
  have hs : DifferentiableOn ℂ (stressCoeff (liftReal (invFactor v))) (ball (0:ℂ) 1) := by
    refine stressCoeff_holomorphic (κ := (κ:ℂ)/4) isOpen_ball ?_ ?_ ?_
    · exact fun z hz ↦ ConformalCalculus.liftReal_smooth (((hv z hz).1.neg.div_const 2).exp)
    · exact fun _ _ ↦ Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
    · intro z hz
      rw [ConformalCalculus.dbar_liftReal]
      exact hm z hz
  let w := liftReal (invFactor v)
  obtain ⟨g,hg,h0,hg0,ho⟩ := disk_ode hs (dz w 0 / w 0)
  let R := frameR w g
  have hw (z : ℂ) : 0 < invFactor v z := exp_pos _
  have hn : w 0 ≠ 0 := Complex.ofReal_ne_zero.mpr (hw 0).ne'
  have hR : R 0 = 0 := by
    simp only [R,frameR,frameA,hg0,h0,div_mul_cancel₀ _ hn,one_mul,sub_self,map_zero]
  let F := devQuot κ R g
  have hs (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      DifferentiableAt ℂ F z ∧ ‖F z‖ < 1 ∧
        κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2 := by
    obtain ⟨hder,he⟩ := interior_frame (v := v) hκ
      (fun x hx ↦ (hv x hx).1) hg ho hm z hz
    have hpos : 0 < ‖g z‖^2 - 4/κ * ‖R z‖^2 := by
      change _ / _ = (‖g 0‖^2 - 4/κ * ‖R 0‖^2)/invFactor v 0 at he
      rw [h0,hR,norm_one,norm_zero] at he
      apply (div_pos_iff_of_pos_right (hw z)).mp
      rw [he]; simpa using (hw 0)
    refine quotient_metric (t := v z) hκ (hg _ hz).differentiableAt hder hpos ?_
    exact frame_wronskian (u := dz w z) hκ (hw z) rfl rfl
  refine ⟨F,by simp [F,devQuot,hR],?_,fun z hz ↦ (hs z hz).2⟩
  exact DifferentiableOn.analyticOnNhd
    (fun z hz ↦ (hs z hz).1.differentiableWithinAt) isOpen_ball

/-- **开盘上的归一化全纯展开**　设 $`v` 为上述放大峰极限，$`K(p)\ne0`。
存在 $`D` 上全纯的 $`F:D\to D`，满足 $`F(0)=0` 且对每个 $`z\in D`，
$`|K(p)|e^{v(z)}=4|F'(z)|^2/(1-|F(z)|^2)^2`。 -/
theorem PeakLimit.open_development (hl : PeakLimit s y p K h v) (hk : K p ≠ 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ < 1 ∧
        |K p| * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2 := by
  exact disk_development (abs_pos.mpr hk) hl.interior_smooth

end GeometricAnalysis.NegativeLiouville
end
