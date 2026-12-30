module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import TauCeti.Analysis.Calculus.Gradient
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Module

set_option doc.verso true

/-!
# 边界势的微分与恒曲率路径
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

/-- **边界势**　只在 $`H^2+K>0` 的开邻域使用此表达式。 -/
@[expose] def Phi (K H : Scalar) (z : ℂ) : ℝ := H z + Real.sqrt ((H z)^2 + K z)

variable {H K : Scalar} {z : ℂ}

/-- **边界势的局部正则性**　若 $`H,K` 在 $`z` 处为 $`C^m` 函数且
$`H(z)^2+K(z)>0`，则 $`\Phi=H+\sqrt{H^2+K}` 在 $`z` 处为 $`C^m`。 -/
theorem smooth_Phi {m : ℕ∞ω} (hH : ContDiffAt ℝ m H z) (hK : ContDiffAt ℝ m K z)
    (hx : 0 < (H z)^2 + K z) : ContDiffAt ℝ m (Phi K H) z :=
  hH.add (((hH.pow 2).add hK).sqrt hx.ne')

/-- **边界势的梯度**　若 $`H,K` 在 $`z` 处可微且 $`H(z)^2+K(z)>0`，
则 $`\nabla\Phi=\nabla H+(2\sqrt{H^2+K})^{-1}(2H\nabla H+\nabla K)` 于 $`z`。 -/
theorem gradient_Phi (hH : DifferentiableAt ℝ H z) (hK : DifferentiableAt ℝ K z)
    (hx : 0 < (H z)^2 + K z) :
    ∇ (Phi K H) z = ∇ H z +
      (1 / (2 * √((H z)^2 + K z))) • ((2 * H z) • ∇ H z + ∇ K z) := by
  have hd := hH.hasFDerivAt.add (((hH.hasFDerivAt.pow 2).add hK.hasFDerivAt).sqrt hx.ne')
  exact hd.hasGradientAt.gradient.trans (by simp [gradient,two_mul])

/-- **恒曲率变形的梯度**　对 $`t\in\mathbb R`，若 $`H` 在 $`z` 处可微且
$`H(z)^2>t`，则 $`\nabla\Phi_{-t}=(1+H/\sqrt{H^2-t})\nabla H` 于 $`z`。 -/
theorem gradient_Phi_of_const {t : ℝ} (hH : DifferentiableAt ℝ H z)
    (hx : 0 < (H z)^2 - t) :
    ∇ (Phi (fun _ ↦ -t) H) z = (1 + H z / √((H z)^2 - t)) • ∇ H z := by
  rw [gradient_Phi hH (differentiableAt_const _) (by simpa only [sub_eq_add_neg] using hx)]
  rw [show ∇ (fun _ : ℂ ↦ -t) z = 0 from gradient_const z (-t),add_zero,smul_smul,
    add_smul,one_smul,← sub_eq_add_neg]
  congr 2
  field_simp

end GeometricAnalysis.NegativeLiouville
end

