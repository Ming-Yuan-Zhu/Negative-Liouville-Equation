module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.HarmonicExtension
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Winding

import TauCeti.Analysis.Calculus.TangentCone.Basic

set_option doc.verso true

/-!
# 边界势的梯度与绕数不依赖调和延拓的盘外取值
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

variable {H G h K : Scalar}

/-- **边界势梯度的延拓无关性**　设 $`K\in\mathrm{Test}`，$`H,G\in\mathrm{Test}`
均在开盘调和、闭盘连续且迹均为 $`h`。若 $`h^2+K>0` 于圆周，则
$`\nabla(H+\sqrt{H^2+K})=\nabla(G+\sqrt{G^2+K})` 于圆周。 -/
theorem harmonic_extension_gradient (hK : Test K) (hH : Test H) (hG : Test G)
    (hu : HarmonicContOnCl H (ball 0 1)) (hv : HarmonicContOnCl G (ball 0 1))
    (hh : EqOn h H Y) (hg : EqOn h G Y) (hp : ∀ x ∈ Y, 0 < (h x)^2 + K x) :
    EqOn (∇ (Phi K H)) (∇ (Phi K G)) Y := by
  have he := harmonic_extension_unique hu hv (hh.symm.trans hg)
  have he' : EqOn (Phi K H) (Phi K G) X := by
    intro z hz
    simp only [Phi,he hz]
  intro x hx
  have hx' := sphere_subset_closedBall hx
  have hU := TauCeti.uniqueDiffOn_closedBall (0:ℂ) zero_lt_one x hx'
  have h1 := smooth_Phi (hH x hx') (hK x hx') (by rw [← hh hx];exact hp x hx)
  have h2 := smooth_Phi (hG x hx') (hK x hx') (by rw [← hg hx];exact hp x hx)
  have hd := fderivWithin_congr' (𝕜 := ℝ) he' hx'
  rw [(h1.differentiableAt one_ne_zero).fderivWithin hU,
    (h2.differentiableAt one_ne_zero).fderivWithin hU] at hd
  simp only [gradient,hd]

/-- **边界梯度非零与绕数的延拓无关性**　设 $`K\in\mathrm{Test}`，
$`H,G\in\mathrm{Test}` 均在开盘调和、闭盘连续且迹均为 $`h`。
若在圆周 $`h>\sqrt{|K|}`，记 $`\Phi_F=F+\sqrt{F^2+K}`，
则 $`\nabla\Phi_H` 和 $`\nabla\Phi_G` 在圆周处处非零的条件等价，
且二者的边界绕数相同。 -/
theorem harmonic_extension_winding (hK : Test K) (hH : Test H) (hG : Test G)
    (hu : HarmonicContOnCl H (ball 0 1)) (hv : HarmonicContOnCl G (ball 0 1))
    (hh : EqOn h H Y) (hg : EqOn h G Y) (hp : ∀ x ∈ Y, √|K x| < h x) :
    ((∀ x ∈ Y, ∇ (Phi K H) x ≠ 0) ↔ (∀ x ∈ Y, ∇ (Phi K G) x ≠ 0)) ∧
      boundaryWinding (∇ (Phi K H)) = boundaryWinding (∇ (Phi K G)) := by
  have he := harmonic_extension_gradient hK hH hG hu hv hh hg fun x hx ↦ by
    have hs := pow_lt_pow_left₀ (hp x hx) (sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    rw [sq_sqrt (abs_nonneg _)] at hs
    linarith [neg_le_abs (K x)]
  exact ⟨⟨fun h x hx ↦ (he hx).symm.trans_ne (h x hx),
    fun h x hx ↦ (he hx).trans_ne (h x hx)⟩,boundaryWinding_congr he⟩

end GeometricAnalysis.NegativeLiouville
end

