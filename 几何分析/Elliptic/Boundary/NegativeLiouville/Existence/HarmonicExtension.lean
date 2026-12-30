module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.HarmonicExtensionTrace
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathPhi
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

set_option doc.verso true

/-!
# 光滑实值边界数据的调和延拓
-/

public noncomputable section
open Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.HarmonicExtension Complex
open scoped ComplexConjugate Real

variable {H G h K : Scalar}

/-- **光滑圆周数据的全平面光滑延拓及盘内调和性**　若
$`t\mapsto h(e^{it})` 光滑，则存在 $`H\in C^\infty(\mathbb C,\mathbb R)`
在单位开盘调和、在闭盘连续且 $`h=H` 于圆周。 -/
theorem harmonic_extension_global (hs : ContDiff ℝ ∞ (h ∘ circleMap 0 1)) :
    ∃ H : Scalar, ContDiff ℝ ∞ H ∧ HarmonicContOnCl H (ball 0 1) ∧ EqOn h H Y := by
  let f : ℝ → ℂ := ofReal ∘ h ∘ circleMap 0 1
  have hf : ContDiff ℝ ∞ f := ofRealCLM.contDiff.comp hs
  have hp : Function.Periodic f (2*π) := ((periodic_circleMap 0 1).comp h).comp ofReal
  have hr (t : ℝ) : conj (f t) = f t := Complex.conj_ofReal _
  obtain ⟨g,hg,he⟩ := closed_extension (positive_series_smooth hf hp)
  let H : Scalar := fun z ↦ (2 * g z - coeff f 0).re
  have hc : ContDiff ℝ ∞ H :=
    reCLM.contDiff.comp ((contDiff_const.mul hg).sub contDiff_const)
  have hd : DifferentiableOn ℂ g (ball 0 1) := by
    refine DifferentiableOn.congr ?_ (he.mono ball_subset_closedBall)
    exact fun _ hz ↦ (positive_series_deriv hf hp hz).differentiableAt.differentiableWithinAt
  refine ⟨H,hc,⟨fun z hz ↦ ?_,hc.continuous.continuousOn⟩,fun z hz ↦ ?_⟩
  · have ha : AnalyticAt ℂ (fun w ↦ 2 * g w - coeff f 0) z :=
      (analyticAt_const.mul (hd.analyticOnNhd isOpen_ball z hz)).sub analyticAt_const
    exact ha.harmonicAt_re
  · have hθ : circleMap 0 1 z.arg = z := by
      simpa only [mem_sphere_zero_iff_norm.mp hz] using circleMap_zero_norm_arg z
    have htr := congrArg Complex.re (positive_series_trace hf hp hr z.arg)
    change (↑(h (circleMap 0 1 z.arg)) : ℂ).re = _ at htr
    rw [hθ,← he (sphere_subset_closedBall hz),Complex.ofReal_re] at htr
    simpa [H] using htr

/-- **标量存在性问题中的调和延拓**　若 $`t\mapsto h(e^{it})` 光滑，
则存在 $`H:\mathbb C\to\mathbb R` 在闭盘每点附近光滑，在开盘调和，
在闭盘连续，且 $`h=H` 于圆周。 -/
theorem harmonic_extension (hs : ContDiff ℝ ∞ (h ∘ circleMap 0 1)) :
    ∃ H : Scalar, (∀ z ∈ X, ContDiffAt ℝ ∞ H z) ∧
      HarmonicContOnCl H (ball 0 1) ∧ EqOn h H Y := by
  obtain ⟨H,hH,hh,he⟩ := harmonic_extension_global hs
  exact ⟨H,fun _ _ ↦ hH.contDiffAt,hh,he⟩

/-- **调和延拓在闭盘上的唯一性**　若 $`H,G` 在开盘调和、闭盘连续，
且在圆周相等，则二者在整个闭盘相等。 -/
theorem harmonic_extension_unique (hH : HarmonicContOnCl H (ball 0 1))
    (hG : HarmonicContOnCl G (ball 0 1)) (he : EqOn H G Y) : EqOn H G X := by
  have hc : ContinuousOn H X := by
    simpa [X,closure_ball (0 : ℂ) one_ne_zero] using hH.continuousOn
  have hd : ContinuousOn G X := by
    simpa [X,closure_ball (0 : ℂ) one_ne_zero] using hG.continuousOn
  intro x hx
  exact le_antisymm
    (hH.harmonicOnNhd.subharmonicOn.le_of_le_sphere hc hG.harmonicOnNhd hd
      (fun _ hy ↦ (he hy).le) x hx)
    (hG.harmonicOnNhd.subharmonicOn.le_of_le_sphere hd hH.harmonicOnNhd hc
      (fun _ hy ↦ (he hy).symm.le) x hx)

end GeometricAnalysis.NegativeLiouville
end

