module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.VerticalTube
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.TubeContinuation

set_option doc.verso true

/-!
# 增广曲率方程的乘积度延拓
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {K G H : Scalar} {c a ρ : ℝ}
local notation "𝓔" => DiskFunction × ℂ

/-- **曲率轨道的乘积度延拓**　设 $`c<a<2c`，$`K,G,H` 在闭盘附近为 $`C^1`，
$`H` 在盘内调和。取 $`0<\rho<1`，若 $`z\mapsto M(\rho z)` 在圆周上
绕数非零，且存在 $`L>0` 使得对所有 $`0<t\le1`、$`T_t w=w` 和
$`z\in\overline D`，$`P(w)=P(U_{\rho z})` 蕴含
$`|z|<1,\ \|w-U_{\rho z}\|\le Lt`，则 $`T_1` 有不动点。 -/
theorem orbit_continuation (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) (hρ : ρ ∈ Ioo (0:ℝ) 1)
    (hw : boundaryWinding (fun z ↦ initialVector c a K G H (ρ • z)) ≠ 0)
    {L : ℝ} (hl : 0 < L)
    (hf : ∀ t ∈ Ioc (0:ℝ) 1, ∀ w, generalOperator c a hK hG hH t w = w →
      ∀ z ∈ X, orbitSlice w = orbitSlice (tubeOrbit c a ρ z) →
        ‖z‖ < 1 ∧ ‖w - tubeOrbit c a ρ z‖ ≤ L*t) :
    ∃ w, generalOperator c a hK hG hH 1 w = w := by
  let U := tubeOrbit c a ρ
  let p := fun z ↦ ((0:ℝ),U z,(0:ℂ))
  let R := tiltResidual c a (restrictTest hK) (restrictTest hG) (restrictTest hH)
  let D := fun z ↦ fderiv ℝ R (p z)
  let A := fun z ↦ verticalPart (D z)
  have hp : ContinuousOn p X := continuousOn_const.prodMk
    ((continuousOn_tubeOrbit hca hac hρ).prodMk continuousOn_const)
  have hr : ∀ z ∈ X, ContDiffAt ℝ 1 R (p z) :=
    fun z _ ↦ smooth_tiltResidual hca hac _ _ _ (U z)
  have hinv (z : ℂ) (hz : z ∈ X) :=
    tilt_invertible hca hac hK hG hH hhar (tubeOrbit_param hρ hz) (tubeOrbit_eq hca hac hρ hz)
  have hi : ∀ z ∈ X, (A z).IsInvertible := fun z hz ↦ (hinv z hz).2.1
  obtain ⟨hD,hB,_⟩ := vertical_continuity hp hr hi
  have hfix (z : ℂ) (hz : z ∈ X) : generalOperator c a hK hG hH 0 (U z) = U z :=
    (initial_fixed_iff hca hac hK hG hH _).mpr
      ⟨ρ • z,tubeOrbit_param hρ hz,tubeOrbit_eq hca hac hρ hz⟩
  have ht : ∀ t ∈ Ioc (0:ℝ) 1, ∀ z ∈ X, ∀ v : DiskFunction,
      R (p z + (t,v,0)) = R (p z) → ‖z‖ < 1 ∧ ‖v‖ ≤ L*t := by
    intro t ht z hz v he
    obtain ⟨h₁,h₂⟩ := (tilt_zero_iff hK hG hH (hfix z hz) t v).mp he
    have h := hf t ht (U z + v) h₁ z hz h₂
    change ‖z‖ < 1 ∧ ‖U z + v - U z‖ ≤ L*t at h
    rwa [add_sub_cancel_left] at h
  have ha : 0 < (a-c)/a := div_pos (sub_pos.mpr hca) (by linarith)
  obtain ⟨z,hz,v,hv⟩ := tube_continuation hp hD hB
    (fun z hz ↦ (hr z hz).hasStrictFDerivAt_fderiv (by decide))
    (fun z hz y ↦ (hi z hz).inverse_apply_self y)
    (fun z hz ↦ (hi z hz).inverse.injective)
    (fun z hz ↦ (hinv z hz).1) (continuous_tiltResidual _ _ _ _ _)
    (tiltResidual_compact _ _ _ _ _) ha hw
    (fun z hz ↦ (hinv z (sphere_subset_closedBall hz)).2.2) hl ht
  exact ⟨U z + v,((tilt_zero_iff hK hG hH (hfix z hz) 1 v).mp hv).1⟩

end GeometricAnalysis.NegativeLiouville
end

