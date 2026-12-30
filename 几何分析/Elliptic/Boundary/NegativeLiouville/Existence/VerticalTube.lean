module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.VerticalInverse
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitTube

set_option doc.verso true

/-!
# 紧参数盘上的逆族与零点识别
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {K G H : Scalar} {c a ρ : ℝ}
local notation "𝓔" => DiskFunction × ℂ

/-- **紧参数盘上的横向逆族**　设 $`E` 为实 Banach 空间，$`p:\overline D\to\mathbb R\times E`
连续，$`R:\mathbb R\times E\to E` 在每个 $`p(z)` 附近为 $`C^1`，且
$`A_z y=DR(p(z))[0,y]` 可逆。则 $`DR(p(z))` 及 $`A_z^{-1}` 均按算子范数连续，
并存在统一的逆范数上界。 -/
theorem vertical_continuity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℂ → ℝ × E} {R : ℝ × E → E}
    (hp : ContinuousOn p X) (hr : ∀ z ∈ X, ContDiffAt ℝ 1 R (p z))
    (hi : ∀ z ∈ X, (verticalPart (fderiv ℝ R (p z))).IsInvertible) :
    ContinuousOn (fun z ↦ fderiv ℝ R (p z)) X ∧
    ContinuousOn (fun z ↦ (verticalPart (fderiv ℝ R (p z))).inverse) X ∧
    ∃ C : ℝ, ∀ z ∈ X, ‖(verticalPart (fderiv ℝ R (p z))).inverse‖ ≤ C := by
  have hD : ContinuousOn (fun z ↦ fderiv ℝ R (p z)) X := fun z hz ↦
    ((hr z hz).continuousAt_fderiv (by decide)).comp_continuousWithinAt (hp z hz)
  have hA : ContinuousOn (fun z ↦ verticalPart (fderiv ℝ R (p z))) X :=
    hD.clm_comp continuousOn_const
  have hB : ContinuousOn (fun z ↦ (verticalPart (fderiv ℝ R (p z))).inverse) X := fun z hz ↦
    ((hi z hz).contDiffAt_map_inverse (n := 1)).continuousAt.comp_continuousWithinAt
      (f := fun z ↦ verticalPart (fderiv ℝ R (p z))) (hA z hz)
  exact ⟨hD,hB,(isCompact_closedBall _ _).exists_bound_of_continuousOn hB⟩

/-- **零扰动下的残差等式**　设 $`K,G,H` 于闭盘附近为 $`C^1`，$`c,a,t\in\mathbb R`，
$`T_0 u=u`。则对 $`v\in C(\overline D)`，$`R((0,u,0)+(t,v,0))=R(0,u,0)`
当且仅当 $`T_t(u+v)=u+v` 且 $`P(u+v)=P(u)`。 -/
theorem tilt_zero_iff (hK : Test K) (hG : Test G) (hH : Test H)
    {u : DiskFunction} (hu : generalOperator c a hK hG hH 0 u = u)
    (t : ℝ) (v : DiskFunction) :
    let R := tiltResidual c a (restrictTest hK) (restrictTest hG) (restrictTest hH)
    R ((0,u,0) + (t,v,0)) = R (0,u,0) ↔
      generalOperator c a hK hG hH t (u+v) = u+v ∧ orbitSlice (u+v) = orbitSlice u := by
  intro R
  unfold generalOperator at hu ⊢
  rw [show (((0:ℝ),u,(0:ℂ)) + (t,v,0)) = (t,u+v,0) by simp]
  simp only [R,tiltResidual,tiltOperator_zero,hu,sub_self,Prod.mk.injEq,sub_eq_zero,
    orbitGauge_eq_iff]
  exact and_congr_left' eq_comm

end GeometricAnalysis.NegativeLiouville
end

