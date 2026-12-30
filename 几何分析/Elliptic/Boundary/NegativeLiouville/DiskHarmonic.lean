module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import «几何分析».DiskAnalysis.Green
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

set_option doc.verso true

/-!
# 圆盘的调和延拓算子

记 $`D=B_1(0)\subset\mathbb C,\ X=\overline D,\ Y=\partial D`。
闭盘上的连续实函数按 $`X` 外取圆心值的方式延拓至 $`\mathbb C`。
-/

public noncomputable section
open Filter Metric Set InnerProductSpace
open scoped Topology
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **圆盘上连续边值的调和延拓**　任给 $`u\in C(X,\mathbb R)`，
存在 $`w\in C(X,\mathbb R)` 满足 $`w=u` 于 $`Y`，且 $`w` 在 $`D` 调和。 -/
theorem exists_harmonic_disk (u : DiskFunction) :
    ∃ w : DiskFunction, EqOn (diskExtension w) (diskExtension u) Y ∧
      HarmonicOnNhd (diskExtension w) (ball (0 : ℂ) 1) := by
  obtain ⟨g,hg,hc,he⟩ := TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    ((continuousOn_diskExtension u).mono sphere_subset_closedBall)
  let w : DiskFunction := ⟨_,continuousOn_iff_continuous_domRestrict.mp hc⟩
  have hw : EqOn (diskExtension w) g X := by
    intro z hz
    change g (diskValue z) = g z
    rw [diskValue_eq (mem_closedBall_zero_iff.mp hz)]
  refine ⟨w,(hw.mono sphere_subset_closedBall).trans he,?_⟩
  intro z hz
  refine (harmonicAt_congr_nhds ?_).mpr (hg z hz)
  filter_upwards [isOpen_ball.mem_nhds hz] with x hx using hw (ball_subset_closedBall hx)

/-- **圆盘调和延拓的线性与有界性**　存在连续线性算子
$`P:C(X,\mathbb R)\to C(X,\mathbb R)`，使得对每个 $`u\in C(X,\mathbb R)`，
有 $`Pu=u` 于 $`Y`，$`Pu` 在 $`D` 中调和且 $`\|Pu\|_\infty\le\|u\|_\infty`。 -/
theorem exists_harmonic_projection :
    ∃ P : DiskFunction →L[ℝ] DiskFunction, ∀ u : DiskFunction,
      EqOn (diskExtension (P u)) (diskExtension u) Y ∧
      HarmonicOnNhd (diskExtension (P u)) (ball (0 : ℂ) 1) ∧ ‖P u‖ ≤ ‖u‖ := by
  choose E he hh using exists_harmonic_disk
  have hval (w : DiskFunction) (z : DiskPoint) : diskExtension w z = w z := by
    rw [diskExtension,show diskValue z = z from
      Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp z.property))]
  have huniq (u w : DiskFunction) (hw : HarmonicOnNhd (diskExtension w) (ball (0 : ℂ) 1))
      (hwy : EqOn (diskExtension w) (diskExtension u) Y) : E u = w := by
    have h := TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall 0 1)
      (continuousOn_diskExtension (E u)) (continuousOn_diskExtension w)
      (by rw [interior_closedBall _ one_ne_zero]; exact hh u)
      (by rwa [interior_closedBall _ one_ne_zero])
      (fun z hz ↦ by
        rw [frontier_closedBall _ one_ne_zero] at hz
        exact (he u hz).trans (hwy hz).symm)
    ext z
    rw [← hval _ z,← hval w z]
    exact h z.property
  let P : DiskFunction →ₗ[ℝ] DiskFunction :=
    { toFun := E
      map_add' := fun u v ↦ huniq (u+v) (E u+E v) ((hh u).add (hh v)) (by
        intro z hz
        exact congrArg₂ (· + ·) (he u hz) (he v hz))
      map_smul' := fun c u ↦ huniq (c • u) (c • E u) ((hh u).const_smul) (by
        intro z hz
        exact congrArg (c • ·) (he u hz)) }
  have hb (u : DiskFunction) : ‖P u‖ ≤ ‖u‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z ↦ ?_
    change ‖E u z‖ ≤ ‖u‖
    rw [← hval,Real.norm_eq_abs]
    refine TauCeti.abs_le_of_harmonicOnNhd_of_abs_le_frontier (isCompact_closedBall 0 1)
      (continuousOn_diskExtension (E u)) (by rw [interior_closedBall _ one_ne_zero]; exact hh u)
      ?_ z.property
    intro x hx
    rw [frontier_closedBall _ one_ne_zero] at hx
    rw [he u hx,← Real.norm_eq_abs]
    exact u.norm_coe_le_norm _
  exact ⟨P.mkContinuous 1 (by simpa using hb), fun u ↦ ⟨he u,hh u,hb u⟩⟩

end GeometricAnalysis.NegativeLiouville
end
