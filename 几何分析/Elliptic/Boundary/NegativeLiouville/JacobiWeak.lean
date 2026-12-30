module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakLimit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 去点圆盘上 Jacobi 方程的分部积分
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


open scoped Laplacian
variable {q : ℂ} {κ ρ L : ℝ} {v g : Scalar}

/-- **避开单点的二阶延拓**　若 $`g` 在 $`X\setminus\{q\}` 各点附近 $`C^2`，
$`q\notin\operatorname{tsupp} f`，则存在在 $`X` 各点附近 $`C^2` 的函数 $`G`，
在 $`\operatorname{tsupp} f` 每一点附近等于 $`g`。 -/
theorem extend_away {f : Scalar} (hg : ∀ x ∈ X, x ≠ q → ContDiffAt ℝ 2 g x)
    (hz : q ∉ tsupport f) :
    ∃ G : Scalar, (∀ x ∈ X, ContDiffAt ℝ 2 G x) ∧
      ∀ x ∈ tsupport f, G =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport f).isOpen_compl.mem_nhds hz)
  let χ : ContDiffBump q := ⟨r/4, r/2, by positivity, by linarith⟩
  let G := fun z ↦ (1 - χ z) * g z
  refine ⟨G,?_,?_⟩
  · intro z hz
    by_cases h : z = q
    · subst z
      have hq : G =ᶠ[𝓝 q] Function.const ℂ 0 := by
        filter_upwards [ball_mem_nhds q χ.rIn_pos] with x hx
        simp [G,χ.one_of_mem_closedBall (ball_subset_closedBall hx)]
      exact contDiffAt_const.congr_of_eventuallyEq hq
    exact (contDiffAt_const.sub χ.contDiff.contDiffAt).mul (hg z hz h)
  intro z hz
  have hd : r ≤ dist z q := le_of_not_gt fun h ↦ hs (mem_ball.mpr h) hz
  have ht : χ.rOut < dist z q := (half_lt_self hr).trans_le hd
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds ht)] with x hx
  change χ.rOut < dist x q at hx
  simp [G,χ.zero_of_le_dist (le_of_lt hx)]

/-- **去点经典方程给出 Jacobi 测试恒等式**　设 $`g` 在 $`X\setminus\{q\}`
每点附近为 $`C^2`，在该集合 $`1\le g\le L` 且 $`\Delta g=2\kappa e^v g`，
在 $`Y\setminus\{q\}` 满足 $`\partial_\nu g=\rho e^{v/2}g`，其中
$`\kappa,\rho,L\in\mathbb R`，$`v:\mathbb C\to\mathbb R`。
则 $`g` 满足上述 Jacobi 弱式和取值界。 -/
theorem Jacobi.of_classical (hg : ∀ x ∈ X, x ≠ q → ContDiffAt ℝ 2 g x)
    (hb : ∀ x ∈ X, x ≠ q → 1 ≤ g x ∧ g x ≤ L)
    (ha : ∀ x ∈ X, x ≠ q → Δ g x = 2 * κ * exp (v x) * g x)
    (hn : ∀ x ∈ Y, x ≠ q → fderiv ℝ g x x = ρ * exp (v x/2) * g x) :
    Jacobi q κ ρ L v g := by
  refine ⟨fun x hx he ↦ (hg x hx he).of_le (by decide),hb,?_⟩
  intro f hf hz
  obtain ⟨G,hG,hGe⟩ := extend_away hg hz
  have hi : (∫ x, inner ℝ (∇ g x) (∇ f x) ∂area) =
      ∫ x, inner ℝ (∇ f x) (∇ G x) ∂area := by
    apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_comm]
    by_cases hs : x ∈ tsupport f
    · rw [(hGe x hs).gradient_eq]
    rw [(notMem_tsupport_iff_eventuallyEq.mp hs).gradient_eq, show ∇ (0 : Scalar) x = 0 from
      gradient_const x 0,
      inner_zero_left, inner_zero_left]
  have hd : (∫ x, f x * Δ G x ∂area) =
      2*κ * (∫ x, exp (v x) * g x * f x ∂area) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [area_mem] with x hx
    by_cases hs : x ∈ tsupport f
    · rw [(laplacian_congr_nhds (hGe x hs)).eq_of_nhds,ha x hx (by rintro rfl; contradiction)]
      ring
    simp [(notMem_tsupport_iff_eventuallyEq.mp hs).eq_of_nhds]
  have hy : (∫ x, f x * inner ℝ (∇ G x) x ∂ds) =
      ρ * (∫ x, exp (v x/2) * g x * f x ∂ds) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ds_mem] with x hx
    by_cases hs : x ∈ tsupport f
    · rw [(hGe x hs).gradient_eq,inner_gradient_left,hn x hx (by rintro rfl; contradiction)]
      ring
    simp [(notMem_tsupport_iff_eventuallyEq.mp hs).eq_of_nhds]
  rw [hi,disk_transpose hf hG,hd,hy,sub_add_cancel]

end GeometricAnalysis.NegativeLiouville
end
