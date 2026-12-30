module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.MobiusFlux
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import «几何分析».DiskAnalysis.DiskGeometry
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FieldSimp

set_option doc.verso true

/-!
# 曲率方程的正函数表示与原弱解
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskGeometry.PID

variable {u K h q : Scalar}

/-- **经典方程到圆盘弱解**　设 $`K\in C^1(X), h|_Y\in C^1(Y)`，$`K\le0` 于闭盘。
若 $`u` 在闭盘各点附近为 $`C^2`，且在开盘满足 $`-\Delta u=2Ke^u`，
在圆周满足 $`\partial_\nu u+2=2he^{u/2}`，则存在原标量弱解，系数和函数恰为 $`K,h,u`。 -/
theorem solution_of_classical (hk : ContDiffOn ℝ 1 K X) (hn : ∀ x ∈ X, K x ≤ 0)
    (hr : ContDiff ℝ 1 (h ∘ circleMap 0 1))
    (hu : ∀ x ∈ X, ContDiffAt ℝ 2 u x)
    (he : ∀ x ∈ ball (0 : ℂ) 1, -Δ u x = 2 * K x * exp (u x))
    (hb : ∀ x ∈ Y, inner ℝ (∇ u x) x + 2 = 2 * h x * exp (u x / 2)) :
    ∃ s : Solution, s.K = K ∧ s.h = h ∧ s.u = u := by
  have htest : Test u := fun x hx ↦ (hu x hx).of_le (by decide)
  refine ⟨⟨K,h,u,hk,hr,htest,?_⟩,rfl,rfl,rfl⟩
  intro φ hφ
  have hc (x : ℂ) (hx : x ∈ X) : ContDiffAt ℝ 1 (∇ u) x :=
    (hu x hx).gradient_right (by decide)
  have hl (x : ℂ) (_hx : x ∈ X) : areaDiv (∇ u) x = Δ u x := by
    rw [TauCeti.laplacian_eq_trace_fderiv_gradient,
      LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI]
    simp [Fin.sum_univ_two,Complex.inner,areaDiv]
  have hf := flux_general (fun x ↦ φ x • ∇ u x) (fun x hx ↦ (hφ x hx).smul (hc x hx))
  have hA : Integrable (fun x ↦ density K u x * φ x) area :=
    int_area ((hk.continuousOn.abs.mul htest.cont.rexp).mul hφ.cont)
  have hE : Integrable (fun x ↦ inner ℝ (∇ u x) (∇ φ x)) area :=
    int_area (htest.grad.inner hφ.grad)
  have hg : (∫ x, areaDiv (fun y ↦ φ y • ∇ u y) x ∂area) =
      2 * (∫ x, density K u x * φ x ∂area) +
      ∫ x, inner ℝ (∇ u x) (∇ φ x) ∂area := by
    rw [← integral_const_mul,← integral_add (hA.const_mul _) hE]
    refine integral_congr_ae ?_
    have hd : ∀ᵐ x ∂area, x ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
    filter_upwards [hd] with x hx
    have hx' := ball_subset_closedBall hx
    rw [areaDiv_smul ((hφ x hx').differentiableAt one_ne_zero)
      ((hc x hx').differentiableAt one_ne_zero),hl x hx',← inner_gradient_left,
      real_inner_comm,density,abs_of_nonpos (hn x hx'),neg_eq_iff_eq_neg.mp (he x hx)]
    ring
  have hj : (∫ x, inner ℝ (φ x • ∇ u x) x ∂ds) =
      2 * (∫ x, (lineDensity h u x - 1) * φ x ∂ds) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ds_mem] with x hx
    rw [real_inner_smul_left,eq_sub_of_add_eq (hb x hx),lineDensity]
    ring
  have heq := hj.symm.trans (hf.trans hg)
  linarith only [heq]

/-- **正函数的曲率表示**　设 $`K\in C^1(X)` 非正，$`h|_Y\in C^1(Y)`，
$`q` 在闭盘各点附近 $`C^2` 且在闭盘上为正。若 $`q\Delta q-|\nabla q|^2=K` 于开盘，
$`q-\partial_\nu q=h` 于圆周，则 $`u=-2\log q` 为系数恰为 $`K,h` 的原方程弱解。 -/
theorem solution_of_factor (hk : ContDiffOn ℝ 1 K X) (hn : ∀ x ∈ X, K x ≤ 0)
    (hr : ContDiff ℝ 1 (h ∘ circleMap 0 1))
    (hq : ∀ x ∈ X, ContDiffAt ℝ 2 q x) (hp : ∀ x ∈ X, 0 < q x)
    (he : ∀ x ∈ ball (0 : ℂ) 1, q x * Δ q x - ‖∇ q x‖ ^ 2 = K x)
    (hb : ∀ x ∈ Y, q x - inner ℝ (∇ q x) x = h x) :
    ∃ s : Solution, s.K = K ∧ s.h = h ∧ s.u = fun x ↦ -2 * log (q x) := by
  have hd (x : ℂ) (hx : x ∈ X) : ContDiffAt ℝ 2 (fun z ↦ log (q z)) x :=
    (hq x hx).log (hp x hx).ne'
  refine solution_of_classical hk hn hr (fun x hx ↦ contDiffAt_const.mul (hd x hx)) ?_ ?_
  · intro x hx
    have hx' := ball_subset_closedBall hx
    have hpos := hp x hx'
    have hE : exp (-2 * log (q x)) = (q x ^ 2)⁻¹ := by
      rw [neg_mul,exp_neg,two_mul,exp_add,exp_log hpos,sq]
    rw [hE,← he x hx]
    change -Δ ((-2 : ℝ) • fun z ↦ log (q z)) x = _
    rw [laplacian_smul _ (hd x hx'),(hq x hx').laplacian_log hpos.ne',smul_eq_mul]
    field_simp
  intro x hx
  have hx' := sphere_subset_closedBall hx
  have hpos := hp x hx'
  have hg := (((hq x hx').differentiableAt (by decide)).hasFDerivAt.log
    hpos.ne').const_mul (-2)
  rw [inner_gradient_left,hg.fderiv,← hb x hx,inner_gradient_left,
    show -2 * log (q x) / 2 = -log (q x) by ring,exp_neg,exp_log hpos]
  change -2 * ((q x)⁻¹ * fderiv ℝ q x x) + 2 = _
  field_simp
  ring

end GeometricAnalysis.NegativeLiouville
end

