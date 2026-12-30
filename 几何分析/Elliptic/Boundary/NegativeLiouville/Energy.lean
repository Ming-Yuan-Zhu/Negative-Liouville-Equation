module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Iteration

set_option doc.verso true

/-!
# 外部截断的弱式估计
记 $`U=X\cap B_r(p)`，$`E=X\setminus U`，
$`\delta=\max(2\pi-B(U)+A(U),0)`，$`F_k=\int_{D\cap E}e^{\min(u,k)}`。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

@[expose] def U (p : ℂ) (r : ℝ) := X ∩ ball p r
@[expose] def E (p : ℂ) (r : ℝ) := X \ U p r
@[expose] def Solution.deficit (s : Solution) (p : ℂ) (r : ℝ) :=
  max (2 * π - s.B (U p r) + s.A (U p r)) 0

variable {p : ℂ} {r : ℝ}

/-- **内区可测性**　对 $`p\in\mathbb C,r\in\mathbb R`，$`U` 为 Borel 集。 -/
theorem measU (p : ℂ) (r : ℝ) : MeasurableSet (U p r) :=
  measurableSet_closedBall.inter measurableSet_ball

/-- **外区可测性**　对 $`p\in\mathbb C,r\in\mathbb R`，$`E` 为 Borel 集。 -/
theorem measE (p : ℂ) (r : ℝ) : MeasurableSet (E p r) :=
  measurableSet_closedBall.diff (measU _ _)

/-- **外区的距离条件**　对 $`x,p\in\mathbb C,r\in\mathbb R`，
$`x\in E\iff x\in X\ \land\ r\le |x-p|`。 -/
theorem memE {x : ℂ} : x ∈ E p r ↔ x ∈ X ∧ r ≤ dist x p := by
  simp only [E, U, Set.mem_sdiff, mem_inter_iff, mem_ball, not_and, not_lt]
  exact ⟨fun h ↦ ⟨h.1, h.2 h.1⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩

/-- **圆盘邻域有正面积**　若 $`p\in Y,r>0`，则 $`|D\cap B_r(p)|>0`。 -/
theorem positive_neighborhood (hp : p ∈ Y) (hr : 0 < r) :
    0 < area.real (ball p r) := by
  have h : p ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hp
  obtain ⟨z, hz, hzp⟩ := Metric.mem_closure_iff.mp h r hr
  apply ENNReal.toReal_pos _ (measure_ne_top area _)
  rw [area, Measure.restrict_apply measurableSet_ball]
  exact ((isOpen_ball.inter isOpen_ball).measure_pos volume
    ⟨z, mem_ball.mpr (by rwa [dist_comm]), hz⟩).ne'

/-- **外部质量差**　任意圆盘弱解与 $`p\in\mathbb C,r\in\mathbb R` 满足
$`B(E)-A(E)=2\pi-B(U)+A(U)`。 -/
theorem Solution.exterior_balance (s : Solution) (p : ℂ) (r : ℝ) :
    s.B (E p r) - s.A (E p r) = 2 * π - s.B (U p r) + s.A (U p r) := by
  have hb := s.balance
  unfold B A at *
  rw [E, setIntegral_sdiff (measU p r) (int_ds s.contB).integrableOn inter_subset_left,
    setIntegral_sdiff (measU p r) (int_area s.contA).integrableOn inter_subset_left]
  linarith

/-- **内部源项的截断余量**　设 $`s` 为圆盘弱解，$`|K|\le M` 于 $`X`，$`M\ge0`，
$`p\in\mathbb C,r,k\in\mathbb R`。若测试函数 $`f\ge0` 于 $`X` 且
$`f=1` 于 $`E\cap\{u\ge k+1\}`，则
$`A(E)\le\int_D |K|e^u f+Me F_k`。 -/
theorem Solution.remainder (s : Solution) {k M : ℝ} {f : Scalar}
    (hM : 0 ≤ M) (hK : ∀ x ∈ X, |s.K x| ≤ M) (hf : Test f)
    (h0 : ∀ x ∈ X, 0 ≤ f x)
    (h1 : ∀ x ∈ E p r, k + 1 ≤ s.u x → f x = 1) :
    s.A (E p r) ≤ (∫ x, density s.K s.u x * f x ∂area) +
      M * exp 1 * levelArea s.u (E p r) k := by
  have hi := int_area (s.contA.mul hf.cont)
  have hj := (integrable_level s.reg.cont k).const_mul (M * exp 1)
  have hpos (x : ℂ) : 0 ≤ density s.K s.u x := mul_nonneg (abs_nonneg _) (exp_pos _).le
  have hp := setIntegral_le_integral (s := E p r) hi
    (area_mem.mono fun x hx ↦ mul_nonneg (hpos x) (h0 x hx))
  unfold A levelArea
  refine le_trans ?_ (add_le_add hp le_rfl)
  rw [← integral_const_mul, ← integral_add hi.restrict hj.restrict]
  refine setIntegral_mono_on (int_area s.contA).integrableOn
    (hi.add hj).integrableOn (measE p r) ?_
  intro x hx
  rw [Pi.mul_apply]
  by_cases hk : k + 1 ≤ s.u x
  · rw [h1 x hx hk, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  apply le_add_of_nonneg_of_le (mul_nonneg (hpos x) (h0 x hx.1))
  rw [mul_assoc, ← exp_add]
  exact mul_le_mul (hK x hx.1) (exp_le_exp.mpr (by
    rw [← sub_le_iff_le_add']
    exact le_min (by linarith) (by linarith))) (exp_pos _).le hM

/-- **边界测试项上界**　设 $`s` 为圆盘弱解，$`h\ge0` 于 $`Y`，
$`p\in\mathbb C,r\in\mathbb R`。测试函数 $`0\le f\le1` 于 $`X`，
且 $`f|_U=0` 时有 $`\int_Y(he^{u/2}-1)f\le B(E)`。 -/
theorem Solution.boundary_test (s : Solution) {f : Scalar} (hh : ∀ x ∈ Y, 0 ≤ s.h x)
    (hf : Test f) (h0 : ∀ x ∈ X, 0 ≤ f x) (h1 : ∀ x ∈ X, f x ≤ 1)
    (hz : ∀ x ∈ U p r, f x = 0) :
    (∫ x, (lineDensity s.h s.u x - 1) * f x ∂ds) ≤ s.B (E p r) := by
  rw [B, ← integral_indicator (measE _ _)]
  refine integral_mono_ae (int_ds ((s.contB.sub continuousOn_const).mul hf.trace))
    ((int_ds s.contB).indicator (measE _ _)) ?_
  filter_upwards [ds_mem] with x hx
  have hx' := sphere_subset_closedBall hx
  by_cases h : x ∈ U p r
  · rw [hz x h, mul_zero, indicator_of_notMem (show x ∉ E p r from fun he ↦ he.2 h)]
  rw [indicator_of_mem (show x ∈ E p r from ⟨hx', h⟩), sub_mul, one_mul]
  exact (sub_le_self _ (h0 x hx')).trans (mul_le_of_le_one_right
    (mul_nonneg (hh x hx) (exp_pos _).le) (h1 x hx'))

/-- **由弱式控制外部截断能量**　设 $`s` 为圆盘弱解，$`p\in\mathbb C,r,k\in\mathbb R`，
$`0\le M,\,|K|\le M` 于 $`X`，$`h\ge0` 于 $`Y`。测试函数 $`f` 在 $`X` 上满足
$`0\le f\le1` 和 $`|\nabla f|^2\le2\nabla u\cdot\nabla f`，在 $`U` 上为零，
在 $`E\cap\{u\ge k+1\}` 上为一，则 $`\int_D|\nabla f|^2\le4(\delta+Me F_k)`。 -/
theorem Solution.test_energy (s : Solution) {k M : ℝ} {f : Scalar}
    (hM : 0 ≤ M) (hK : ∀ x ∈ X, |s.K x| ≤ M) (hh : ∀ x ∈ Y, 0 ≤ s.h x)
    (hf : Test f) (h0 : ∀ x ∈ X, 0 ≤ f x) (h1 : ∀ x ∈ X, f x ≤ 1)
    (hz : ∀ x ∈ U p r, f x = 0) (ht : ∀ x ∈ E p r, k + 1 ≤ s.u x → f x = 1)
    (hg : ∀ x ∈ X, ‖∇ f x‖ ^ 2 ≤ 2 * inner ℝ (∇ s.u x) (∇ f x)) :
    (∫ x, ‖∇ f x‖ ^ 2 ∂area) ≤ 4 * (s.deficit p r + M * exp 1 * levelArea s.u (E p r) k) := by
  have hi : Integrable (fun x ↦ inner ℝ (∇ s.u x) (∇ f x)) area :=
    int_area (s.reg.grad.inner hf.grad)
  have h := integral_mono_ae (int_area (hf.grad.norm.pow 2)) (hi.const_mul 2)
    (area_mem.mono hg)
  rw [integral_const_mul, s.weak f hf] at h
  have he : s.B (E p r) - s.A (E p r) ≤ s.deficit p r := by
    rw [s.exterior_balance]; exact le_max_left _ _
  exact h.trans (by linarith only [he, s.remainder hM hK hf h0 ht, s.boundary_test hh hf h0 h1 hz])

end GeometricAnalysis.NegativeLiouville
end
