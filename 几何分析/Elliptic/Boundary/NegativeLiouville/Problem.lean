module

public import «几何分析».DiskAnalysis.Neumann
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option doc.verso true

/-!
# 平圆盘的负曲率 Liouville 方程

以 $`\mathbb C` 表示实欧氏平面，$`D=B_1(0),\,X=\overline D,\,Y=\partial D`。
$`dA` 为限制在开盘上的面积测度，$`ds` 为 $`(-\pi,\pi]` 上长度测度经
$`\theta\mapsto e^{i\theta}` 的推前。解与测试函数均取在 $`X` 每点附近为
$`C^1` 的实函数，迹就是在 $`Y` 上的逐点限制。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

abbrev X := closedBall (0 : ℂ) 1
abbrev Y := sphere (0 : ℂ) 1
abbrev Scalar := ℂ → ℝ

@[expose] def ds : Measure ℂ := arc.map (circleMap 0 1)
instance : IsFiniteMeasure ds := by unfold ds; infer_instance

/-- **面积测度的支集**　对 $`dA` 几乎处处的 $`x`，有 $`x\in X`。 -/
theorem area_mem : ∀ᵐ x ∂area, x ∈ X :=
  area_source.support.mono fun _ h ↦ mem_closedBall_zero_iff.mpr h

/-- **弧长测度的支集**　对 $`ds` 几乎处处的 $`x`，有 $`x\in Y`。 -/
theorem ds_mem : ∀ᵐ x ∂ds, x ∈ Y := by
  rw [ds, ae_map_iff (continuous_circleMap 0 1).aemeasurable
    (show MeasurableSet {x | x ∈ Y} from isClosed_sphere.measurableSet)]
  exact Eventually.of_forall (circleMap_mem_sphere 0 zero_le_one)

/-- **单位圆周的长度**　$`\int_Y ds=2\pi`。 -/
theorem ds_length : ds.real univ = 2 * π := by
  rw [ds, Measure.real, Measure.map_apply (continuous_circleMap 0 1).measurable
    MeasurableSet.univ, preimage_univ, arc, Measure.restrict_apply_univ]
  change volume.real (Ioc (-π) π) = _
  rw [Real.volume_real_Ioc, max_eq_left (by linarith [pi_pos])]
  ring

/-- **闭盘连续函数的面积可积性**　若 $`f:X\to\mathbb R` 连续，则 $`f\in L^1(dA)`。 -/
theorem int_area {f : Scalar} (hf : ContinuousOn f X) : Integrable f area := by
  have h : IntegrableOn f X area := hf.integrableOn_compact (isCompact_closedBall _ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem area_mem] at h

/-- **连续迹的弧长可积性**　若 $`f:Y\to\mathbb R` 连续，则 $`f\in L^1(ds)`。 -/
theorem int_ds {f : Scalar} (hf : ContinuousOn f Y) : Integrable f ds := by
  have h : IntegrableOn f Y ds := hf.integrableOn_compact (isCompact_sphere _ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ds_mem] at h

@[expose] def Test (f : Scalar) : Prop := ∀ x ∈ X, ContDiffAt ℝ 1 f x

/-- **测试函数连续性**　若 $`f` 在 $`X` 每点附近为 $`C^1`，则 $`f|_X` 连续。 -/
theorem Test.cont {f : Scalar} (hf : Test f) : ContinuousOn f X :=
  fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt

/-- **测试函数梯度连续性**　若 $`f` 在 $`X` 每点附近为 $`C^1`，则 $`\nabla f|_X` 连续。 -/
theorem Test.grad {f : Scalar} (hf : Test f) : ContinuousOn (∇ f) X :=
  fun x hx ↦ ((toDual ℝ ℂ).symm.continuous.continuousAt.comp
    ((hf x hx).continuousAt_fderiv (by decide))).continuousWithinAt

/-- **测试函数的连续迹**　若 $`f` 在 $`X` 每点附近为 $`C^1`，则 $`f|_Y` 连续。 -/
theorem Test.trace {f : Scalar} (hf : Test f) : ContinuousOn f Y :=
  hf.cont.mono sphere_subset_closedBall

@[expose] def density (K u : Scalar) (x : ℂ) := |K x| * exp (u x)
@[expose] def lineDensity (h u : Scalar) (x : ℂ) := h x * exp (u x / 2)

/-- 由圆周的角度参数化是商映射，角度变量的连续性给出圆周上的连续性。 -/
theorem continuousOn_circle_of_angle {h : Scalar} (hh : Continuous (h ∘ circleMap 0 1)) :
    ContinuousOn h Y := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun z : Circle ↦ h z)
  have hq := Circle.isCoveringMap_exp.isOpenMap.isQuotientMap
    Circle.exp.continuous Circle.exp_surjective
  apply hq.continuous_iff.mpr
  simpa only [Function.comp_def, Circle.coe_exp, circleMap_zero,
    Complex.ofReal_one, one_mul] using hh

/-- **圆盘弱解**　$`K\in C^1(X),\,h\in C^1(Y)`，$`u` 属于上述测试空间。
对每个测试函数 $`\varphi`，
$`\int_D\nabla u\cdot\nabla\varphi=-2\int_D |K|e^u\varphi+
2\int_Y(he^{u/2}-1)\varphi`，对应 $`-\Delta u=-2|K|e^u` 和外法向条件
$`\partial_\nu u+2=2he^{u/2}`。 -/
structure Solution where
  K : Scalar
  h : Scalar
  u : Scalar
  regK : ContDiffOn ℝ 1 K X
  regh : ContDiff ℝ 1 (h ∘ circleMap 0 1)
  reg : Test u
  weak : ∀ φ : Scalar, Test φ →
    (∫ x, inner ℝ (∇ u x) (∇ φ x) ∂area) =
      -2 * (∫ x, density K u x * φ x ∂area) +
       2 * (∫ x, (lineDensity h u x - 1) * φ x ∂ds)

namespace Solution
variable (s : Solution)

/-- 圆周上给定的测地曲率连续。 -/
theorem conth : ContinuousOn s.h Y :=
  continuousOn_circle_of_angle s.regh.continuous

@[expose] def A (W : Set ℂ) := ∫ x in W, density s.K s.u x ∂area
@[expose] def B (W : Set ℂ) := ∫ x in W, lineDensity s.h s.u x ∂ds
@[expose] def volumeOn (W : Set ℂ) := ∫ x in W, exp (s.u x) ∂area
@[expose] def Q (ψ : Scalar) :=
  (∫ x, ‖∇ ψ x‖ ^ 2 + 2 * density s.K s.u x * ψ x ^ 2 ∂area) -
    ∫ x, lineDensity s.h s.u x * ψ x ^ 2 ∂ds

/-- **Morse 指数上界**　对任意 $`d` 及从 $`\mathbb R^d` 到测试空间的单射线性映射
$`L`，若 $`Q(Lv)<0` 对所有 $`v\ne0` 成立，则 $`d\le m`。 -/
@[expose] def IndexLE (m : ℕ) : Prop :=
  ∀ (d : ℕ) (L : (Fin d → ℝ) →ₗ[ℝ] Scalar), Function.Injective L →
    (∀ v, Test (L v)) → (∀ v, v ≠ 0 → s.Q (L v) < 0) → d ≤ m

/-- **内质量密度连续性**　每个圆盘弱解均有 $`|K|e^u\in C(X)`。 -/
theorem contA : ContinuousOn (density s.K s.u) X :=
  s.regK.continuousOn.abs.mul s.reg.cont.rexp

/-- **边界质量密度连续性**　每个圆盘弱解均有 $`he^{u/2}\in C(Y)`。 -/
theorem contB : ContinuousOn (lineDensity s.h s.u) Y :=
  s.conth.mul (s.reg.trace.div_const 2).rexp

/-- **总质量平衡**　每个圆盘弱解满足 $`B(X)-A(X)=2\pi`。 -/
theorem balance : s.B X - s.A X = 2 * π := by
  have h := s.weak (Function.const ℂ 1) (fun _ _ ↦ contDiffAt_const)
  simp only [gradient_const, inner_zero_right, integral_zero, Function.const_apply, mul_one] at h
  rw [integral_sub (int_ds s.contB) (integrable_const _), integral_const,
    smul_eq_mul, mul_one, ds_length] at h
  have hX : ∀ᵐ x ∂ds, x ∈ X := ds_mem.mono fun _ hx ↦ sphere_subset_closedBall hx
  rw [B, A, Measure.restrict_eq_self_of_ae_mem hX, Measure.restrict_eq_self_of_ae_mem area_mem]
  linarith

end Solution

/-- **原方程的系数收敛**　$`K_n\to K<0` 在 $`X` 上、$`h_n\to h>0` 在 $`Y` 上
均为 $`C^1` 收敛，边界导数用角度参数，盘上导数取闭盘内导数。 -/
structure Converges (s : ℕ → Solution) (K h : Scalar) : Prop where
  regK : ContDiffOn ℝ 1 K X
  regh : ContDiff ℝ 1 (h ∘ circleMap 0 1)
  neg : ∀ x ∈ X, K x < 0
  pos : ∀ x ∈ Y, 0 < h x
  K0 : TendstoUniformlyOn (fun n ↦ (s n).K) K atTop X
  K1 : TendstoUniformlyOn (fun n ↦ fderivWithin ℝ (s n).K X) (fderivWithin ℝ K X) atTop X
  h0 : TendstoUniformlyOn (fun n ↦ (s n).h) h atTop Y
  h1 : TendstoUniformly (fun n ↦ deriv ((s n).h ∘ circleMap 0 1)) (deriv (h ∘ circleMap 0 1)) atTop

/-- 极限测地曲率在圆周上连续。 -/
theorem Converges.conth {s : ℕ → Solution} {K h : Scalar} (cv : Converges s K h) :
    ContinuousOn h Y :=
  continuousOn_circle_of_angle cv.regh.continuous

@[expose] def S (s : ℕ → Solution) : Set ℂ :=
  {p | p ∈ X ∧ ∃ x : ℕ → ℂ, (∀ n, x n ∈ X) ∧ Tendsto x atTop (𝓝 p) ∧
    Tendsto (fun n ↦ (s n).u (x n)) atTop atTop}

@[expose] def ratio (K h : Scalar) (p : ℂ) := h p / √|K p|
@[expose] def S₀ (s : ℕ → Solution) (K h : Scalar) := S s ∩ {p | p ∈ Y ∧ ratio K h p = 1}
@[expose] def S₁ (s : ℕ → Solution) (K h : Scalar) := S s ∩ {p | p ∈ Y ∧ 1 < ratio K h p}

end GeometricAnalysis.NegativeLiouville
end
