module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Operator
public import «几何分析».Elliptic.Boundary.NegativeLiouville.LocalRegularity
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import «几何分析».DiskAnalysis.DiskGeometry
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FieldSimp

set_option doc.verso true

/-!
# 转置方程与圆盘梯度弱式
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskGeometry.PID


/-- **圆盘上完整的第一格林公式**　若 $`u` 在闭盘每点附近为 $`C^1`，
$`\varphi\in C^2(\mathbb C,\mathbb R)`，则
$`\int_D u\Delta\varphi+\int_D\nabla u\cdot\nabla\varphi=\int_Yu\partial_\nu\varphi`。 -/
theorem test_green {u φ : Scalar} (hu : Test u) (hφ : ContDiff ℝ 2 φ) :
    (∫ x, u x * Δ φ x ∂area) + (∫ x, inner ℝ (∇ u x) (∇ φ x) ∂area) =
      ∫ x, u x * fderiv ℝ φ x x ∂ds := by
  have h₁ : Test φ := fun _ _ ↦ hφ.contDiffAt.of_le (by decide)
  have hc (x : ℂ) : ContDiffAt ℝ 1 (∇ φ) x :=
    hφ.contDiffAt.gradient_right (by decide)
  have hdiv (x : ℂ) : areaDiv (∇ φ) x = Δ φ x := by
    rw [TauCeti.laplacian_eq_trace_fderiv_gradient,
      LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI]
    simp [Fin.sum_univ_two, Complex.inner, areaDiv]
  rw [← integral_add (f := fun x ↦ u x * Δ φ x)
    (int_area (hu.cont.mul hφ.continuous_laplacian.continuousOn))
    (int_area (hu.grad.inner h₁.grad))]
  have hd := flux_general (fun x ↦ u x • ∇ φ x) (fun x hx ↦ (hu x hx).smul (hc x))
  refine Eq.trans ?_ (hd.symm.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [area_mem] with x hx
    change _ = areaDiv (fun x ↦ u x • ∇ φ x) x
    rw [areaDiv_smul ((hu x hx).differentiableAt one_ne_zero)
      ((hc x).differentiableAt one_ne_zero),hdiv,inner_gradient_left]
  · simp only [real_inner_smul_left,inner_gradient_left]

/-- **零总源的积分表示给出梯度弱式**　若 $`w=c+T_Cd` 且 $`d` 的总源为零，
$`f\in C(X),g\in C(Y)` 在盘内及弧长参数下分别几乎处处给出 $`d` 的两项，
$`u` 是 $`w` 在闭盘附近的 $`C^1` 延拓，则对每个
$`\varphi\in C^2(\mathbb C,\mathbb R)`，
$`\int_D\nabla u\cdot\nabla\varphi=\int_Df\varphi+\int_Yg\varphi`。 -/
theorem green_of_representation {u f g φ : Scalar} {w : DiskFunction} {c : ℝ} {d : Data}
    (hw : w = constantDisk c + TC d) (hd : totalSource d = 0)
    (hf : ContinuousOn f X) (hg : ContinuousOn g Y)
    (ha : d.1 =ᵐ[area] f) (hb : d.2 =ᵐ[arc] fun t ↦ g (circleMap 0 1 t))
    (hu : Test u) (he : EqOn u (diskExtension w) X) (hφ : ContDiff ℝ 2 φ) :
    (∫ x, inner ℝ (∇ u x) (∇ φ x) ∂area) =
      (∫ x, f x * φ x ∂area) + ∫ x, g x * φ x ∂ds := by
  have h₁ : Test φ := fun _ _ ↦ hφ.contDiffAt.of_le (by decide)
  have ht := TC_test hw hφ
  rw [(totalSource_zero_iff d).mp hd, mul_zero] at ht
  have hₐ : (∫ x, d.1 x * φ x + diskExtension w x * Δ φ x ∂area) =
      (∫ x, f x * φ x ∂area) + ∫ x, u x * Δ φ x ∂area := by
    rw [← integral_add (f := fun x ↦ f x * φ x) (g := fun x ↦ u x * Δ φ x)
      (int_area (hf.mul h₁.cont)) (int_area (hu.cont.mul hφ.continuous_laplacian.continuousOn))]
    refine integral_congr_ae ?_
    filter_upwards [area_mem,ha] with x hx hx'
    rw [hx',he hx]
  let γ := circleMap 0 1
  have hi : Integrable (fun x ↦ u x * fderiv ℝ φ x x) ds :=
    int_ds (hu.trace.mul ((hφ.continuous_fderiv (by decide)).continuousOn.clm_apply
      continuousOn_id))
  have hj := int_ds (f := fun x ↦ g x * φ x) (hg.mul h₁.trace)
  have hᵦ : (∫ t, d.2 t * φ (γ t) - diskExtension w (γ t) * fderiv ℝ φ (γ t) (γ t) ∂arc) =
      (∫ x, g x * φ x ∂ds) - ∫ x, u x * fderiv ℝ φ x x ∂ds := by
    rw [← integral_sub hj hi,ds,integral_map
      (f := fun x ↦ g x * φ x - u x * fderiv ℝ φ x x)
      (continuous_circleMap 0 1).aemeasurable
      (hj.sub hi).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hb] with t ht'
    have hy : γ t ∈ Y := circleMap_mem_sphere 0 zero_le_one t
    rw [he (sphere_subset_closedBall hy),ht']
  rw [hₐ,hᵦ] at ht
  linarith only [ht,test_green hu hφ]

end GeometricAnalysis.NegativeLiouville
end

