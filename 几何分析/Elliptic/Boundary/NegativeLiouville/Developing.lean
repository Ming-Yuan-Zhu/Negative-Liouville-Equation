module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevelopingBound
public import «几何分析».Elliptic.Boundary.NegativeLiouville.JacobiWeak
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakFatou
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevelopingJacobi
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 超临界展开映射与有界指数
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


/-- **超临界度量的圆盘展开**　设 $`q\in Y`，$`\kappa>0,0<c<1` 且
$`H=\sqrt\kappa(1+c^2)/(2c)`。映射 $`F` 在 $`X\setminus\{q\}` 各点附近复解析，
取值于开单位圆盘，满足 $`\kappa e^v=4|F'|^2/(1-|F|^2)^2`。
在 $`Y\setminus\{q\}` 上 $`|F|=c`。 -/
structure Developing (q : ℂ) (κ H c : ℝ) (v : Scalar) (F : ℂ → ℂ) : Prop where
  boundary : q ∈ Y
  pos : 0 < κ
  radius : 0 < c
  small : c < 1
  curvature : H = √κ * (1+c^2) / (2*c)
  analytic : ∀ z ∈ X, z ≠ q → AnalyticAt ℂ F z
  disk : ∀ z ∈ X, z ≠ q → ‖F z‖ < 1
  metric : ∀ z ∈ X, z ≠ q → κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2
  circle : ∀ z ∈ Y, z ≠ q → ‖F z‖ = c

variable {q : ℂ} {κ H c : ℝ} {v : Scalar} {F : ℂ → ℂ}

/-- **展开映射无分支点**　对上述展开映射，$`F'(z)\ne 0` 于 $`X\setminus\{q\}`。 -/
theorem Developing.immersion (d : Developing q κ H c v F) (z : ℂ) (hz : z ∈ X)
    (hne : z ≠ q) : deriv F z ≠ 0 := by
  have h := d.metric z hz hne
  intro h0
  simp [h0] at h
  exact d.pos.ne h.symm

/-- **边长有限时展开映射的边界导数可积**　若上述展开满足
$`\int_Y e^{v/2}\,ds<\infty`，则 $`|F'|/c\in L^1(Y)`。 -/
theorem Developing.variation (d : Developing q κ H c v F)
    (hl : Integrable (fun x ↦ exp (v x / 2)) ds) :
    Integrable (fun x ↦ ‖deriv F x‖ / c) ds := by
  refine (hl.const_mul (√κ * (1-c^2) / (2*c))).congr ?_
  filter_upwards [ds_mem,ds_ae_ne q] with x hx he
  have h := d.metric x (sphere_subset_closedBall hx) he
  rw [d.circle x hx he] at h
  have hc := d.radius
  have hd : 0 < 1-c^2 := by nlinarith [d.small]
  have hk := d.pos
  have hsq : exp (v x / 2) ^ 2 = exp (v x) := by
    rw [sq,← exp_add,add_halves]
  have heq : √κ * exp (v x / 2) * (1-c^2) = 2*‖deriv F x‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt hk.le,hsq,mul_pow]
    linarith [(eq_div_iff (by positivity : (1-c^2)^2 ≠ 0)).mp h]
  change √κ * (1-c^2) / (2*c) * exp (v x / 2) = ‖deriv F x‖ / c
  field_simp
  linarith

/-- **超临界展开映射给出正 Jacobi 函数**　对任一上述展开，
$`g=(1+|F|^2)/(1-|F|^2)` 满足系数 $`\kappa,\kappa/H` 的 Jacobi 弱式，
且 $`1\le g\le (1+c^2)/(1-c^2)` 于 $`X\setminus\{q\}`。 -/
theorem Developing.jacobi (d : Developing q κ H c v F) :
    Jacobi q κ (κ / H) ((1+c^2)/(1-c^2)) v (devG F) := by
  have hb := developing_bound d.boundary d.radius d.small d.analytic d.disk d.circle
  have hn := developing_normal d.boundary d.radius d.small d.analytic d.disk d.circle
  obtain ⟨hG,hb',ha,hν⟩ := devG_spec d.pos d.radius d.small d.curvature d.analytic hb
    d.metric (fun x hx h ↦ ⟨d.circle x hx h,hn x hx h⟩)
  exact Jacobi.of_classical hG hb' ha hν

/-- **展开映射在圆心严格落在半径内**　上述展开满足 $`|F(0)|<c`。 -/
theorem Developing.center (d : Developing q κ H c v F) : ‖F 0‖ < c := by
  have h0 : (0 : ℂ) ≠ q := by
    have h := mem_sphere_zero_iff_norm.mp d.boundary
    intro he
    simp [← he] at h
  have hX : (0 : ℂ) ∈ X := mem_closedBall_self zero_le_one
  have hb := developing_bound d.boundary d.radius d.small d.analytic d.disk d.circle
  by_contra! hc
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ X ∧ z ≠ q :=
    Filter.Eventually.and (mem_of_superset (ball_mem_nhds _ zero_lt_one) ball_subset_closedBall :
      ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ X) (isOpen_ne.mem_nhds h0)
  have he : F =ᶠ[𝓝 (0 : ℂ)] Function.const ℂ (F 0) :=
    Complex.eventually_eq_of_isLocalMax_norm
      (h.mono fun _ hz ↦ (d.analytic _ hz.1 hz.2).differentiableAt)
      (h.mono fun _ hz ↦ (hb _ hz.1 hz.2).trans hc)
  exact d.immersion _ hX h0 (he.deriv_eq.trans (deriv_const _ _))

/-- **边界模在可去点保持**　设 $`q\in Y`，$`G:\mathbb C\to\mathbb C`
在 $`q` 连续且 $`|G|=c` 于 $`Y\setminus\{q\}`，则 $`|G(q)|=c`。 -/
theorem circle_continue {G : ℂ → ℂ} (hq : q ∈ Y) (hG : ContinuousAt G q)
    (hy : ∀ z ∈ Y, z ≠ q → ‖G z‖ = c) : ‖G q‖ = c := by
  have he : circleMap 0 1 q.arg = q := by
    simpa only [mem_sphere_zero_iff_norm.mp hq] using circleMap_zero_norm_arg q
  have ht : Tendsto (circleMap 0 1) (𝓝[>] q.arg) (𝓝 q) :=
    by simpa only [he] using
      ((continuous_circleMap 0 1).continuousAt (x := q.arg)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi q.arg))
  apply tendsto_nhds_unique (hG.norm.tendsto.comp ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (show q.arg < q.arg + 2 * π by linarith [pi_pos]))] with t hl hu
  change q.arg < t at hl
  change t < q.arg + 2 * π at hu
  apply Eq.symm
  refine hy _ (circleMap_mem_sphere 0 zero_le_one t) fun h ↦ hl.ne' ?_
  exact eq_of_circleMap_eq one_ne_zero (abs_lt.mpr (by constructor <;> linarith [pi_pos]))
    (h.trans he.symm)

end GeometricAnalysis.NegativeLiouville
end
