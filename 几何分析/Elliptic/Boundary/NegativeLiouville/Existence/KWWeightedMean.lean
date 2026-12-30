module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWWeighted
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWKernel
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option doc.verso true

/-!
# 法向共形场与合并调和权的平均恒等式
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {H : Scalar} {a y : ℂ} {ρ : ℝ}

/-- **调和函数沿自同构拉回共形场的平均**　设 $`H` 在闭盘各点附近为
$`C^1` 且在开盘调和，$`y\in Y,\frac12\le\rho<1`。
记 $`a=\rho y`，则 $`\int_Y DH_{m_{-a}(z)}[V_y(m_{-a}(z))]\,ds_z
=2\pi(\rho^2-1)DH_a[y]`。 -/
theorem kw_harmonic_mean (hH : Test H) (hh : HarmonicContOnCl H (ball (0:ℂ) 1))
    (hy : y ∈ Y) (hr : 1/2 ≤ ρ ∧ ρ < 1) :
    (∫ z, fderiv ℝ H (mob (-(ρ • y)) z) (kwField y (mob (-(ρ • y)) z)) ∂ds) =
      2*π*(ρ^2-1)*fderiv ℝ H (ρ • y) y := by
  let a := ρ • y
  have ha : ‖a‖ < 1 := kw_radius hy hr
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hc : ContinuousOn (kwDir H y ∘ mob (-a)) Y :=
    (kw_deriv_cont hH y).comp
      (fun z hz ↦ (mob_reg ha' _ (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ mob_X ha' (sphere_subset_closedBall hz))
  have he : (∫ z, kwDir H y (mob (-a) z) ∂ds) = ∫ z, kwDir H y z * jac a z ∂ds := by
    refine (mob_arc_continuous ha hc).symm.trans ?_
    refine integral_congr_ae ?_
    filter_upwards [ds_mem] with z hz
    rw [Function.comp_apply,mob_inv ha (sphere_subset_closedBall hz),mul_comm]
  rw [kw_harmonic_weight hH hh y ha,kwDir_radial H hy,← mul_assoc] at he
  exact he

/-- **合并调和权的法向平均公式**　设 $`H` 在闭盘各点附近为 $`C^1`
且在开盘调和，$`y\in Y,\frac12\le\rho<1`。给定实连续线性泛函
$`L:\mathbb C\to\mathbb R` 和 $`t\in\mathbb R`，记 $`D_z=DH_z+tL`，
$`a=\rho y`。则 $`\int_Y D_{m_{-a}(z)}[V_y(m_{-a}(z))]\,ds_z
=2\pi(\rho^2-1)D_a[y]`。 -/
theorem kw_normal_mean (hH : Test H) (hh : HarmonicContOnCl H (ball (0:ℂ) 1))
    (hy : y ∈ Y) (hr : 1/2 ≤ ρ ∧ ρ < 1) (L : ℂ →L[ℝ] ℝ) (t : ℝ) :
    (∫ z, (fderiv ℝ H (mob (-(ρ • y)) z) + t • L)
      (kwField y (mob (-(ρ • y)) z)) ∂ds) =
      2*π*(ρ^2-1)*(fderiv ℝ H (ρ • y)+t • L) y := by
  let U := fun x ↦ H x + t * L x
  have hU : Test U :=
    fun z hz ↦ (hH z hz).add (contDiffAt_const.mul L.contDiff.contDiffAt)
  have hl : HarmonicOnNhd (fun z ↦ t * L z) (ball (0:ℂ) 1) :=
    fun z _ ↦ ((analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt.comp_CLM L).const_smul (c := t)
  have hc : HarmonicContOnCl U (ball (0:ℂ) 1) := by
    refine ⟨hh.harmonicOnNhd.add hl,?_⟩
    rw [closure_ball _ one_ne_zero]
    exact hU.cont
  have hd (z : ℂ) (hz : z ∈ X) : fderiv ℝ U z = fderiv ℝ H z + t • L :=
    (((hH z hz).differentiableAt one_ne_zero).hasFDerivAt.add
      (L.hasFDerivAt.const_mul t)).fderiv
  have ha := kw_radius hy hr
  have ha' : ‖-(ρ • y)‖ < 1 := by rwa [norm_neg]
  rw [← hd _ (mem_closedBall_zero_iff.mpr ha.le),← kw_harmonic_mean hU hc hy hr]
  refine integral_congr_ae ?_
  filter_upwards [ds_mem] with z hz
  rw [hd _ (mob_X ha' (sphere_subset_closedBall hz))]

end GeometricAnalysis.NegativeLiouville
end
