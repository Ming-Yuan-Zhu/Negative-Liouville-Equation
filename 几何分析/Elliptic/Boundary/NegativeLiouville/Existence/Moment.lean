module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Base
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathPhi
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.WindingDegree
public import Mathlib.Analysis.Complex.Harmonic.Poisson
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp

set_option doc.verso true

/-!
# 常曲率基准解族的边界扰动积分
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {H h : Scalar} {a : ℂ} {t c : ℝ}

/-- **圆周平均与弧长积分**　若 $`f` 在 $`Y` 上连续，
则 $`\int_Y f\,ds=2\pi\fint_Y f\,ds`，右侧的平均采用标准圆周参数。 -/
theorem integral_ds_average {f : Scalar} (hf : ContinuousOn f Y) :
    (∫ z, f z ∂ds) = 2 * π * circleAverage f 0 1 := by
  have hp : Function.Periodic (fun θ ↦ f (circleMap 0 1 θ)) (2 * π) :=
    fun θ ↦ by simp [periodic_circleMap 0 1 θ]
  have he := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add,show -π + 2 * π = π by ring] at he
  rw [ds,integral_map (continuous_circleMap 0 1).aemeasurable (int_ds hf).aestronglyMeasurable,
    circleAverage_def,he,smul_eq_mul,mul_inv_cancel_left₀ (by positivity),
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  rfl

/-- **自同构伸缩因子的再生公式**　若 $`H` 在开盘调和、连续到闭盘且 $`H|_Y=h`，
则每个 $`|a|<1` 均满足 $`\int_Y h(z)J_a(z)\,ds=2\pi H(a)`。 -/
theorem harmonic_weight (hH : HarmonicContOnCl H (ball (0 : ℂ) 1))
    (hh : EqOn h H Y) (ha : ‖a‖ < 1) :
    (∫ z, h z * jac a z ∂ds) = 2 * π * H a := by
  have hc : ContinuousOn H X := by
    simpa [X,closure_ball (0 : ℂ) one_ne_zero] using hH.continuousOn
  have hh' : ContinuousOn h Y := (hc.mono sphere_subset_closedBall).congr hh
  rw [integral_ds_average (f := fun z ↦ h z * jac a z) (hh'.mul (jac_reg ha).trace)]
  congr 1
  refine Eq.trans ?_ (hH.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr ha))
  apply Real.circleAverage_congr_sphere
  intro z hz
  rw [abs_one] at hz
  have hn : ‖1 - star a * z‖ = ‖z - a‖ := by
    have h0 : ‖1-star a*z‖^2 - ‖z-a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
      simp [Complex.sq_norm,Complex.normSq_apply]
      ring
    rw [mem_sphere_zero_iff_norm.mp hz] at h0
    nlinarith [norm_nonneg (1 - star a * z),norm_nonneg (z-a)]
  change h z * jac a z = poissonKernel 0 a z * H z
  rw [hh hz,jac,hn,poissonKernel_def,sub_zero,sub_zero,mem_sphere_zero_iff_norm.mp hz,one_pow,
    mul_comm]

/-- **参数盘上的边界扰动积分**　取基准数据 $`(-t,c)`，$`h` 为边界扰动。 -/
@[expose] def orbitMoment (t c : ℝ) (h : Scalar) (a : ℂ) :=
  ∫ z, h z * (jac a z / √(c^2-t)) ∂ds

/-- **基准解族上的边界作用量**　若 $`0\le t<c^2,c>0, |a|<1`，则存在系数
$`K=-t,h_0=c` 的原弱解 $`u_a`，使任一开盘调和且连续到闭盘的 $`H`
及其边界值 $`h` 满足
$`\int_Y h e^{u_a/2}\,ds=\int_Y hJ_a/\sqrt{c^2-t}\,ds=2\pi H(a)/\sqrt{c^2-t}`。 -/
theorem orbit_moment_solution (ht : 0 ≤ t) (hc : 0 < c) (hd : t < c^2) (ha : ‖a‖ < 1) :
    ∃ s : Solution, s.K = (fun _ ↦ -t) ∧ s.h = (fun _ ↦ c) ∧
      ∀ H h : Scalar, HarmonicContOnCl H (ball (0 : ℂ) 1) → EqOn h H Y →
      (∫ z, h z * exp (s.u z / 2) ∂ds) = orbitMoment t c h a ∧
        orbitMoment t c h a = (2 * π / √(c^2-t)) * H a := by
  obtain ⟨s,hk,hh,he⟩ := constant_orbit ht hc hd ha
  refine ⟨s,hk,hh,fun H h hH hval ↦ ⟨?_,?_⟩⟩
  · exact integral_congr_ae (ds_mem.mono fun z hz ↦ congrArg (h z * ·) (he z hz))
  simp only [orbitMoment,← mul_div_assoc,integral_div,harmonic_weight hH hval ha]
  ring

/-- **边界扰动积分在参数盘的梯度**　设 $`H` 是 $`h` 的连续调和延拓，
$`t,c\in\mathbb R`。则对于每个 $`|a|<1`，
$`\nabla_a\int_Y hJ_a/\sqrt{c^2-t}\,ds=(2\pi/\sqrt{c^2-t})\nabla H(a)`。 -/
theorem gradient_orbitMoment (hH : HarmonicContOnCl H (ball (0 : ℂ) 1))
    (hh : EqOn h H Y) (ha : ‖a‖ < 1) (t c : ℝ) :
    ∇ (orbitMoment t c h) a = (2 * π / √(c^2-t)) • ∇ H a := by
  have he : orbitMoment t c h =ᶠ[𝓝 a] (2 * π / √(c^2-t)) • H := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ha)] with b hb
    simp only [orbitMoment,← mul_div_assoc,integral_div,
      harmonic_weight hH hh (mem_ball_zero_iff.mp hb),Pi.smul_apply,smul_eq_mul]
    ring
  rw [he.gradient_eq,TauCeti.gradient_const_smul]
  rfl

/-- **负常曲率下的边界梯度绕数**　设 $`H` 在闭盘各点附近为 $`C^1`，
且 $`H>0,H^2>t` 于圆周。若 $`\nabla\Phi_{-t}` 在圆周上无零点，
则 $`\nabla H` 在圆周上也无零点，且二者绕数相等。 -/
theorem winding_constant_curvature (hH : Test H) (hp : ∀ z ∈ Y, 0 < H z)
    (ht : ∀ z ∈ Y, t < H z ^ 2)
    (hn : ∀ z ∈ Y, ∇ (Phi (fun _ ↦ -t) H) z ≠ 0) :
    (∀ z ∈ Y, ∇ H z ≠ 0) ∧
    boundaryWinding (∇ (Phi (fun _ ↦ -t) H)) = boundaryWinding (∇ H) := by
  let b : Scalar := fun z ↦ 1 + H z / √((H z)^2 - t)
  have he : EqOn (∇ (Phi (fun _ ↦ -t) H)) (fun z ↦ b z • ∇ H z) Y :=
    fun z hz ↦ gradient_Phi_of_const ((hH z
      (sphere_subset_closedBall hz)).differentiableAt one_ne_zero) (sub_pos.mpr (ht z hz))
  have hv (z : ℂ) (hz : z ∈ Y) : ∇ H z ≠ 0 := by
    intro heq
    exact hn z hz ((he hz).trans (by simp only [heq,smul_zero]))
  have hc : ContinuousOn b Y :=
    continuousOn_const.add (hH.trace.div ((hH.trace.pow 2).sub continuousOn_const).sqrt
      fun z hz ↦ (sqrt_pos.mpr (sub_pos.mpr (ht z hz))).ne')
  exact ⟨hv,(boundaryWinding_congr he).trans (boundaryWinding_smul
    (hH.grad.mono sphere_subset_closedBall) hv hc fun z hz ↦
      add_pos zero_lt_one (div_pos (hp z hz) (sqrt_pos.mpr (sub_pos.mpr (ht z hz)))))⟩

/-- **常曲率基准族上的非零绕数与驻点**　设 $`H` 是 $`h` 的调和延拓且在闭盘
各点附近为 $`C^1`，$`h>1` 于圆周，$`\nabla\Phi_{-1}` 在圆周无零点且绕数非零。
则 $`\nabla H` 的绕数非零，且对每个 $`0\le t\le1,c>1` 存在 $`|a|<1` 及
系数 $`(-t,c)` 的弱解 $`u_a`，满足
$`\nabla_a\int_Y hJ_a/\sqrt{c^2-t}\,ds=0` 及
$`\int_Y he^{u_a/2}\,ds=2\pi H(a)/\sqrt{c^2-t}`。 -/
theorem orbit_stationary (hH : HarmonicContOnCl H (ball (0 : ℂ) 1)) (hreg : Test H)
    (hh : EqOn h H Y) (hp : ∀ z ∈ Y, 1 < h z)
    (hn : ∀ z ∈ Y, ∇ (Phi (fun _ ↦ -1) H) z ≠ 0)
    (hw : boundaryWinding (∇ (Phi (fun _ ↦ -1) H)) ≠ 0) :
    boundaryWinding (∇ H) ≠ 0 ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ c > 1, ∃ a ∈ ball (0 : ℂ) 1, ∃ s : Solution,
        s.K = (fun _ ↦ -t) ∧ s.h = (fun _ ↦ c) ∧ ∇ (orbitMoment t c h) a = 0 ∧
        (∫ z, h z * exp (s.u z / 2) ∂ds) = (2 * π / √(c^2-t)) * H a := by
  have hh' (z : ℂ) (hz : z ∈ Y) : 1 < H z := hh hz ▸ hp z hz
  rw [(winding_constant_curvature (t := 1) hreg (fun z hz ↦ zero_lt_one.trans (hh' z hz))
    (fun z hz ↦ by nlinarith [hh' z hz]) hn).2] at hw
  obtain ⟨a,ha,hz⟩ := exists_zero_of_winding hreg.grad hw
  refine ⟨hw,?_⟩
  intro t ht c hc
  have ha' := mem_ball_zero_iff.mp ha
  obtain ⟨s,hk,hc',hu⟩ := orbit_moment_solution ht.1 (zero_lt_one.trans hc)
    (by nlinarith [ht.2]) ha'
  exact ⟨a,ha,s,hk,hc',by rw [gradient_orbitMoment hH hh ha',hz,smul_zero],
    (hu H h hH hh).1.trans (hu H h hH hh).2⟩

end GeometricAnalysis.NegativeLiouville
end

