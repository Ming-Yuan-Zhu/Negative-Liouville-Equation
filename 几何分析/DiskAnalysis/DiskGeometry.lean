module

public import «几何分析».DiskAnalysis.Green
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.FieldSimp
public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# 圆盘自同构、Poisson 核与边界迹
-/

set_option doc.verso true
set_option maxHeartbeats 600000

public noncomputable section
open Real Metric Set
open scoped ComplexConjugate
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.DiskGeometry

@[expose] def frame (a z : ℂ) := (a-z)/(1-conj a*z)
@[expose] def frameFactor (a z : ℂ) := (1-‖a‖^2)/‖1-conj a*z‖^2

variable {a z : ℂ} (ha : ‖a‖ < 1)
include ha

/-- **坐标变换的分母非零**

对 $`a\in D,z\in\bar D` 有 $`1-\bar a z\ne0`。 -/
theorem frame_den (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := by
  have h : ‖conj a * z‖ < 1 := by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ha
  exact sub_ne_zero.mpr fun e => h.ne (by rw [← e,norm_one])

/-- **坐标长度因子为正**

对 $`a\in D,z\in\bar D` 有 $`P_a(z)>0`。 -/
theorem frameFactor_pos (hz : ‖z‖ ≤ 1) : 0 < frameFactor a z := by
  exact div_pos (by nlinarith [norm_nonneg a]) (sq_pos_of_pos (norm_pos_iff.mpr (frame_den ha hz)))

/-- **圆盘自同构的模恒等式**

对 $`a\in D,z\in\bar D` 有 $`1-|\phi_a(z)|^2=P_a(z)(1-|z|^2)`。 -/
theorem frame_norm (hz : ‖z‖ ≤ 1) :
    1 - ‖frame a z‖^2 = frameFactor a z * (1 - ‖z‖^2) := by
  have h := norm_ne_zero_iff.mpr (frame_den ha hz)
  rw [frame,norm_div,div_pow,frameFactor]
  rw [one_sub_div (pow_ne_zero 2 h),div_mul_eq_mul_div]
  congr 1
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

/-- **闭盘在自同构下的不变性**

对 $`a\in D,z\in\bar D` 有 $`|\phi_a(z)|\le1`。 -/
theorem frame_closed (hz : ‖z‖ ≤ 1) : ‖frame a z‖ ≤ 1 := by
  have hk : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  nlinarith [frame_norm ha hz,mul_nonneg (frameFactor_pos ha hz).le hk]

/-- **开盘在自同构下的不变性**

对 $`a,z\in D` 有 $`|\phi_a(z)|<1`。 -/
theorem frame_open (hz : ‖z‖ < 1) : ‖frame a z‖ < 1 := by
  have hk : 0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  nlinarith [frame_norm ha hz.le,mul_pos (frameFactor_pos ha hz.le) hk]

/-- **圆周在自同构下的不变性**

对 $`a\in D,z\in\partial D` 有 $`|\phi_a(z)|=1`。 -/
theorem frame_circle (hz : ‖z‖ = 1) : ‖frame a z‖ = 1 := by
  have h := frame_norm ha hz.le
  rw [hz] at h
  nlinarith [norm_nonneg (frame a z)]

/-- **闭盘上的自逆性**

对 $`a\in D,z\in\bar D` 有 $`\phi_a(\phi_a(z))=z`。 -/
theorem frame_inv (hz : ‖z‖ ≤ 1) : frame a (frame a z) = z := by
  have h := frame_den ha hz
  rw [frame,div_eq_iff (frame_den ha (frame_closed ha hz)),frame]
  rw [← mul_div_assoc,one_sub_div h,← mul_div_assoc, sub_div' h]
  congr 1
  ring

/-- **坐标变换的复导数**

对 $`a\in D,z\in\bar D` 有 $`\phi'_a(z)=(a\bar a-1)/(1-\bar a z)^2`。 -/
theorem frame_deriv (hz : ‖z‖ ≤ 1) :
    HasDerivAt (frame a) ((a * conj a - 1)/(1 - conj a * z)^2) z := by
  convert ((hasDerivAt_id' z).const_sub a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) (frame_den ha hz) using 1
  · rfl
  · ring

end GeometricAnalysis.DiskGeometry
end

set_option doc.verso true

public noncomputable section
open Real MeasureTheory Metric InnerProductSpace Filter Set
open scoped Topology
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.DiskGeometry

/-- 连续边值的 Poisson 平均与全纯复合

设 $`\varphi:\mathbb C\to\mathbb C` 在闭盘连续、在开盘全纯，
$`\varphi(D)\subseteq D`、$`\varphi(\partial D)\subseteq\partial D`。
则对任意在圆周上连续的 $`f:\mathbb C\to\mathbb R` 有
$`\Pi(f\circ\varphi)=\Pi(P_{\varphi(0)}f)`。
-/
theorem frame_poisson_average {φ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ φ (ball 0 1)) (hc : ContinuousOn φ (closedBall 0 1))
    (hi : MapsTo φ (ball 0 1) (ball 0 1)) (hs : MapsTo φ (sphere 0 1) (sphere 0 1))
    {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1)) :
    circleAverage (f ∘ φ) 0 1 = circleAverage (poissonKernel 0 (φ 0) • f) 0 1 := by
  classical
  have hf' : ContinuousOn f (sphere 0 |(1 : ℝ)|) := by simpa using hf
  let u := TauCeti.planarPoissonIntegral f 0 1
  let U := (ball (0 : ℂ) |(1 : ℝ)|).piecewise u f
  have hUc : ContinuousOn U (closedBall 0 1) := by
    have hU : ContinuousOn U (closedBall 0 |(1 : ℝ)|) :=
      TauCeti.continuousOn_piecewise_planarPoissonIntegral hf'
    rwa [abs_one] at hU
  have hUi : EqOn U u (ball 0 1) :=
    fun z hz => Set.piecewise_eq_of_mem _ _ _ (by simpa using hz)
  have hUs : EqOn U f (sphere 0 1) :=
    fun z hz => Set.piecewise_eq_of_notMem _ _ _ (by
      rw [abs_one]
      exact Set.disjoint_left.mp sphere_disjoint_ball hz)
  have hU : HarmonicOnNhd u (ball 0 1) := by
    intro z hz
    refine TauCeti.harmonicOnNhd_planarPoissonIntegral hf'.circleIntegrable' z ?_
    rw [abs_one]
    exact Set.disjoint_right.mp sphere_disjoint_ball hz
  obtain ⟨F,hF,hFu⟩ := hU.exists_analyticOnNhd_ball_re_eq
  have hφ : HarmonicContOnCl (U ∘ φ) (ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    refine ⟨?_, (hUc.comp hc (fun z hz => ?_)).mono closure_ball_subset_closedBall⟩
    · intro z hz
      have hA := (hF (φ z) (hi hz)).comp (hd.analyticAt (isOpen_ball.mem_nhds hz))
      have he : U ∘ φ =ᶠ[𝓝 z] (fun y => ((F ∘ φ) y).re) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy
        exact (hUi (hi hy)).trans (hFu (hi hy)).symm
      exact (harmonicAt_congr_nhds he).mpr hA.harmonicAt_re
    · rcases lt_or_eq_of_le (mem_closedBall.mp hz) with h|h
      · exact ball_subset_closedBall (hi (mem_ball.mpr h))
      · exact sphere_subset_closedBall (hs (mem_sphere.mpr h))
  have he : EqOn (f ∘ φ) (U ∘ φ) (sphere 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact fun _ hz => (hUs (hs hz)).symm
  rw [circleAverage_congr_sphere he, hφ.circleAverage_eq, Function.comp_apply,
    hUi (hi (mem_ball_self one_pos))]
  exact TauCeti.planarPoissonIntegral_def f 0 1 (φ 0)

end GeometricAnalysis.DiskGeometry
end

set_option doc.verso true

public noncomputable section
open Real MeasureTheory Metric InnerProductSpace Filter Set
open scoped Topology ComplexConjugate
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.DiskGeometry

/-- 圆周上的长度因子等于 Poisson 核

任意 $`a\in\mathbb C` 和 $`z\in\partial D` 满足 $`P_a(z)=(1-|a|^2)/|z-a|^2`。
-/
theorem frameFactor_circle (a : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    frameFactor a z = poissonKernel 0 a z := by
  have he := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a
  rw [hz,one_pow,sub_self,zero_mul,sub_eq_zero] at he
  rw [frameFactor,he,poissonKernel_def,sub_zero,sub_zero,hz,one_pow]

/-- 自逆变换后的边界均值

任意 $`a\in D` 和圆周上连续的实值函数 $`f:\mathbb C\to\mathbb R` 满足
$`\Pi(f\circ\phi_a)=\Pi(P_a f)`。
-/
theorem frame_arc_poisson {a : ℂ} (ha : ‖a‖ < 1) {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere 0 1)) :
    (∫ θ, f (frame a (circleMap 0 1 θ)) ∂arc) =
      ∫ θ, poissonKernel 0 a (circleMap 0 1 θ) * f (circleMap 0 1 θ) ∂arc := by
  have hd : DifferentiableOn ℂ (frame a) (ball 0 1) := fun _ hz =>
    (frame_deriv ha (mem_ball_zero_iff.mp hz).le).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (frame a) (closedBall 0 1) := fun _ hz =>
    (frame_deriv ha (mem_closedBall_zero_iff.mp hz)).continuousAt.continuousWithinAt
  have hi : MapsTo (frame a) (ball 0 1) (ball 0 1) := fun _ hz =>
    mem_ball_zero_iff.mpr (frame_open ha (mem_ball_zero_iff.mp hz))
  have hs : MapsTo (frame a) (sphere 0 1) (sphere 0 1) := fun _ hz =>
    mem_sphere_zero_iff_norm.mpr (frame_circle ha (mem_sphere_zero_iff_norm.mp hz))
  have h := frame_poisson_average hd hc hi hs hf
  rw [show frame a 0 = a by simp [frame], mean_arc,mean_arc] at h
  exact mul_left_cancel₀ (by positivity : (2 * π)⁻¹ ≠ 0) h

/-- 自逆变换下的弧长换元

任意 $`a\in D` 和圆周上连续的实值函数 $`f:\mathbb C\to\mathbb R` 满足
$`\int_{\partial D}(f\circ\phi_a) P_a\,ds=\int_{\partial D}f\,ds`。
-/
theorem frame_arc_change {a : ℂ} (ha : ‖a‖ < 1) {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere 0 1)) :
    (∫ θ, f (frame a (circleMap 0 1 θ)) * frameFactor a (circleMap 0 1 θ) ∂arc) =
      ∫ θ, f (circleMap 0 1 θ) ∂arc := by
  have hs : MapsTo (frame a) (sphere 0 1) (sphere 0 1) := fun _ hz =>
    mem_sphere_zero_iff_norm.mpr (frame_circle ha (mem_sphere_zero_iff_norm.mp hz))
  have hc : ContinuousOn (frame a) (sphere 0 1) := fun _ hz =>
    (frame_deriv ha (mem_sphere_zero_iff_norm.mp hz).le).continuousAt.continuousWithinAt
  refine Eq.trans ?_ ((frame_arc_poisson ha (hf.comp hc hs)).symm.trans ?_)
  · exact integral_congr_ae (.of_forall fun θ => by
      dsimp only [Function.comp_apply]
      rw [frameFactor_circle _ (by simp [norm_circleMap_zero]),mul_comm])
  · exact integral_congr_ae (.of_forall fun θ => by
      dsimp only [Function.comp_apply]
      rw [frame_inv ha (by simp [norm_circleMap_zero])])

end GeometricAnalysis.DiskGeometry
end

set_option doc.verso true

@[expose] public noncomputable section
open MeasureTheory Metric InnerProductSpace Filter
open scoped Real ContDiff Topology
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.DiskGeometry

namespace PID
def areaDiv (V : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ V z 1).re + (fderiv ℝ V z Complex.I).im

def Tangent (V : ℂ → ℂ) : Prop := ∀ z : ℂ, ‖z‖ = 1 → inner ℝ (V z) z = 0

end PID

end GeometricAnalysis.DiskGeometry
end

set_option doc.verso true
set_option maxHeartbeats 600000

public noncomputable section
open Complex MeasureTheory Metric InnerProductSpace Filter
open scoped Real ContDiff Topology
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.DiskGeometry.PID

variable {V : ℂ → ℂ} {f : ℂ → ℝ} {z : ℂ}

/-- **平面散度的乘积公式**

若 $`f:\mathbb C\to\mathbb R` 和 $`V:\mathbb C\to\mathbb C` 在 $`z` 实可微，
则 $`\operatorname{div}(fV)(z)=f(z)\operatorname{div}V(z)+Df(z)[V(z)]`。 -/
theorem areaDiv_smul (hf : DifferentiableAt ℝ f z) (hV : DifferentiableAt ℝ V z) :
    areaDiv (fun y => f y • V y) z = f z * areaDiv V z + fderiv ℝ f z (V z) := by
  have he (v : ℂ) : fderiv ℝ f z v = v.re * fderiv ℝ f z 1 + v.im * fderiv ℝ f z I := by
    have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
    conv => lhs; rw [hv, map_add, map_smul, map_smul]
    rfl
  simp only [areaDiv, (hf.hasFDerivAt.fun_smul hV.hasFDerivAt).fderiv, he (V z)]
  simp
  ring

/-- **切向场的平面散度积分消失**

若切向场 $`V:\mathbb C\to\mathbb C` 在每个 $`z\in\overline D` 处为 $`C^1`，
则 $`\int_D\operatorname{div}V\,dA=0`。 -/
theorem area_divergence (hV : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ 1 V z) (ht : Tangent V) :
    ∫ z, areaDiv V z ∂area = 0 := by
  let L : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv
      |>.toContinuousLinearMap
  let W (x : ℂ) := L ((innerSL ℝ (V x)).comp (ContinuousLinearMap.mul ℝ ℂ (-I)))
  have hc (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 1) : ContDiffAt ℝ 1 W x := by
    have hi : ContDiffAt ℝ 1 (fun y => innerSL ℝ (V y)) x :=
      (innerSL ℝ (E := ℂ)).contDiff.contDiffAt.comp x
        (hV x (mem_closedBall_zero_iff.mp hx))
    exact L.contDiff.contDiffAt.comp x (hi.clm_comp contDiffAt_const)
  have h := TauCeti.integral_extDeriv_closedBall zero_le_one hc
  have he (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 1) : extDeriv W x ![1,I] = areaDiv V x := by
    have hd := (hc x hx).differentiableAt one_ne_zero
    rw [TauCeti.extDeriv_apply_pair, ← fderiv_continuousAlternatingMap_apply_const_apply hd,
      ← fderiv_continuousAlternatingMap_apply_const_apply hd]
    have hv (w : ℂ) : fderiv ℝ (fun y => inner ℝ (V y) w) x =
        _ := (((hV x (mem_closedBall_zero_iff.mp hx)).differentiableAt one_ne_zero).hasFDerivAt.inner
          ℝ (hasFDerivAt_const w x)).fderiv
    change fderiv ℝ (fun y => inner ℝ (V y) (-I * I)) x 1 -
      fderiv ℝ (fun y => inner ℝ (V y) (-I * 1)) x I = _
    rw [hv, hv]
    simp [areaDiv, neg_mul, Complex.inner]
  have hw (w : ℂ) : -I * (w * I) = w := by
    rw [neg_mul, mul_left_comm, I_mul_I, mul_neg_one, neg_neg]
  have hf (t : ℝ) : W (circleMap 0 1 t) (fun _ => circleMap 0 1 t * I) = 0 := by
    change inner ℝ (V _) (-I * (_ * I)) = 0
    rw [hw]
    exact ht _ (by simp [norm_circleMap_zero])
  rw [setIntegral_congr_fun measurableSet_closedBall he,
    setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball 0 1)] at h
  simpa only [area, hf, intervalIntegral.integral_zero] using h

end GeometricAnalysis.DiskGeometry.PID
end
