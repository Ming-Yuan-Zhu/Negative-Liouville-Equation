module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevReflection
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Developing
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Mobius
import TauCeti.Analysis.Complex.Conformal.Moebius
import Mathlib.Analysis.Complex.RemovableSingularity

set_option doc.verso true

/-!
# 圆盘展开映射的归心与边界度量

记 $`D=B_1(0)\subset\mathbb C,\ X=\overline D,\ Y=\partial D` 且
$`T_a(w)=(w-a)/(1-\bar a w)`。
-/

public noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

/-- **圆盘自同构保持展开度量**　设 $`a\in D,\ z\in\mathbb C`。
若 $`G:\mathbb C\to\mathbb C` 在 $`z` 复可微且 $`G(z)\in D`，则
$`\frac{4|(T_a\circ G)'(z)|^2}{(1-|T_a(G(z))|^2)^2}
=\frac{4|G'(z)|^2}{(1-|G(z)|^2)^2}`。 -/
theorem mob_metric {a z : ℂ} {G : ℂ → ℂ} (hA : ‖a‖ < 1)
    (hd : DifferentiableAt ℂ G z) (hg : ‖G z‖ < 1) :
    4 * ‖deriv (mob a ∘ G) z‖^2 / (1-‖mob a (G z)‖^2)^2 =
      4 * ‖deriv G z‖^2 / (1-‖G z‖^2)^2 := by
  have hx := mem_closedBall_zero_iff.mpr hg.le
  have hden := pow_ne_zero 2 (norm_ne_zero_iff.mpr (mob_den hA hx))
  have hdef : 1 - ‖mob a (G z)‖^2 = (1-‖G z‖^2) * jac a (G z) := by
    rw [mob,jac,norm_div,div_pow,← mul_div_assoc,
      ← TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (G z) a,sub_div]
    exact congrArg (fun t ↦ t - ‖G z - a‖^2 / ‖1 - star a * G z‖^2) (div_self hden).symm
  obtain ⟨d,hder,hjac⟩ := mob_deriv hA hx
  rw [(hder.comp z hd.hasDerivAt).deriv,norm_mul,hjac,hdef]
  have hp := jac_pos hA hx
  have hg' := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hg
  field_simp

/-- **圆盘展开映射归心后满足闭盘去点度量公式**　设
$`q\in Y,\ \kappa>0,\ 0<c<1,\ H=\sqrt\kappa(1+c^2)/(2c)`，
$`v:\mathbb C\to\mathbb R` 与 $`G:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}`
连续，$`G` 在 $`D` 中全纯且在 $`X\setminus\{q\}` 中取值于 $`D`。
若在 $`D` 中有 $`|G|<1,\ \kappa e^v=4|G'|^2/(1-|G|^2)^2`，
且 $`a\in D` 满足 $`|T_a\circ G|=c` 于 $`Y\setminus\{q\}`，
则存在 $`F:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}` 的每点附近全纯，
在该集合上满足 $`|F|<1,\ \kappa e^v=4|F'|^2/(1-|F|^2)^2`，
并在 $`Y\setminus\{q\}` 上满足 $`|F|=c`。 -/
theorem developing_recenter {q : ℂ} {κ H c : ℝ} {G : ℂ → ℂ} {v : Scalar}
    (hq : q ∈ Y) (hk : 0 < κ) (hc : 0 < c) (hc' : c < 1)
    (hH : H = √κ * (1+c^2) / (2*c)) (hv : ContinuousOn v (X \ {q}))
    (hG : ContinuousOn G (X \ {q})) (ha : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1))
    (hm : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ < 1 ∧
      κ * exp (v z) = 4 * ‖deriv G z‖^2 / (1-‖G z‖^2)^2)
    (hb : ∀ z ∈ X, z ≠ q → ‖G z‖ < 1) {a : ℂ} (hA : ‖a‖ < 1)
    (hy : ∀ z ∈ Y, z ≠ q → ‖mob a (G z)‖ = c) :
    ∃ F, Developing q κ H c v F := by
  let S := X \ {q}
  let D := ball (0 : ℂ) 1
  have hds : D ⊆ S := by
    intro z hz
    refine ⟨ball_subset_closedBall hz,?_⟩
    rintro (rfl : z = q)
    exact (mem_ball.mp hz).ne (mem_sphere.mp hq)
  have hsd : S ⊆ closure D := by
    rw [show closure D = X from closure_ball _ one_ne_zero]
    exact sdiff_subset
  have hcont : ContinuousOn (mob a ∘ G) S := by
    intro z hz
    have hx := mem_closedBall_zero_iff.mpr (hb z hz.1 hz.2).le
    exact (mob_reg hA _ hx).continuousAt.comp_continuousWithinAt (hG z hz)
  have han : AnalyticOnNhd ℂ (mob a ∘ G) D := by
    intro z hz
    have hx := mem_closedBall_zero_iff.mpr (hm z hz).1.le
    exact ((ha z hz).sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul (ha z hz))) (mob_den hA hx)
  obtain ⟨F,hF,he⟩ := developing_reflection hq hc hc' hcont han hy
  have hfd (z : ℂ) (hz : z ∈ S) : ‖F z‖ < 1 := by
    rw [he hz]
    exact mem_ball_zero_iff.mp (mob_D hA (mem_ball_zero_iff.mpr (hb z hz.1 hz.2)))
  refine ⟨F,hq,hk,hc,hc',hH,hF,fun z hz he ↦ hfd z ⟨hz,he⟩,?_,?_⟩
  · have hfc : ContinuousOn F S := fun z hz ↦ (hF z hz.1 hz.2).continuousAt.continuousWithinAt
    have hdc : ContinuousOn (deriv F) S :=
      fun z hz ↦ (hF z hz.1 hz.2).deriv.continuousAt.continuousWithinAt
    have hr : ContinuousOn (fun z ↦ 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2) S :=
      (continuousOn_const.mul (hdc.norm.pow 2)).div
        ((continuousOn_const.sub (hfc.norm.pow 2)).pow 2)
        (fun z hz ↦ pow_ne_zero 2 (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (hfd z hz)).ne')
    have hmet : EqOn (fun z ↦ κ * exp (v z))
        (fun z ↦ 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2) S := by
      refine EqOn.of_subset_closure ?_ (continuousOn_const.mul hv.rexp) hr hds hsd
      intro z hz
      have hnb : F =ᶠ[𝓝 z] mob a ∘ G := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw using he (hds hw)
      change κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2
      rw [hnb.deriv_eq,hnb.self_of_nhds,Function.comp_apply,
        mob_metric hA (ha z hz).differentiableAt (hm z hz).1]
      exact (hm z hz).2
    exact fun _ hz hne ↦ hmet ⟨hz,hne⟩
  · intro z hz hne
    rw [he ⟨sphere_subset_closedBall hz,hne⟩]
    exact hy _ hz hne

end GeometricAnalysis.NegativeLiouville
end
