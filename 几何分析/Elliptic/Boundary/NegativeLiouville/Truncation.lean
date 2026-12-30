module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option doc.verso true

/-!
# 圆盘负曲率 Liouville 方程的局部截断测试

截断剖面 $`\eta(s)=\int_0^s\max\{0,6t(1-t)\}\,dt`，开圆盘 $`D=B_1(0)\subset\mathbb C`。
-/

public noncomputable section
open Filter Metric Set
open scoped Gradient Topology

namespace GeometricAnalysis.NegativeLiouville

@[expose] def truncSlope (s : ℝ) : ℝ := max 0 (6 * s * (1 - s))

@[expose] def truncStep (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, truncSlope t

/-- **三次截断的正则性、取值及斜率**

令 $`g(t)=\max\{0,6t(1-t)\}`，$`\eta(s)=\int_0^s g(t)\,dt`。
则 $`\eta\in C^1(\mathbb R)`。对任意 $`s\in\mathbb R`，
$`0\le\eta(s)\le1`，$`0\le\eta'(s)=g(s)\le2`。
若 $`s\le0` 则 $`\eta(s)=g(s)=0`，若 $`s\ge1` 则 $`\eta(s)=1`。 -/
theorem truncStep_spec :
    ContDiff ℝ 1 truncStep ∧ ∀ s : ℝ,
      0 ≤ truncStep s ∧ truncStep s ≤ 1 ∧ HasDerivAt truncStep (truncSlope s) s ∧
      0 ≤ truncSlope s ∧ truncSlope s ≤ 2 ∧
      (s ≤ 0 → truncStep s = 0 ∧ truncSlope s = 0) ∧ (1 ≤ s → truncStep s = 1) := by
  have hc : Continuous truncSlope := by unfold truncSlope; fun_prop
  have hd (s : ℝ) : HasDerivAt truncStep (truncSlope s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hn (s : ℝ) : 0 ≤ truncSlope s := le_max_left _ _
  have hm : Monotone truncStep := monotone_of_hasDerivAt_nonneg hd hn
  have hz (s : ℝ) (hs : s ≤ 0) : truncSlope s = 0 :=
    max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have h0 (s : ℝ) (hs : s ≤ 0) : truncStep s = 0 := by
    have he : EqOn truncSlope (fun _ ↦ (0 : ℝ)) (uIcc 0 s) := by
      rw [uIcc_of_ge hs]
      exact fun t ht ↦ hz t ht.2
    rw [truncStep, intervalIntegral.integral_congr he]
    simp
  have hone : truncStep 1 = 1 := by
    have hp : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (truncSlope x) x := by
      rw [uIcc_of_le zero_le_one]
      intro x hx
      rw [truncSlope, max_eq_right (mul_nonneg (mul_nonneg (by norm_num) hx.1)
        (sub_nonneg.mpr hx.2))]
      convert! (((hasDerivAt_id' x).fun_pow 2).const_mul 3).fun_sub
        (((hasDerivAt_id' x).fun_pow 3).const_mul 2) using 1
      norm_num
      ring
    rw [truncStep, intervalIntegral.integral_eq_sub_of_hasDerivAt hp
      (hc.intervalIntegrable _ _)]
    norm_num
  have h1 (s : ℝ) (hs : 1 ≤ s) : truncStep s = 1 := by
    have he : EqOn truncSlope (fun _ ↦ (0 : ℝ)) (uIcc 1 s) := by
      rw [uIcc_of_le hs]
      intro t ht
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1])
        (sub_nonpos.mpr ht.1))
    rw [truncStep, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 s), intervalIntegral.integral_congr he]
    simpa [truncStep] using hone
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hd s).differentiableAt,
    (show deriv truncStep = truncSlope from funext fun s ↦ (hd s).deriv).symm ▸ hc⟩,
    fun s ↦ ⟨?_, ?_, hd s, hn s, ?_, fun hs ↦ ⟨h0 s hs, hz s hs⟩, h1 s⟩⟩
  · rcases le_total s 0 with h | h
    · exact (h0 s h).ge
    · exact (h0 0 le_rfl).ge.trans (hm h)
  · rcases le_total 1 s with h | h
    · exact (h1 s h).le
    · exact (hm h).trans hone.le
  · exact max_le (by norm_num) (by nlinarith [sq_nonneg (2 * s - 1)])

/-- **跨人工交界延零的截断测试及其梯度估计**

设 $`p\in\mathbb C`，$`r,k\in\mathbb R`，$`u:\mathbb C\to\mathbb R`
在 $`\overline D=\{|x|\le1\}` 的每一点为 $`C^1`，
且 $`u<k` 于 $`\overline D\cap\{|x-p|=r\}`。
则存在 $`f:\mathbb C\to\mathbb R` 在 $`\overline D` 的每一点为 $`C^1`，
并且对所有 $`x\in\overline D`（包括边界迹），有 $`0\le f(x)\le1`；
若 $`|x-p|<r` 则 $`f(x)=0`，若 $`|x-p|\ge r` 且 $`u(x)\ge k+1`
则 $`f(x)=1`。在 $`\{|x-p|\ge r,\ u(x)>k\}` 之外梯度为零，
且在整个闭盘上 $`|\nabla f|^2\le 2\nabla u\cdot\nabla f`。 -/
theorem exists_test {p : ℂ} {r k : ℝ} {u : ℂ → ℝ}
    (hu : ∀ x ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 u x)
    (hlow : ∀ x ∈ closedBall (0 : ℂ) 1, dist x p = r → u x < k) :
    ∃ f : ℂ → ℝ, (∀ x ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 f x) ∧
      ∀ x ∈ closedBall (0 : ℂ) 1, 0 ≤ f x ∧ f x ≤ 1 ∧
        (dist x p < r → f x = 0) ∧ (r ≤ dist x p → k + 1 ≤ u x → f x = 1) ∧
        (¬ (r ≤ dist x p ∧ k < u x) → ∇ f x = 0) ∧
        ‖∇ f x‖ ^ 2 ≤ 2 * inner ℝ (∇ u x) (∇ f x) := by
  let v (x : ℂ) := u x - k
  let f (x : ℂ) := if r ≤ dist x p then truncStep (v x) else 0
  obtain ⟨hc, hs⟩ := truncStep_spec
  have hr (x : ℂ) : ContinuousAt (fun y ↦ dist y p) x :=
    continuousAt_id.dist continuousAt_const
  have hzero (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 1) (h : dist x p ≤ r) :
      f =ᶠ[𝓝 x] Function.const ℂ 0 := by
    rcases h.eq_or_lt with he | hl
    · filter_upwards [(hu x hx).continuousAt.eventually_lt continuousAt_const
        (hlow x hx he)] with y hy
      have hz : truncStep (v y) = 0 := ((hs _).2.2.2.2.2.1 (sub_nonpos.mpr hy.le)).1
      simp [f, hz]
    · filter_upwards [(hr x).eventually_lt continuousAt_const hl] with y hy
      exact ite_eq_right (not_le.mpr hy)
  have hout (x : ℂ) (h : r < dist x p) : f =ᶠ[𝓝 x] truncStep ∘ v := by
    filter_upwards [continuousAt_const.eventually_lt (hr x) h] with y hy
    exact ite_eq_left hy.le
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    rcases le_or_gt (dist x p) r with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero x hx h)
    · have hv : ContDiffAt ℝ 1 v x := (hu x hx).sub contDiffAt_const
      exact (hc.contDiffAt.comp x hv).congr_of_eventuallyEq (hout x h)
  intro x hx
  obtain ⟨hn, hb, hd, hn', hb', h0, h1⟩ := hs (v x)
  refine ⟨?_, ?_, fun h ↦ ite_eq_right (not_le.mpr h), ?_, ?_⟩
  · unfold f
    split <;> first | exact hn | exact le_rfl
  · unfold f
    split <;> first | exact hb | exact zero_le_one
  · intro h hu1
    exact (ite_eq_left h).trans (h1 (by unfold v; linarith))
  rcases le_or_gt (dist x p) r with h | h
  · have hg : ∇ f x = 0 := (hzero x hx h).gradient_eq.trans (gradient_const x 0)
    simp [hg]
  have hv : HasFDerivAt v (fderiv ℝ u x) x :=
    ((hu x hx).differentiableAt one_ne_zero).hasFDerivAt.sub_const k
  have hg : ∇ f x = truncSlope (v x) • ∇ u x := by
    rw [(hout x h).gradient_eq, (hd.comp_hasFDerivAt x hv).hasGradientAt.gradient]
    simp [gradient]
  constructor
  · intro H
    have hz := (h0 (sub_nonpos.mpr (le_of_not_gt fun hu' ↦ H ⟨h.le, hu'⟩))).2
    rw [hg, hz, zero_smul]
  · rw [← real_inner_self_eq_norm_sq, hg, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right hb' (mul_nonneg hn' (sq_nonneg _))

end GeometricAnalysis.NegativeLiouville
