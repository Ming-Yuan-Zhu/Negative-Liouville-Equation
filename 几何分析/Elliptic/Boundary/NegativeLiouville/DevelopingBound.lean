module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option doc.verso true

/-!
# 去掉一个边界点的展开映射的模与法向导数

记 $`D=B_1(0)\subset\mathbb C`，$`X=\overline D`，$`Y=\partial D`。
-/

public noncomputable section
open Filter Metric Set InnerProductSpace
open scoped Topology ComplexConjugate
namespace GeometricAnalysis.NegativeLiouville

variable {q : ℂ} {F : ℂ → ℂ} {c : ℝ}

/-- **展开映射在去点闭盘上的模界**

设 $`q\in Y`，$`0<c<1`，$`F:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}`
各点附近复解析，$`|F|<1` 于 $`X\setminus\{q\}`，
$`|F|=c` 于 $`Y\setminus\{q\}`。则 $`|F|\le c` 于 $`X\setminus\{q\}`。 -/
theorem developing_bound (hq : q ∈ Y) (hc : 0 < c) (_hc' : c < 1)
    (hf : ∀ z ∈ X, z ≠ q → AnalyticAt ℂ F z)
    (hb : ∀ z ∈ X, z ≠ q → ‖F z‖ < 1)
    (hy : ∀ z ∈ Y, z ≠ q → ‖F z‖ = c) : ∀ z ∈ X, z ≠ q → ‖F z‖ ≤ c := by
  intro z hz hne
  by_contra! h
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2 / ‖z-q‖) ((one_lt_div hc).mpr h)
  let G := fun x ↦ (x-q) * F x ^ n
  have hreg (x : ℂ) (hx : x ∈ X) (he : x ≠ q) : DifferentiableAt ℂ G x :=
    (differentiableAt_id.sub_const q).mul ((hf x hx he).differentiableAt.pow n)
  have hG : DiffContOnCl ℂ G (ball 0 1) := by
    constructor
    · intro x hx
      have he : x ≠ q := by
        rintro rfl
        exact (mem_ball.mp hx).ne (mem_sphere.mp hq)
      exact (hreg _ (ball_subset_closedBall hx) he).differentiableWithinAt
    rw [closure_ball _ one_ne_zero]
    intro x hx
    by_cases he : x = q
    · subst x
      apply Metric.continuousWithinAt_iff.mpr
      intro ε hε
      refine ⟨ε, hε, ?_⟩
      intro y hy' hyd
      by_cases hey : y = q
      · rwa [hey, dist_self]
      simp only [G, sub_self, zero_mul, dist_zero_right, norm_mul, norm_pow]
      rw [dist_eq_norm] at hyd
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀
        (norm_nonneg _) (hb y hy' hey).le)).trans_lt hyd
    exact (hreg _ hx he).continuousAt.continuousWithinAt
  have hfront (x : ℂ) (hx : x ∈ frontier (ball (0:ℂ) 1)) : ‖G x‖ ≤ 2 * c^n := by
    have hx' : x ∈ Y := frontier_ball_subset_sphere hx
    by_cases he : x = q
    · simp only [G, he, sub_self, zero_mul, norm_zero]
      positivity
    rw [show G x = (x-q) * F x ^ n from rfl, norm_mul, norm_pow, hy x hx' he]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc.le n)
    exact (norm_sub_le _ _).trans_eq (by
      rw [mem_sphere_zero_iff_norm.mp hx', mem_sphere_zero_iff_norm.mp hq, one_add_one_eq_two])
  have hz' : z ∈ closure (ball (0:ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
  have hu := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG hfront hz'
  simp only [G, norm_mul, norm_pow] at hu
  rw [div_pow, div_lt_div_iff₀ hd (pow_pos hc _)] at hn
  exact hn.not_ge ((mul_comm _ _).le.trans hu)

/-- **展开映射在单位圆周的外法向导数**

设 $`q\in Y`，$`0<c<1`，$`F:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}`
各点附近复解析，$`|F|<1` 于 $`X\setminus\{q\}`，
$`|F|=c` 于 $`Y\setminus\{q\}`。则对任意 $`z\in Y\setminus\{q\}`，
存在 $`t\in\mathbb R`，$`t\ge0`，使得 $`F'(z)z=tF(z)`。 -/
theorem developing_normal (hq : q ∈ Y) (hc : 0 < c) (hc' : c < 1)
    (hf : ∀ z ∈ X, z ≠ q → AnalyticAt ℂ F z)
    (hb : ∀ z ∈ X, z ≠ q → ‖F z‖ < 1)
    (hy : ∀ z ∈ Y, z ≠ q → ‖F z‖ = c) :
    ∀ z ∈ Y, z ≠ q → ∃ t : ℝ, 0 ≤ t ∧ deriv F z * z = (t : ℂ) * F z := by
  intro z hz hne
  have hx : z ∈ X := sphere_subset_closedBall hz
  have hd := (hf z hx hne).differentiableAt.hasDerivAt
  let D := deriv F z * z * conj (F z)
  have hre : 0 ≤ D.re := by
    have hm : IsLocalMaxOn (fun w ↦ ‖F w‖^2) X z := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (isOpen_ne.mem_nhds hne)] with w hw he
      rw [hy z hz hne]
      exact pow_le_pow_left₀ (norm_nonneg _) (developing_bound hq hc hc' hf hb hy _ hw he) 2
    have htan : 0 - z ∈ posTangentConeAt X z :=
      sub_mem_posTangentConeAt_of_segment_subset ((convex_closedBall _ _).segment_subset hx
        (mem_closedBall_self zero_le_one))
    have hh := hm.hasFDerivWithinAt_nonpos
      (hd.hasFDerivAt.restrictScalars ℝ).norm_sq.hasFDerivWithinAt htan
    change (2 : ℕ) • inner ℝ (F z) ((0-z) * deriv F z) ≤ 0 at hh
    rw [two_smul, Complex.inner, zero_sub, neg_mul, neg_mul, Complex.neg_re,
      mul_comm z (deriv F z)] at hh
    unfold D
    linarith only [hh]
  have him : D.im = 0 := by
    have hz' : circleMap 0 1 z.arg = z := by
      simpa only [mem_sphere_zero_iff_norm.mp hz] using circleMap_zero_norm_arg z
    have he : (fun t ↦ ‖(F ∘ circleMap 0 1) t‖^2) =ᶠ[𝓝 z.arg] fun _ ↦ c^2 := by
      filter_upwards [(continuous_circleMap 0 1).continuousAt.eventually_ne
        (hz'.trans_ne hne)] with t ht
      exact congrArg (· ^ 2) (hy _ (circleMap_mem_sphere _ zero_le_one t) ht)
    have hd' : HasDerivAt F (deriv F (circleMap 0 1 z.arg)) (circleMap 0 1 z.arg) := by
      rwa [hz']
    have hh := (hd'.scomp (h := circleMap 0 1) z.arg
      (hasDerivAt_circleMap 0 1 z.arg)).norm_sq.deriv.symm.trans he.deriv_eq
    rw [deriv_const, Function.comp_apply, hz', smul_eq_mul, Complex.inner,
      show z * Complex.I * deriv F z * conj (F z) = D * Complex.I by unfold D; ring,
      Complex.mul_I_re] at hh
    linarith only [hh]
  have hpos : 0 < ‖F z‖ := (hy z hz hne).symm ▸ hc
  refine ⟨D.re / ‖F z‖^2, div_nonneg hre (sq_nonneg _), ?_⟩
  apply mul_right_cancel₀ (show conj (F z) ≠ 0 by simpa using norm_pos_iff.mp hpos)
  change D = _ * F z * conj (F z)
  have hD : (D.re : ℂ) = D := Complex.ext rfl (by simp [him])
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ (sq_pos_of_pos hpos).ne', hD]

end GeometricAnalysis.NegativeLiouville
end
