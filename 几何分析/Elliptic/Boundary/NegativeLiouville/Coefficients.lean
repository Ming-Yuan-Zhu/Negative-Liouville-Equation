module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem

set_option doc.verso true

/-!
# 曲率系数的一致界与子列
-/

public noncomputable section
open Filter Metric Set
open scoped Topology

namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h : Scalar}

/-- **两种曲率保持严格符号且一致有界**

设 $`(K_n,h_n,u_n)` 为圆盘弱解列，$`K_n\to K<0` 在 $`X` 上、
$`h_n\to h>0` 在 $`Y` 上均为 $`C^1` 收敛。存在 $`c>0` 和 $`M\ge0`，使得充分大的
 $`n` 满足 $`c\le -K_n(x)\le M\ (x\in X)` 和 $`c\le h_n(y)\le M\ (y\in Y)`。 -/
theorem Converges.signed_bounds (cv : Converges s K h) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ᶠ n in atTop,
      (∀ x ∈ X, c ≤ -(s n).K x ∧ -(s n).K x ≤ M) ∧
      (∀ x ∈ Y, c ≤ (s n).h x ∧ (s n).h x ≤ M) := by
  have hX : X.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hY : Y.Nonempty := ⟨1, by simp [Y]⟩
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn hX cv.regK.continuousOn
  obtain ⟨b, hb, hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn hX cv.regK.continuousOn
  obtain ⟨d, hd, hlow⟩ := (isCompact_sphere _ _).exists_isMinOn hY cv.conth
  obtain ⟨e, he, hhigh⟩ := (isCompact_sphere _ _).exists_isMaxOn hY cv.conth
  let c := min (-K a) (h d) / 2
  have hc : 0 < c := half_pos (lt_min (neg_pos.mpr (cv.neg a ha)) (cv.pos d hd))
  have hM : 0 < max (-K b) (h e) := (cv.pos e he).trans_le (le_max_right _ _)
  refine ⟨c, max (-K b) (h e) + c, hc, (add_pos hM hc).le, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp cv.K0 c hc,
    Metric.tendstoUniformlyOn_iff.mp cv.h0 c hc] with n hnK hnh
  constructor
  · intro x hx
    have hdist := hnK x hx
    rw [Real.dist_eq, abs_lt] at hdist
    have hl : 2 * c ≤ -K x := by
      dsimp [c]
      linarith [min_le_left (-K a) (h d), show K x ≤ K a from hmax hx]
    have hu : -K x ≤ max (-K b) (h e) :=
      (neg_le_neg (show K b ≤ K x from hmin hx)).trans (le_max_left _ _)
    constructor <;> linarith
  · intro x hx
    have hdist := hnh x hx
    rw [Real.dist_eq, abs_lt] at hdist
    have hl : 2 * c ≤ h x := by
      dsimp [c]
      linarith [min_le_right (-K a) (h d), show h d ≤ h x from hlow hx]
    have hu : h x ≤ max (-K b) (h e) := (show h x ≤ h e from hhigh hx).trans (le_max_right _ _)
    constructor <;> linarith

/-- **面积和边界质量权的一致上下界**

设 $`(K_n,h_n,u_n)` 为圆盘弱解列，$`K_n\to K<0` 在 $`X` 上、
$`h_n\to h>0` 在 $`Y` 上均为 $`C^1` 收敛。存在 $`c>0` 和 $`M\ge0`，使得充分大的
 $`n` 满足 $`c\le |K_n(x)|\le M\ (x\in X)` 和 $`c\le h_n(y)\le M\ (y\in Y)`。 -/
theorem Converges.bounds (cv : Converges s K h) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ᶠ n in atTop,
      (∀ x ∈ X, c ≤ |(s n).K x| ∧ |(s n).K x| ≤ M) ∧
      (∀ x ∈ Y, c ≤ (s n).h x ∧ (s n).h x ≤ M) := by
  obtain ⟨c, M, hc, hM, hbound⟩ := cv.signed_bounds
  refine ⟨c, M, hc, hM, ?_⟩
  filter_upwards [hbound] with n hn
  refine ⟨fun x hx => ?_, hn.2⟩
  have hK := hn.1 x hx
  rw [abs_of_nonpos (neg_nonneg.mp (hc.le.trans hK.1))]
  exact hK

/-- **曲率收敛在子列上保持**

若圆盘弱解列满足 $`K_n\to K<0` 于 $`C^1(X)`，
$`h_n\to h>0` 于 $`C^1(Y)`，则对任意严格递增的 $`\sigma:\mathbb N\to\mathbb N`，
$`K_{\sigma(n)}\to K<0` 于 $`C^1(X)`，$`h_{\sigma(n)}\to h>0` 于 $`C^1(Y)`。 -/
theorem Converges.subseq (cv : Converges s K h) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Converges (s ∘ σ) K h := by
  have ht := hσ.tendsto_atTop
  exact ⟨cv.regK, cv.regh, cv.neg, cv.pos,
    cv.K0.seq_tendstoUniformlyOn σ ht, cv.K1.seq_tendstoUniformlyOn σ ht,
    cv.h0.seq_tendstoUniformlyOn σ ht, fun V hV => ht.eventually (cv.h1 V hV)⟩

/-- **整列爆破点在子列上保持**

对任意圆盘弱解列 $`s` 和严格递增的 $`\sigma:\mathbb N\to\mathbb N`，
有 $`S(s)\subseteq S(s\circ\sigma)`。 -/
theorem S_subseq {σ : ℕ → ℕ} (hσ : StrictMono σ) : S s ⊆ S (s ∘ σ) := by
  rintro p ⟨hp, x, hx, hxp, hu⟩
  exact ⟨hp, x ∘ σ, fun n => hx (σ n), hxp.comp hσ.tendsto_atTop, hu.comp hσ.tendsto_atTop⟩

end GeometricAnalysis.NegativeLiouville
end
