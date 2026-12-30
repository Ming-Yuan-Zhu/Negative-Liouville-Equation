module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import Mathlib.Data.Set.Card

set_option doc.verso true

/-!
# 圆盘负曲率方程的 Morse 指数与局部稳定性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

namespace Solution

/-- **局部稳定性**　圆盘解 $`s` 在 $`U\subseteq\mathbb C` 稳定指
所有满足 $`\overline D\cap\operatorname{supp}\psi\subseteq U` 的测试函数
$`\psi` 均有 $`Q_s(\psi)\ge0`，这里支集指闭支集。 -/
@[expose] def Stable (s : Solution) (U : Set ℂ) : Prop :=
  ∀ ψ : Scalar, Test ψ → X ∩ tsupport ψ ⊆ U → 0 ≤ s.Q ψ

variable {d m : ℕ} {s : Solution}

/-- **不交区域上向量和的平方范数**

设 $`U_i\subseteq\mathbb C`（$`1\le i\le d`）两两不交，$`x\in\mathbb C`，
$`a_i\in\mathbb R`，$`w_i` 属于实赋范空间 $`V`，且 $`x\notin U_i`
时 $`w_i=0`。则 $`\|\sum_i a_iw_i\|^2=\sum_i a_i^2\|w_i\|^2`。 -/
theorem disjoint_norm_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Fin d → Set ℂ} (hU : Pairwise fun i j ↦ Disjoint (U i) (U j))
    {x : ℂ} (a : Fin d → ℝ) (w : Fin d → V) (hw : ∀ i, x ∉ U i → w i = 0) :
    ‖∑ i, a i • w i‖ ^ 2 = ∑ i, a i ^ 2 * ‖w i‖ ^ 2 := by
  by_cases h : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := h
    have hz (j : Fin d) (hj : j ≠ i) : w j = 0 :=
      hw j (disjoint_left.mp (hU hj.symm) hi)
    rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [hz j hj]),
      Fintype.sum_eq_single i (fun j hj ↦ by simp [hz j hj]), norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  · have hz (i : Fin d) : w i = 0 := hw i fun hi ↦ h ⟨i, hi⟩
    simp [hz]

/-- **支集不交时二次变分的分解**

设 $`s` 是圆盘弱解，$`U_i\subseteq\mathbb C`（$`1\le i\le d`）两两不交，
测试函数 $`\psi_i` 满足 $`\overline D\cap\operatorname{supp}\psi_i\subseteq U_i`。
则对所有 $`a\in\mathbb R^d`，$`Q_s(\sum_i a_i\psi_i)=\sum_i a_i^2 Q_s(\psi_i)`。 -/
theorem Q_sum_disjoint (s : Solution) {U : Fin d → Set ℂ}
    (hU : Pairwise fun i j ↦ Disjoint (U i) (U j)) {ψ : Fin d → Scalar}
    (hψ : ∀ i, Test (ψ i)) (hsub : ∀ i, X ∩ tsupport (ψ i) ⊆ U i) (a : Fin d → ℝ) :
    s.Q (∑ i, a i • ψ i) = ∑ i, a i ^ 2 * s.Q (ψ i) := by
  have hz {x : ℂ} (hx : x ∈ X) (i : Fin d) (hi : x ∉ U i) : x ∉ tsupport (ψ i) :=
    fun ht ↦ hi (hsub i ⟨hx, ht⟩)
  have hv (x : ℂ) (hx : x ∈ X) :
      ((∑ i, a i • ψ i) x) ^ 2 = ∑ i, a i ^ 2 * ψ i x ^ 2 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, Real.norm_eq_abs, sq_abs] using
      disjoint_norm_sq hU a (fun i ↦ ψ i x)
        (fun i hi ↦ image_eq_zero_of_notMem_tsupport (hz hx i hi))
  have hg (x : ℂ) (hx : x ∈ X) :
      ‖∇ (∑ i, a i • ψ i) x‖ ^ 2 = ∑ i, a i ^ 2 * ‖∇ (ψ i) x‖ ^ 2 := by
    have hd : HasFDerivAt (∑ i, a i • ψ i) (∑ i, a i • fderiv ℝ (ψ i) x) x :=
      HasFDerivAt.sum fun i _ ↦
        ((hψ i x hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul (a i)
    have he : ∇ (∑ i, a i • ψ i) x = ∑ i, a i • ∇ (ψ i) x := by
      simp [gradient, hd.fderiv]
    rw [he]
    refine disjoint_norm_sq hU (x := x) a (fun i ↦ ∇ (ψ i) x) ?_
    intro i hi
    exact (notMem_tsupport_iff_eventuallyEq.mp (hz hx i hi)).gradient_eq.trans
      (gradient_const x 0)
  let F (i : Fin d) (x : ℂ) := ‖∇ (ψ i) x‖ ^ 2 + 2 * density s.K s.u x * ψ i x ^ 2
  let G (i : Fin d) (x : ℂ) := lineDensity s.h s.u x * ψ i x ^ 2
  have hf (i : Fin d) : Integrable (fun x ↦ a i ^ 2 * F i x) area :=
    (int_area (((hψ i).grad.norm.pow 2).add
      ((continuousOn_const.mul s.contA).mul ((hψ i).cont.pow 2)))).const_mul _
  have hb (i : Fin d) : Integrable (fun x ↦ a i ^ 2 * G i x) ds :=
    (int_ds (s.contB.mul ((hψ i).trace.pow 2))).const_mul _
  calc
    _ = (∫ x, ∑ i, a i ^ 2 * F i x ∂area) - ∫ x, ∑ i, a i ^ 2 * G i x ∂ds := by
      unfold Q
      congr 1
      · apply integral_congr_ae
        filter_upwards [area_mem] with x hx
        rw [hg x hx, hv x hx, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [F]; ring
      · apply integral_congr_ae
        filter_upwards [ds_mem] with x hx
        rw [hv x (sphere_subset_closedBall hx), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [G]; ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ hf i), integral_finsetSum _ (fun i _ ↦ hb i),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_const_mul, ← mul_sub]
      rfl

/-- **Morse 指数限制不稳定区域的数目**

设圆盘解 $`s` 满足 $`\operatorname{ind}(s)\le m`。若
$`U_i\subseteq\mathbb C`（$`1\le i\le d`）两两不交，且对每个 $`i`
都存在测试函数 $`\psi_i` 满足 $`\overline D\cap\operatorname{supp}\psi_i\subseteq U_i`
及 $`Q_s(\psi_i)<0`，则 $`d\le m`。 -/
theorem IndexLE.disjoint_bound (hi : s.IndexLE m) {U : Fin d → Set ℂ}
    (hU : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (h : ∀ i, ¬ s.Stable (U i)) : d ≤ m := by
  unfold Stable at h
  push Not at h
  choose ψ hψ hsub hneg using h
  let L : (Fin d → ℝ) →ₗ[ℝ] Scalar := {
    toFun := fun a ↦ ∑ i, a i • ψ i
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have hL (a : Fin d → ℝ) (ha : a ≠ 0) : s.Q (L a) < 0 := by
    change s.Q (∑ i, a i • ψ i) < 0
    rw [s.Q_sum_disjoint hU hψ hsub]
    obtain ⟨i, hne⟩ := Function.ne_iff.mp ha
    exact Finset.sum_neg' (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hneg j).le)
      ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) (hneg i)⟩
  refine hi d L ?_ ?_ hL
  · rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have hn := hL a hne
    have h0 : s.Q 0 = 0 := by
      change s.Q (Function.const ℂ 0) = 0
      simp only [Q, gradient_const]
      simp
    rw [ha, h0] at hn
    exact lt_irrefl _ hn
  · intro a x hx
    change ContDiffAt ℝ 1 (∑ i, a i • ψ i) x
    simp only [show (∑ i, a i • ψ i) = fun y ↦ ∑ i, a i • ψ i y by
      ext; simp [Finset.sum_apply]]
    exact ContDiffAt.sum fun i _ ↦ (hψ i x hx).const_smul (a i)

/-- **不交区域中至少一处局部稳定**

设 $`\operatorname{ind}(s)\le m` 且 $`U_1,\ldots,U_{m+1}\subseteq\mathbb C`
两两不交。则存在 $`i`，使所有满足 $`\overline D\cap\operatorname{supp}\psi\subseteq U_i`
的测试函数 $`\psi` 都满足 $`Q_s(\psi)\ge0`。 -/
theorem IndexLE.exists_stable (hi : s.IndexLE m) {U : Fin (m+1) → Set ℂ}
    (hU : Pairwise fun i j ↦ Disjoint (U i) (U j)) : ∃ i, s.Stable (U i) := by
  by_contra! h
  exact (Nat.not_succ_le_self m) (hi.disjoint_bound hU h)

end Solution

variable {s : ℕ → Solution} {m : ℕ}

/-- **最终局部不稳定点的数量**

设 $`s_n` 为圆盘解列，$`\operatorname{ind}(s_n)\le m` 对无穷多个 $`n` 成立。
若 $`P\subseteq\mathbb C` 满足对每个 $`p\in P`、每个 $`r>0`，所有充分大的
$`n` 均有测试函数 $`\psi_n` 满足
$`\overline D\cap\operatorname{supp}\psi_n\subseteq B_r(p)` 及
$`Q_{s_n}(\psi_n)<0`，则 $`P` 有限且 $`\# P\le m`。 -/
theorem count_unstable (hi : ∃ᶠ n in atTop, (s n).IndexLE m)
    {P : Set ℂ} (hp : ∀ p ∈ P, ∀ r > 0, ∀ᶠ n in atTop, ¬ (s n).Stable (ball p r)) :
    P.Finite ∧ P.ncard ≤ m := by
  rw [← encard_le_coe_iff_finite_ncard_le, ← ENat.lt_add_one_iff (by simp : (m : ℕ∞) ≠ ⊤),
    ← Nat.cast_succ]
  by_contra! hc
  obtain ⟨p, hP, hinj⟩ := (le_encard_iff_exists_fin_injective P (m+1)).mp hc
  have hd : Pairwise (Function.onFun Disjoint (fun i ↦ 𝓝 (p i))) :=
    fun _ _ hij ↦ disjoint_nhds_nhds.mpr (hinj.ne hij)
  obtain ⟨r, hr, hdis⟩ := hd.exists_mem_filter_basis_of_disjoint fun i ↦
    Metric.nhds_basis_ball (x := p i)
  have he : ∀ᶠ n in atTop, ∀ i, ¬ (s n).Stable (ball (p i) (r i)) :=
    eventually_all.mpr fun i ↦ hp _ (hP i) _ (hr i)
  obtain ⟨n, hn, hu⟩ := (hi.and_eventually he).exists
  exact Nat.not_succ_le_self m (hn.disjoint_bound (U := fun i ↦ ball (p i) (r i)) hdis hu)

/-- **超临界边界爆破点的条件性计数**

设 $`s_n` 为圆盘解列，$`K,h:\mathbb C\to\mathbb R`，$`m\in\mathbb N`，
且对所有 $`n` 有 $`\operatorname{ind}(s_n)\le m`。
若对每个 $`p\in S_1(s,K,h)` 和每个 $`r>0`，所有充分大的 $`n`
都有测试函数 $`\psi_n` 满足
$`\overline D\cap\operatorname{supp}\psi_n\subseteq B_r(p)` 和
$`Q_{s_n}(\psi_n)<0`，则 $`S_1(s,K,h)` 有限且基数至多为 $`m`。 -/
theorem count_S₁ {K h : Scalar} (hi : ∀ n, (s n).IndexLE m)
    (hneg : ∀ p ∈ S₁ s K h, ∀ r > 0, ∀ᶠ n in atTop,
      ∃ ψ : Scalar, Test ψ ∧ X ∩ tsupport ψ ⊆ ball p r ∧ (s n).Q ψ < 0) :
    (S₁ s K h).Finite ∧ (S₁ s K h).ncard ≤ m := by
  refine count_unstable (Eventually.of_forall hi).frequently fun p hp r hr ↦ ?_
  filter_upwards [hneg p hp r hr] with n hn
  obtain ⟨ψ, hψ, hs, hQ⟩ := hn
  exact fun hst ↦ hQ.not_ge (hst ψ hψ hs)

/-- **不接触圆周的局部稳定性**

设 $`s` 为圆盘弱解，$`U\subseteq\mathbb C` 与 $`\partial D` 不交。
则对所有满足 $`\overline D\cap\operatorname{supp}\psi\subseteq U` 的测试函数，
有 $`Q_s(\psi)\ge0`。 -/
theorem Solution.stable_off_boundary (u : Solution) {U : Set ℂ} (hd : Disjoint U Y) :
    u.Stable U := by
  intro ψ _ hs
  have he : (∫ x, lineDensity u.h u.u x * ψ x ^ 2 ∂ds) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ds_mem] with x hx
    have hz : x ∉ tsupport ψ :=
      fun ht ↦ disjoint_left.mp hd (hs ⟨sphere_subset_closedBall hx, ht⟩) hx
    simp [image_eq_zero_of_notMem_tsupport hz]
  rw [Solution.Q, he, sub_zero]
  exact integral_nonneg fun x ↦ by unfold density; positivity

open TopologicalSpace

/-- **有界 Morse 指数序列的局部稳定子列**

设 $`s_n` 为圆盘解列，$`m\in\mathbb N` 且对每个 $`n` 有
$`\operatorname{ind}(s_n)\le m`。则存在严格递增的 $`\phi:\mathbb N\to\mathbb N`
及有限集 $`P\subseteq\partial D`，$`\#P\le m`，使得对每个 $`p\in\overline D\setminus P`，
存在 $`r>0` 使得 $`s_{\phi(n)}` 在 $`B_r(p)` 上最终稳定；
对每个 $`p\in P` 及每个 $`r>0`，$`s_{\phi(n)}` 在 $`B_r(p)` 上最终不稳定。 -/
theorem stable_subseq (hi : ∀ n, (s n).IndexLE m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : Set ℂ, P ⊆ Y ∧ P.Finite ∧ P.ncard ≤ m ∧
      (∀ p ∈ X \ P, ∃ r > 0, ∀ᶠ n in atTop, (s (φ n)).Stable (ball p r)) ∧
      (∀ p ∈ P, ∀ r > 0, ∀ᶠ n in atTop, ¬ (s (φ n)).Stable (ball p r)) := by
  classical
  let b (n : ℕ) (V : countableBasis ℂ) : Bool := decide ((s n).Stable V.val)
  obtain ⟨g, _, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq (x := b) fun _ ↦ mem_univ _
  have hg (V : countableBasis ℂ) :
      ∀ᶠ n in atTop, (s (φ n)).Stable V.val ↔ g V = true := by
    have hh := tendsto_pi_nhds.mp ht V
    rw [nhds_discrete, tendsto_pure] at hh
    filter_upwards [hh] with n hn
    change decide ((s (φ n)).Stable V.val) = g V at hn
    rw [← hn, decide_eq_true_eq]
  let P : Set ℂ := {p | p ∈ Y ∧ ∀ V : countableBasis ℂ, p ∈ V.val → g V ≠ true}
  have hp : ∀ p ∈ P, ∀ r > 0, ∀ᶠ n in atTop, ¬ (s (φ n)).Stable (ball p r) := by
    intro p h r hr
    obtain ⟨V, hV, hxV, hsub⟩ :=
      (isBasis_countableBasis ℂ).exists_subset_of_mem_open (mem_ball_self hr : p ∈ ball p r)
        isOpen_ball
    filter_upwards [hg ⟨V, hV⟩] with n hn
    intro hst
    exact h.2 ⟨V, hV⟩ hxV (hn.mp fun ψ hψ hs ↦ hst ψ hψ (hs.trans hsub))
  have hc := count_unstable (s := s ∘ φ)
    (Eventually.of_forall fun n ↦ hi (φ n)).frequently hp
  refine ⟨φ, hφ, P, fun _ h ↦ h.1, hc.1, hc.2, ?_, hp⟩
  intro p h
  by_cases hy : p ∈ Y
  · have he : ∃ V : countableBasis ℂ, p ∈ V.val ∧ g V = true := by
      by_contra! hne
      exact h.2 ⟨hy, hne⟩
    obtain ⟨V, hv, htrue⟩ := he
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_of_mem_countableBasis V.property) p hv
    refine ⟨r, hr, ?_⟩
    filter_upwards [hg V] with n hn
    exact fun ψ hψ hs ↦ hn.mpr htrue ψ hψ (hs.trans hsub)
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
      (isClosed_sphere.isOpen_compl : IsOpen Yᶜ) p hy
    exact ⟨r, hr, Eventually.of_forall fun n ↦
      (s (φ n)).stable_off_boundary (disjoint_left.mpr fun _ hx ↦ hsub hx)⟩

end GeometricAnalysis.NegativeLiouville
end
