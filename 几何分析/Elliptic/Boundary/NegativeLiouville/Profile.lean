module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Mobius

set_option doc.verso true

/-!
# 圆盘拉回与去点收敛
-/

public noncomputable section
open Real Filter Metric Set
open scoped Topology Gradient

namespace GeometricAnalysis.NegativeLiouville

/-- **圆盘共形因子的拉回**　设 $`s=(K,h,u)` 为圆盘弱解，$`a,x\in\mathbb C`。
记 $`T_a(x)=(x-a)/(1-\bar a x)`，$`J_a(x)=(1-|a|^2)/|1-\bar a x|^2`，
定义 $`u^a(x)=u(T_a(x))+2\log J_a(x)`。 -/
@[expose] def pulled (s : Solution) (a x : ℂ) := s.u (mob a x) + 2 * log (jac a x)

/-- **拉回函数在例外点外的统一上界**

设 $`s_n=(K_n,h_n,u_n)` 为圆盘弱解列，$`a_n,q\in\mathbb C`，
$`v:\mathbb C\to\mathbb R` 在 $`X=\overline D` 各点附近为 $`C^1`。
若对每个 $`r>0`，$`u_n^{a_n}\to v` 和 $`\nabla u_n^{a_n}\to\nabla v`
均在 $`X\setminus B_r(q)` 上一致成立，则存在 $`b>0`，使得对每个 $`r>0`，
当 $`n` 充分大时，对所有 $`x\in X` 满足 $`|x-q|\ge r`，有
$`u_n^{a_n}(x)\le b` 且 $`|\nabla u_n^{a_n}(x)|\le b`。 -/
theorem pulled_bounds {s : ℕ → Solution} {a : ℕ → ℂ} {q : ℂ} {v : Scalar}
    (hv : Test v)
    (h0 : ∀ r : ℝ, 0 < r →
      TendstoUniformlyOn (fun n => pulled (s n) (a n)) v atTop (X \ ball q r))
    (h1 : ∀ r : ℝ, 0 < r →
      TendstoUniformlyOn (fun n => ∇ (pulled (s n) (a n))) (∇ v) atTop (X \ ball q r)) :
    ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ x ∈ X, r ≤ dist x q →
      pulled (s n) (a n) x ≤ b ∧ ‖∇ (pulled (s n) (a n)) x‖ ≤ b := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hv.cont
  obtain ⟨B, hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hv.grad
  refine ⟨max 0 (max A B) + 1, by linarith [le_max_left (0 : ℝ) (max A B)], ?_⟩
  intro r hr
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h0 r hr) 1 zero_lt_one,
    Metric.tendstoUniformlyOn_iff.mp (h1 r hr) 1 zero_lt_one] with n hn0 hn1
  intro x hx hd
  have hmem : x ∈ X \ ball q r := ⟨hx, fun h => hd.not_gt (mem_ball.mp h)⟩
  have hval := norm_le_norm_add_const_of_dist_le
    ((dist_comm _ _).le.trans (hn0 x hmem).le)
  have hgrad := norm_le_norm_add_const_of_dist_le
    ((dist_comm _ _).le.trans (hn1 x hmem).le)
  exact ⟨(le_norm_self _).trans (hval.trans (add_le_add
    (((hA _ hx).trans (le_max_left _ _)).trans (le_max_right _ _)) le_rfl)),
    hgrad.trans (add_le_add
      (((hB _ hx).trans (le_max_right _ _)).trans (le_max_right _ _)) le_rfl)⟩

/-- **径向盘泡的正则性**

设 $`k>0`，$`0<\lambda<1`。函数
$`z\mapsto 2\log\bigl(2\lambda/(\sqrt{k}(1-\lambda^2|z|^2))\bigr)`
在 $`X` 的每一点附近为 $`C^1`。 -/
theorem radial_profile_test {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (hl' : l < 1) :
    Test (fun z => 2 * log (2 * l / √k / (1 - l ^ 2 * ‖z‖ ^ 2))) := by
  intro z hz
  have hn := mem_closedBall_zero_iff.mp hz
  have hs : 0 < 1 - l ^ 2 * ‖z‖ ^ 2 := sub_pos.mpr
    ((mul_le_of_le_one_right (sq_nonneg l) (pow_le_one₀ (norm_nonneg _) hn)).trans_lt
      (by nlinarith))
  have hd : ContDiffAt ℝ 1 (fun w : ℂ => 1 - l ^ 2 * ‖w‖ ^ 2) z :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ))
  have hp : 0 < 2 * l / √k / (1 - l ^ 2 * ‖z‖ ^ 2) :=
    div_pos (div_pos (by positivity) (sqrt_pos.mpr hk)) hs
  exact contDiffAt_const.mul ((contDiffAt_const.div hd hs.ne').log hp.ne')

end GeometricAnalysis.NegativeLiouville
end
