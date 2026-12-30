module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Barrier
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Coefficients
import «几何分析».Elliptic.Boundary.NegativeLiouville.CriticalDisk

set_option doc.verso true

/-!
# 负曲率圆盘的爆破点定位
-/

public noncomputable section
open Metric Filter MeasureTheory Set Real InnerProductSpace
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

/-- **临界比值以下的偏心圆盘**

若 $`p\in X,\ \delta>0,\ 0\le a<v`，则存在 $`A>0,b\in\mathbb R,z\in\mathbb C`，
满足 $`4Ab=v^2,\ A|p-z|^2<b`。对每个 $`A|x-z|^2<b` 的点均有
$`|x-p|<\delta`，对每个 $`x\in Y` 均有 $`a\le 2A\langle x-z,x\rangle`。 -/
theorem shifted_disk {p : ℂ} {a v δ : ℝ} (hp : p ∈ X) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hav : a < v) :
    ∃ (A b : ℝ) (z : ℂ), 0 < A ∧ 4 * A * b = v ^ 2 ∧ A * ‖p-z‖ ^ 2 < b ∧
      (∀ x : ℂ, A * ‖x-z‖ ^ 2 < b → dist x p < δ) ∧
      (∀ x ∈ Y, a ≤ 2 * A * inner ℝ (x-z) x) := by
  have hv := ha.trans_lt hav
  let d := min δ 1 / (4 * v)
  have hd : 0 < d := by unfold d; positivity
  have h1 : v * d = min δ 1 / 4 := by unfold d; field_simp
  have h2 : a * d < v * d := mul_lt_mul_of_pos_right hav hd
  have h3 : a * d ≤ 1 := by linarith [min_le_right δ 1]
  let A := (2 * d)⁻¹
  let z := (1 - a * d) • p
  have hA : 0 < A := by unfold A; positivity
  have hn := mem_closedBall_zero_iff.mp hp
  have hz : ‖z‖ ≤ 1 - a * d := by
    rw [show z = (1 - a * d) • p from rfl, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h3)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr h3) hn
  have hdist : ‖p - z‖ < v * d := by
    rw [show p - z = (a * d) • p by unfold z; rw [sub_smul, one_smul, sub_sub_cancel],
      norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hn).trans_lt h2
  refine ⟨A,A * (v * d) ^ 2,z,hA,?_,?_,?_,?_⟩
  · unfold A
    field_simp
    ring
  · exact mul_lt_mul_of_pos_left
      ((sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hdist) hA
  · intro x hx
    have h := (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ v * d)).mp
      (lt_of_mul_lt_mul_left hx hA.le)
    refine (dist_triangle x z p).trans_lt ?_
    rw [dist_eq_norm,dist_eq_norm,norm_sub_rev z p]
    linarith [min_le_left δ 1]
  · intro x hx
    have hx' := mem_sphere_zero_iff_norm.mp hx
    have hi := real_inner_le_norm z x
    rw [hx',mul_one] at hi
    rw [inner_sub_left, real_inner_self_eq_norm_sq,hx']
    have hh : a * d ≤ 1 ^ 2 - inner ℝ z x := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
    unfold A
    field_simp
    linarith

/-- **爆破点不满足一致反指数下界**

若 $`p\in S(s)`，$`A,b\in\mathbb R,z\in\mathbb C` 且 $`A|p-z|^2<b`，
则不可能对充分大的 $`n` 及所有 $`x\in X` 有
$`b\le e^{-u_n(x)/2}+A|x-z|^2`。 -/
theorem no_gauge_at_blowup {s : ℕ → Solution} {p z : ℂ} {A b : ℝ}
    (hp : p ∈ S s) (hb : A * ‖p-z‖ ^ 2 < b) :
    ¬ ∀ᶠ n in atTop, ∀ x ∈ X, b ≤ gauge (s n) A z x := by
  obtain ⟨_,x,hx,hxp,hhigh⟩ := hp
  have hl : Tendsto (fun n ↦ exp (-(s n).u (x n)/2)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hhigh).atBot_div_const
      (by norm_num : (0 : ℝ) < 2))
  have ht : Tendsto (fun n ↦ gauge (s n) A z (x n)) atTop (𝓝 (A * ‖p-z‖ ^ 2)) := by
    simpa only [gauge, zero_add] using hl.add ((((hxp.sub_const z).norm).pow 2).const_mul A)
  intro h
  exact hb.not_ge (ge_of_tendsto ht (h.mono fun n hn ↦ hn _ (hx n)))

variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ}

/-- **局部边界曲率上界对爆破位置的限制**

设圆盘解列的系数在闭盘和圆周分别 $`C^1` 收敛到 $`K<0,h>0`，且
$`p\in S(s)`，$`a\ge0,\ r>0`。若对充分大的 $`n`，在
$`Y\cap B_r(p)` 上有 $`h_n\le a`，则 $`\sqrt{|K(p)|}\le a`。 -/
theorem sqrt_le_of_local_line_bound (cv : Converges s K h) (hp : p ∈ S s)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hh : ∀ᶠ n in atTop, ∀ x ∈ Y, dist x p < r → (s n).h x ≤ a) :
    √|K p| ≤ a := by
  by_contra! hlt
  obtain ⟨v,hav,hv⟩ := exists_between hlt
  have hk : v ^ 2 < |K p| :=
    ((sq_lt_sq₀ (ha.trans hav.le) (sqrt_nonneg _)).mpr hv).trans_eq (sq_sqrt (abs_nonneg _))
  rw [abs_of_neg (cv.neg p hp.1)] at hk
  let ε := (-K p - v ^ 2) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hk)
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousWithinAt_iff.mp (cv.regK.continuousOn p hp.1) _ hε
  obtain ⟨A,b,z,hA,he,hb,hd,hi⟩ := shifted_disk hp.1 (lt_min hr hδ) ha hav
  refine no_gauge_at_blowup hp hb ?_
  filter_upwards [hh, Metric.tendstoUniformlyOn_iff.mp cv.K0 ε hε] with n hhn hkn
  refine gauge_lower (s n) hA ?_ ?_
  · intro x hx hx'
    have h1 := hclose hx (lt_min_iff.mp (hd x hx')).2
    have h2 := hkn x hx
    rw [Real.dist_eq, abs_lt] at h1 h2
    unfold ε at h1 h2
    rw [he]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs ((s n).K x))
  · exact fun x hx hx' ↦ (hhn x hx (lt_min_iff.mp (hd x hx')).1).trans (hi x hx)

/-- **圆盘负曲率方程的爆破位置**

若圆盘弱解列的系数在闭盘和圆周分别 $`C^1` 收敛到 $`K<0,h>0`，则每个
$`p\in S(s)` 均满足 $`p\in\partial D` 且 $`h(p)/\sqrt{|K(p)|}\ge1`。 -/
theorem blowup_location (cv : Converges s K h) (hp : p ∈ S s) :
    p ∈ Y ∧ 1 ≤ ratio K h p := by
  have hk := sqrt_pos.mpr (abs_pos.mpr (cv.neg p hp.1).ne)
  have hy : p ∈ Y := by
    by_contra hny
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isClosed_sphere.isOpen_compl p hny
    have he := sqrt_le_of_local_line_bound cv hp (le_refl 0) hr
      (Eventually.of_forall fun _ x hx hd ↦ (hball (mem_ball.mpr hd) hx).elim)
    exact hk.not_ge he
  refine ⟨hy,?_⟩
  rw [ratio, le_div_iff₀ hk, one_mul]
  by_contra! hh
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  have hε := half_pos (sub_pos.mpr ha)
  obtain ⟨r,hr,hclose⟩ := Metric.continuousWithinAt_iff.mp (cv.conth p hy) _ hε
  refine ha'.not_ge (sqrt_le_of_local_line_bound cv hp
    ((cv.pos p hy).trans ha).le hr ?_)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp cv.h0 _ hε] with n hn
  intro x hx hxp
  have h1 := hclose hx hxp
  have h2 := hn x hx
  rw [Real.dist_eq,abs_lt] at h1 h2
  linarith

/-- **同一列爆破集的二类分解**

若圆盘弱解列的系数在闭盘和圆周分别 $`C^1` 收敛到 $`K<0,h>0`，则
$`S(s)=S_0(s;K,h)\cup S_1(s;K,h)`。 -/
theorem blowup_split (cv : Converges s K h) : S s = S₀ s K h ∪ S₁ s K h := by
  refine Subset.antisymm (fun p hp ↦ ?_) (union_subset inter_subset_left inter_subset_left)
  obtain ⟨hy,hr⟩ := blowup_location cv hp
  rcases hr.eq_or_lt with he | he
  · exact Or.inl ⟨hp,hy,he.symm⟩
  · exact Or.inr ⟨hp,hy,he⟩

/-- **有界面积时的严格爆破位置**

若圆盘弱解列的系数在闭盘和圆周分别 $`C^1` 收敛到 $`K<0,h>0`，且
$`\sup_n\int_D e^{u_n}<\infty`，则 $`S(s)=S_1(s;K,h)`。 -/
theorem blowup_eq_supercritical (cv : Converges s K h)
    (hb : BddAbove (range fun n ↦ (s n).volumeOn X)) : S s = S₁ s K h := by
  exact (blowup_split cv).trans (by rw [S₀_empty_of_bounded cv hb, empty_union])

end GeometricAnalysis.NegativeLiouville
end
