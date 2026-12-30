module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.NeumannCut

set_option doc.verso true

/-!
# 超临界爆破点附近的曲率比较与 Neumann 截断
-/

public noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ}

/-- **在超临界边界爆破点附近保持严格曲率比较的平方截断**

设圆盘弱解列 $`s_n=(K_n,h_n,u_n)` 的系数分别在闭盘 $`X` 与圆周 $`Y` 上
$`C^1` 收敛到 $`K<0,h>0`，且 $`p\in S_1(s,K,h)`。则存在 $`a,B,H,r>0`
及 $`\chi,\eta\in C^2(\mathbb C,\mathbb R)`，满足 $`B<aH`，$`\eta=\chi^2`，
$`0\le\eta\le 1` 于 $`X`，$`\partial_\nu\eta=0` 于 $`Y`，
$`\eta=1` 于 $`X\cap\overline B_r(p)`，$`\eta=0` 于 $`X\setminus B_{4r}(p)`。对充分大的 $`n`，
$`a^2\le |K_n|\le B` 于 $`X\cap B_{4r}(p)`，
$`H\le h_n` 于 $`Y\cap\{\eta\ne 0\}`。 -/
theorem Converges.supercritical_cut (cv : Converges s K h) (hp : p ∈ S₁ s K h) :
    ∃ (a B H r : ℝ) (χ η : Scalar), 0 < a ∧ 0 < B ∧ 0 < H ∧ B < a*H ∧ 0 < r ∧
      ContDiff ℝ 2 χ ∧ ContDiff ℝ 2 η ∧ η = (fun x ↦ χ x ^ 2) ∧
      (∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ Y, fderiv ℝ η x x = 0) ∧
      (∀ x ∈ X, dist x p ≤ r → η x = 1) ∧ (∀ x ∈ X, 4*r ≤ dist x p → η x = 0) ∧ ∀ᶠ n in atTop,
        (∀ x ∈ X, dist x p < 4*r → a^2 ≤ |(s n).K x| ∧ |(s n).K x| ≤ B) ∧
        (∀ x ∈ Y, η x ≠ 0 → H ≤ (s n).h x) := by
  have hX := hp.1.1
  have hY := hp.2.1
  have hneg := cv.neg p hX
  have hk := abs_pos.mpr hneg.ne
  have hs := sqrt_pos.mpr hk
  have hstrict : √|K p| < h p := by simpa using (lt_div_iff₀ hs).mp hp.2.2
  obtain ⟨H,hH₁,hH₂⟩ := exists_between hstrict
  have hH := hs.trans hH₁
  have hnear : |K p| / H < √|K p| := by
    rw [div_lt_iff₀ hH]
    exact (sq_sqrt hk.le).symm.trans_lt (by rw [sq]; exact mul_lt_mul_of_pos_left hH₁ hs)
  obtain ⟨a,ha₁,ha₂⟩ := exists_between hnear
  have ha := (div_pos hk hH).trans ha₁
  have hal : a^2 < |K p| := ((sq_lt_sq₀ ha.le hs.le).mpr ha₂).trans_eq (sq_sqrt hk.le)
  obtain ⟨B,hB₁,hB₂⟩ := exists_between ((div_lt_iff₀ hH).mp ha₁)
  have hB := hk.trans hB₁
  let ε := min (|K p| - a^2) (B - |K p|) / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr hal) (sub_pos.mpr hB₁))
  have hδ := half_pos (sub_pos.mpr hH₂)
  obtain ⟨r,hr,hKr⟩ := Metric.continuousWithinAt_iff.mp (cv.regK.continuousOn p hX) _ hε
  obtain ⟨d,hd,hhd⟩ := Metric.continuousWithinAt_iff.mp (cv.conth p hY) _ hδ
  have hrd := lt_min hr hd
  obtain ⟨χ,η,hχ,hη,he,hb,hn,_,hz,ho⟩ := neumann_cut hY hrd
  refine ⟨a,B,H,min r d/4,χ,η,ha,hB,hH,hB₂,by positivity,hχ,hη,he,?_,hn,ho,?_,?_⟩
  · intro x hx
    rw [he]
    exact ⟨sq_nonneg _, pow_le_one₀ (hb x hx).1 (hb x hx).2⟩
  · simpa only [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hz
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp cv.K0 _ hε,
    Metric.tendstoUniformlyOn_iff.mp cv.h0 _ hδ] with n hKn hhn
  constructor
  · intro x hx hm
    rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at hm
    have hd' := lt_min_iff.mp hm
    have h₁ := hKr hx hd'.1
    have h₂ := hKn x hx
    have h₃ : 2 * ε ≤ |K p| - a^2 := by
      unfold ε
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact min_le_left _ _
    have h₄ : 2 * ε ≤ B - |K p| := by
      unfold ε
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact min_le_right _ _
    rw [Real.dist_eq, abs_lt] at h₁ h₂
    rw [abs_of_neg hneg] at h₃ h₄
    refine ⟨le_trans ?_ (neg_le_abs _), abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith
  intro x hx hm
  have hd' := lt_min_iff.mp (lt_of_not_ge fun h ↦ hm (hz x (sphere_subset_closedBall hx) h))
  have h₁ := hhd hx hd'.2
  have h₂ := hhn x hx
  rw [Real.dist_eq, abs_lt] at h₁ h₂
  linarith only [h₁,h₂]

end GeometricAnalysis.NegativeLiouville
end
