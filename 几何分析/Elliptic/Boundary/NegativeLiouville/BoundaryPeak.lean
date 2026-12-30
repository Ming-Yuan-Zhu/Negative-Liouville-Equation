module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Barrier
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Coefficients
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Selection

set_option doc.verso true

/-!
# 同一爆破序列上的边界峰
-/

public noncomputable section
open Metric Filter Set Real
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

/-- **自然尺度内的边界高点**　设 $`s=(K,h,u)` 为圆盘弱解，$`c>0`，
$`|K|\ge c` 于 $`X=\overline D`。对每个 $`z\in X`，存在 $`y\in\partial D` 满足
$`u(z)\le u(y)` 且 $`|y-z|\le\sqrt{8/c}\,e^{-u(z)/2}`。 -/
theorem boundary_near_level (s : Solution) {c : ℝ} (hc : 0 < c)
    (hk : ∀ x ∈ X, c ≤ |s.K x|) {z : ℂ} (hz : z ∈ X) :
    ∃ y ∈ Y, s.u z ≤ s.u y ∧ dist y z ≤ √(8/c) * exp (-s.u z / 2) := by
  let l := exp (-s.u z / 2)
  let A := c / (8 * l)
  have hl : 0 < l := exp_pos _
  have hA : 0 < A := by unfold A; positivity
  have hcont : ContinuousOn (gauge s A z) Y :=
    (s.reg.trace.neg.div_const 2).rexp.add (continuousOn_const.mul
      ((continuousOn_id.sub (continuousOn_const (c := z))).norm.pow 2))
  obtain ⟨y,hy,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn ⟨1, by simp⟩ hcont
  let b := min (gauge s A z y) (3*l/2)
  have hK : 4 * A * b < c := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
    unfold A
    field_simp
    linarith
  have ht : b ≤ gauge s A z z :=
    gauge_lower_on_sublevel s hA (fun x hx _ ↦ hK.trans_le (hk x hx))
      (fun x hx he ↦ (he.not_ge ((min_le_left _ _).trans (hmin hx))).elim) z hz
  have hle : b ≤ l := by simpa [gauge,l] using ht
  have he : exp (-s.u y / 2) + A * ‖y-z‖ ^ 2 ≤ l :=
    (min_le_iff.mp hle).resolve_right (by linarith)
  refine ⟨y,hy,?_,?_⟩
  · have hu := exp_le_exp.mp ((le_add_of_nonneg_right
      (mul_nonneg hA.le (sq_nonneg _))).trans he)
    change -s.u y / 2 ≤ -s.u z / 2 at hu
    linarith
  · have hd := (le_add_of_nonneg_left (exp_pos _).le).trans he
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      sq_sqrt (by positivity)]
    change ‖y-z‖ ^ 2 ≤ 8 / c * l ^ 2
    unfold A at hd
    field_simp at hd ⊢
    linarith

variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ}

/-- **同一爆破列上选取边界近似峰**　设圆盘弱解列的系数在闭盘和圆周分别
$`C^1` 收敛到 $`K<0,h>0`，且 $`p\in S(s)`。存在 $`y_n\in\partial D`，
$`R_n>0` 和 $`a_n\in\mathbb R`，使 $`y_n\to p`，$`u_n(y_n)\to+\infty`，
$`\lambda_n=e^{-u_n(y_n)/2}\to0`，$`R_n\to+\infty`，$`a_n\to0`，
且对充分大的 $`n`，在 $`X\cap\overline B_{R_n\lambda_n}(y_n)` 上有
$`u_n\le u_n(y_n)+a_n`。 -/
theorem select_boundary_peak_sharp (cv : Converges s K h) (hp : p ∈ S s) :
    ∃ y : ℕ → ℂ, ∃ R a : ℕ → ℝ, (∀ n, y n ∈ Y) ∧ Tendsto y atTop (𝓝 p) ∧
      Tendsto (fun n ↦ (s n).u (y n)) atTop atTop ∧
      Tendsto (fun n ↦ exp (-(s n).u (y n) / 2)) atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ (∀ n, 0 < R n) ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x ∈ X, dist x (y n) ≤ R n * exp (-(s n).u (y n) / 2) →
        (s n).u x ≤ (s n).u (y n) + a n := by
  obtain ⟨z,R,a,hz,hzp,hzt,hl,hR,hpos,ha,hupper⟩ := select_peak_sharp hp
  obtain ⟨c,_,hc,_,hcoeff⟩ := cv.bounds
  let C := √(8/c)
  let l (n : ℕ) := exp (-(s n).u (z n) / 2)
  have hsel (n : ℕ) : ∃ y ∈ Y, (∀ x ∈ X, c ≤ |(s n).K x|) →
      (s n).u (z n) ≤ (s n).u y ∧ dist y (z n) ≤ C * l n := by
    by_cases hk : ∀ x ∈ X, c ≤ |(s n).K x|
    · obtain ⟨y,hy,h⟩ := boundary_near_level (s n) hc hk (hz n)
      exact ⟨y,hy,fun _ ↦ h⟩
    exact ⟨1,by simp [Y],fun h ↦ (hk h).elim⟩
  choose y hy hnear using hsel
  have he : ∀ᶠ n in atTop, (s n).u (z n) ≤ (s n).u (y n) ∧
      dist (y n) (z n) ≤ C * l n :=
    hcoeff.mono fun n hn ↦ hnear n fun x hx ↦ (hn.1 x hx).1
  have hyp : Tendsto y atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (he.mono fun n hn ↦ (dist_triangle _ (z n) _).trans (add_le_add hn.2 le_rfl)) ?_
    simpa [l] using (hl.const_mul C).add (tendsto_iff_dist_tendsto_zero.mp hzp)
  have hyt : Tendsto (fun n ↦ (s n).u (y n)) atTop atTop :=
    tendsto_atTop_mono' atTop (he.mono fun _ hn ↦ hn.1) hzt
  have hR' := hR.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  refine ⟨y,fun n ↦ R n / 2,a,hy,hyp,hyt,tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp hyt).atBot_div_const (by norm_num : (0 : ℝ) < 2)),
    hR',fun n ↦ half_pos (hpos n),ha,?_⟩
  filter_upwards [he,hupper,hR'.eventually_ge_atTop C] with n hn hu hC
  intro x hx hd
  refine (hu x hx ?_).trans (add_le_add_left hn.1 _)
  have hle : exp (-(s n).u (y n) / 2) ≤ l n :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hn.1) (by norm_num))
  refine (dist_triangle x (y n) (z n)).trans ?_
  calc
    _ ≤ R n / 2 * l n + R n / 2 * l n :=
      add_le_add (hd.trans (mul_le_mul_of_nonneg_left hle (half_pos (hpos n)).le))
        (hn.2.trans (mul_le_mul_of_nonneg_right hC (exp_pos _).le))
    _ = _ := by rw [← add_mul,add_halves]

/-- **同一爆破列的边界实现**　设圆盘弱解列的系数在闭盘和圆周分别
$`C^1` 收敛到 $`K<0,h>0`。若 $`p\in S(s)`，则存在 $`y_n\in\partial D`
使得 $`y_n\to p` 且 $`u_n(y_n)\to+\infty`。 -/
theorem boundary_peak (cv : Converges s K h) (hp : p ∈ S s) :
    ∃ y : ℕ → ℂ, (∀ n, y n ∈ Y) ∧ Tendsto y atTop (𝓝 p) ∧
      Tendsto (fun n ↦ (s n).u (y n)) atTop atTop := by
  obtain ⟨y,_,_,hy,hyp,hyt,_⟩ := select_boundary_peak_sharp cv hp
  exact ⟨y,hy,hyp,hyt⟩

end GeometricAnalysis.NegativeLiouville
end
