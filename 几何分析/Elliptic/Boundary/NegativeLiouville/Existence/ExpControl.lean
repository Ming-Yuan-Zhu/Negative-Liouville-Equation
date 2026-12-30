module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PeakHolder
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWWeighted
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWGeneralPath
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWPeak

set_option doc.verso true

/-!
# 放大后指数密度的全盘一致控制
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h v : Scalar} {p : ℂ} {y : ℕ → ℂ}

/-- **有上界的指数函数的距离估计**　若实数 $`x,y\le b`，则
$`|e^x-e^y|\le e^b|x-y|`。 -/
theorem exp_dist_upper {x y b : ℝ} (hx : x ≤ b) (hy : y ≤ b) :
    dist (exp x) (exp y) ≤ exp b * dist x y := by
  have h (t z : ℝ) (ht : t ≤ b) : exp t - exp z ≤ exp b * |t-z| := by
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (z-t)) (exp_pos t).le
    rw [← exp_add,add_sub_cancel] at h₁
    calc
      _ ≤ exp t * |t-z| := by
        linarith [mul_le_mul_of_nonneg_left (le_abs_self (t-z)) (exp_pos t).le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht) (abs_nonneg _)
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  exact ⟨by rw [abs_sub_comm]; linarith [h y x hy],h x y hx⟩

/-- **上有界函数列取指数保持一致收敛**　若 $`u_n\to u` 于闭盘一致，
且充分大的 $`n` 在闭盘上有 $`u_n\le b`，则 $`e^{u_n}\to e^u` 于闭盘一致。 -/
theorem exp_uniform_upper {u : ℕ → Scalar} {V : Scalar} {b : ℝ}
    (hu : TendstoUniformlyOn u V atTop X) (hb : ∀ᶠ n in atTop, ∀ z ∈ X, u n z ≤ b) :
    TendstoUniformlyOn (fun n z ↦ exp (u n z)) (fun z ↦ exp (V z)) atTop X := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hb,Metric.tendstoUniformlyOn_iff.mp hu (ε / exp b) (by positivity)] with n hn h
  intro z hz
  have hv := le_of_tendsto (hu.tendsto_at hz) (hb.mono fun _ h ↦ h z hz)
  exact (exp_dist_upper hv (hn z hz)).trans_lt
    ((lt_div_iff₀' (exp_pos b)).mp (h z hz))

/-- **峰拉回的面积与弧长密度**　设弱解列的系数 $`C^1` 收敛到 $`K<0,h>0`，
$`p\in S_1`，边界峰的拉回 $`v_n` 有去点峰极限
$`v`。则存在 $`V\in C(X)` 在 $`X\setminus\{-p\}` 等于 $`v`，
$`e^{v_n}\to e^V,e^{v_n/2}\to e^{V/2}` 在闭盘上一致，且对某个 $`C>0`，
$`e^{V/2}` 和充分大的 $`n` 的 $`e^{v_n/2}` 的 $`1/2` 阶 Hölder 半范数不超过 $`C`。 -/
theorem PeakLimit.exp_uniform (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    (hp : p ∈ S₁ s K h) :
    let u := fun n ↦ pulled (s n) (peakParam s y n)
    ∃ (V : Scalar) (C : ℝ), 0 < C ∧ EqOn V v (X \ {-p}) ∧ ContinuousOn V X ∧
      TendstoUniformlyOn (fun n z ↦ exp (u n z)) (fun z ↦ exp (V z)) atTop X ∧
      TendstoUniformlyOn (fun n z ↦ exp (u n z / 2)) (fun z ↦ exp (V z / 2)) atTop X ∧
      (∀ x ∈ X, ∀ z ∈ X, dist (exp (V x/2)) (exp (V z/2)) ≤ C*√(dist x z)) ∧
      ∀ᶠ n in atTop, ∀ x ∈ X, ∀ z ∈ X,
        dist (exp (u n x/2)) (exp (u n z/2)) ≤ C*√(dist x z) := by
  intro u
  obtain ⟨b,hb⟩ := hl.pulled_upper cv hp
  obtain ⟨D,hD,hmod⟩ := hl.pulled_holder cv hp
  obtain ⟨V,L,hL,he,hc,hv,ht⟩ := hl.full_uniform cv hp
  let C := exp (b/2) * max D L
  have h (x z : ℝ) (hx : x ≤ b) (hz : z ≤ b) {r : ℝ}
      (h : dist x z ≤ max D L*r) :
      dist (exp (x/2)) (exp (z/2)) ≤ C*r := by
    refine (exp_dist_upper (b := b/2) (by linarith) (by linarith)).trans ?_
    unfold C
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (zero_lt_two : (0:ℝ)<2),← Real.dist_eq]
    exact (div_le_self dist_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans h
  refine ⟨V,C,by unfold C; positivity,he,hc,exp_uniform_upper ht hb,?_,?_,?_⟩
  · apply exp_uniform_upper (b := b/2) _ (hb.mono fun _ hn _ hz ↦
      div_le_div_of_nonneg_right (hn _ hz) zero_le_two)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn
    intro z hz
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (zero_lt_two : (0:ℝ)<2),← Real.dist_eq]
    exact (div_le_self dist_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans_lt (hn z hz)
  · have hm (x : ℂ) (hx : x ∈ X) := le_of_tendsto (ht.tendsto_at hx)
      (hb.mono fun _ hh ↦ hh x hx)
    exact fun x hx z hz ↦ h _ _ (hm _ hx) (hm _ hz)
      ((hv x hx z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)))
  filter_upwards [hb,hmod] with n hn hm
  exact fun x hx z hz ↦ h _ _ (hn _ hx) (hn _ hz)
    ((hm x hx z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)))

end GeometricAnalysis.NegativeLiouville
end

