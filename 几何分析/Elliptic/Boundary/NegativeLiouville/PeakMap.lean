module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.SingleBubble

set_option doc.verso true

/-!
# 近似极大点处的共形放大
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {y : ℕ → ℂ} {p : ℂ}

@[expose] def peakParam (s : ℕ → Solution) (y : ℕ → ℂ) (n : ℕ) :=
  zoomParam (y n) (peakScale s y n)

/-- **边界峰放大的局部上界与位置**　若 $`y_n` 是趋于 $`p` 的边界近似极大点，
记 $`a_n=-(1-\ell_n)y_n,\ell_n=e^{-u_n(y_n)/2}`。则对每个 $`r>0`，充分大的 $`n`
均有 $`a_n\in D` 且对每个 $`z\in X\setminus B_r(-p)`，有
$`|m_{a_n}(z)-y_n|\le4\ell_n/r` 和
$`u_n^{a_n}(z)\le1+2(\log8+\log(1+(4/r)^2))`。 -/
theorem BoundaryPeak.map_bound (hy : BoundaryPeak s p y) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ‖peakParam s y n‖ < 1 ∧ ∀ z ∈ X, r ≤ dist z (-p) →
      dist (mob (peakParam s y n) z) (y n) ≤ 4/r * peakScale s y n ∧
      pulled (s n) (peakParam s y n) z ≤ 1 + 2*(log 8 + log (1+(4/r)^2)) := by
  obtain ⟨hb,ht,hl,hu⟩ := hy
  filter_upwards [Metric.tendsto_nhds.mp ht (r/4) (by positivity),
    hl.eventually_lt_const (show 0 < r/4 by positivity),hl.eventually_le_const zero_lt_one,
    hu (4/r) 1 (by positivity) zero_lt_one] with n hn hs hh hv
  have hp : 0 < peakScale s y n := exp_pos _
  refine ⟨(zoomParam_norm (hb n) hp hh).2,?_⟩
  intro z hz hzr
  have hd := zoom_near (hb n) hz hr hn hp hh hs hzr
  refine ⟨hd,?_⟩
  have h₁ := (abs_le.mp (zoom_log (hb n) hz hp hh)).2
  have h₂ := hv _ (mob_X (zoomParam_norm (hb n) hp hh).2 hz) hd
  have h₃ := log_le_log (show 0 < 1+(dist (mob (peakParam s y n) z) (y n) /
      peakScale s y n)^2 by positivity)
    (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr hd) 2))
  have h₄ : log (peakScale s y n) = -(s n).u (y n)/2 := log_exp _
  unfold peakParam at h₃
  unfold pulled peakParam
  linarith only [h₁,h₂,h₃,h₄]

/-- **放大映射在去点闭盘上的收敛**　若 $`y_n` 是趋于 $`p` 的边界近似极大点，
则对所有 $`z\in X\setminus\{-p\}` 有 $`m_{a_n}(z)\to p`。 -/
theorem BoundaryPeak.mob_tendsto (hy : BoundaryPeak s p y) {z : ℂ}
    (hz : z ∈ X) (hne : z ≠ -p) :
    Tendsto (fun n ↦ mob (peakParam s y n) z) atTop (𝓝 p) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun n ↦ 4 / dist z (-p) * peakScale s y n + dist (y n) p) ?_
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  · simpa using (hy.2.2.1.const_mul (4/dist z (-p))).add
      (tendsto_iff_dist_tendsto_zero.mp hy.2.1)
  filter_upwards [hy.map_bound (dist_pos.mpr hne)] with n hn
  exact (dist_triangle _ (y n) _).trans (add_le_add (hn.2 z hz le_rfl).1 le_rfl)

/-- **变动点上的系数收敛**　设 $`F_n,F:W\subset\mathbb C\to\mathbb R`，$`F_n\to F`
一致，$`F` 连续。若 $`p\in W,z_n\to p`，充分大的 $`n` 均有 $`z_n\in W`，
则 $`F_n(z_n)\to F(p)`。 -/
theorem moving_coefficient {W : Set ℂ} {F : ℕ → Scalar} {f : Scalar} {z : ℕ → ℂ}
    (hp : p ∈ W) (hf : ContinuousOn f W) (ht : TendstoUniformlyOn F f atTop W)
    (hz : Tendsto z atTop (𝓝 p)) (hm : ∀ᶠ n in atTop, z n ∈ W) :
    Tendsto (fun n ↦ F n (z n)) atTop (𝓝 (f p)) := by
  have h := (hf p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz,hm⟩)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos hε),hm,
    Metric.tendsto_nhds.mp h _ (half_pos hε)] with n hn hzn hfn
  refine (dist_triangle _ (f (z n)) _).trans_lt ?_
  rw [dist_comm (F n (z n))]
  exact (add_lt_add (hn _ hzn) hfn).trans_eq (add_halves _)

/-- **去点测试函数的加权积分极限**　设有限测度 $`\mu` 几乎处处落在
$`W\subset X`，测试函数 $`\psi` 满足 $`-p\notin\operatorname{supp}\psi`（闭支集）。
若 $`F_n:W\to\mathbb R` 最终可积，逐点收敛到 $`f` 于 $`W\setminus\{-p\}`，
且对每个 $`r>0`，在 $`W\setminus B_r(-p)` 上最终一致有界，则
$`\int F_n\psi^2\,d\mu\to\int f\psi^2\,d\mu`。 -/
theorem test_integral_limit {μ : Measure ℂ} [IsFiniteMeasure μ] {W : Set ℂ}
    {F : ℕ → Scalar} {f ψ : Scalar} (hm : ∀ᵐ x ∂μ, x ∈ W) (hW : W ⊆ X)
    (hψ : Test ψ) (hp : -p ∉ tsupport ψ)
    (hi : ∀ᶠ n in atTop, Integrable (F n) μ)
    (ht : ∀ x ∈ W, x ≠ -p → Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hb : ∀ r : ℝ, 0 < r → ∃ B : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ W, r ≤ dist x (-p) → |F n x| ≤ B) :
    Tendsto (fun n ↦ ∫ x, F n x * ψ x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x * ψ x ^ 2 ∂μ)) := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (isClosed_tsupport ψ).isOpen_compl (-p) hp
  obtain ⟨B,hB⟩ := hb r hr
  obtain ⟨A,hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hψ.cont
  have hX : ∀ᵐ x ∂μ, x ∈ X := hm.mono fun _ hx ↦ hW hx
  have hψi : Integrable (fun x ↦ ψ x ^ 2) μ := by
    have h : IntegrableOn (fun x ↦ ψ x ^ 2) X μ :=
      (hψ.cont.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hX] at h
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |B| * A^2)
    (hi.mono fun n hn ↦ hn.aestronglyMeasurable.mul hψi.aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [hB] with n hn
    filter_upwards [hm] with x hx
    rcases lt_or_ge (dist x (-p)) r with h | h
    · rw [image_eq_zero_of_notMem_tsupport (hs (mem_ball.mpr h)),sq,zero_mul,mul_zero,norm_zero]
      positivity
    rw [norm_mul,norm_pow,Real.norm_eq_abs]
    exact mul_le_mul ((hn _ hx h).trans (le_abs_self _))
      (pow_le_pow_left₀ (norm_nonneg _) (hA x (hW hx)) 2) (sq_nonneg _) (abs_nonneg _)
  filter_upwards [hm] with x hx
  by_cases h : x = -p
  · subst x
    simp [image_eq_zero_of_notMem_tsupport hp]
  exact (ht x hx h).mul_const _


end GeometricAnalysis.NegativeLiouville
end
