module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakMap
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

set_option doc.verso true

/-!
# 去点闭盘上的对角提取
-/

public noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

/-- **去点闭盘上的渐近等度连续性**　
$`F_n:\mathbb C\to\mathbb R`，$`q\in\mathbb C`。对每个 $`x\in X\setminus\{q\}`
及每个 $`\varepsilon>0`，存在 $`\delta>0`，对充分大的 $`n` 及所有
$`z\in X\cap B_\delta(x)`，均有 $`|F_n(z)-F_n(x)|<\varepsilon`。 -/
@[expose] def EquicontinuousOff (F : ℕ → Scalar) (q : ℂ) : Prop :=
  ∀ x ∈ X, x ≠ q → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n in atTop, ∀ z ∈ X, dist z x < δ → dist (F n z) (F n x) < ε

variable {F : ℕ → Scalar} {q : ℂ}

/-- **各去点紧集的一致估计给出渐近等度连续性**　
设 $`q\in\mathbb C`，$`F_n:\mathbb C\to\mathbb R`。若对所有 $`r,\varepsilon>0`，
存在 $`\delta>0`，使充分大的 $`n` 对任意 $`x,z\in X\setminus B_r(q)`，
$`|z-x|<\delta` 时均有 $`|F_n(z)-F_n(x)|<\varepsilon`，则
$`F_n` 在 $`X\setminus\{q\}` 上渐近等度连续。 -/
theorem EquicontinuousOff.of_uniform
    (he : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ x ∈ X \ ball q r, ∀ z ∈ X \ ball q r,
        dist z x < δ → dist (F n z) (F n x) < ε) :
    EquicontinuousOff F q := by
  intro x hx hne ε hε
  have h : 0 < dist x q := dist_pos.mpr hne
  obtain ⟨δ,hδ,hd⟩ := he _ (half_pos h) ε hε
  refine ⟨min δ (dist x q / 2),lt_min hδ (half_pos h),?_⟩
  filter_upwards [hd] with n hn
  intro z hz hzx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hzx
  refine hn x ⟨hx,fun hy ↦ (half_lt_self h).not_ge (mem_ball.mp hy).le⟩ z ⟨hz,?_⟩ h₁
  intro hy
  rw [dist_comm] at h₂
  linarith [dist_triangle x z q,mem_ball.mp hy]

/-- **去点闭盘上的对角提取**　
设 $`q\in\mathbb C`，$`F_n:\mathbb C\to\mathbb R` 在 $`X\setminus\{q\}` 上渐近等度连续，
且对每个 $`x\in X\setminus\{q\}` 存在 $`B_x\in\mathbb R` 使充分大的 $`n`
满足 $`|F_n(x)|\le B_x`。则存在严格递增的 $`\sigma:\mathbb N\to\mathbb N` 和
$`v:\mathbb C\to\mathbb R`，使 $`v` 在 $`X\setminus\{q\}` 上连续，且对每个
$`r>0`，$`F_{\sigma(n)}\to v` 在 $`X\setminus B_r(q)` 上一致收敛。 -/
theorem EquicontinuousOff.diagonal (he : EquicontinuousOff F q)
    (hb : ∀ x ∈ X, x ≠ q → ∃ B : ℝ, ∀ᶠ n in atTop, |F n x| ≤ B) :
    ∃ (σ : ℕ → ℕ) (v : Scalar), StrictMono σ ∧ ContinuousOn v (X \ {q}) ∧
      ∀ r : ℝ, 0 < r → TendstoUniformlyOn (F ∘ σ) v atTop (X \ ball q r) := by
  let W := X \ {q}
  obtain ⟨L,hL⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hpt (x : ℂ) : ∃ b : ℝ, x ∈ W → Tendsto (fun n ↦ F n x) L (𝓝 b) := by
    by_cases hx : x ∈ W
    · obtain ⟨B,hB⟩ := hb x hx.1 hx.2
      obtain ⟨b,_,h⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds'
        (L.map fun n ↦ F n x) (Ultrafilter.mem_map.mpr (hL (hB.mono fun n hn ↦ abs_le.mp hn)))
      exact ⟨b, fun _ ↦ h⟩
    exact ⟨0, fun h ↦ (hx h).elim⟩
  choose v hv using hpt
  have hc : ContinuousOn v W := by
    intro x hx
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ,hδ,hd⟩ := he x hx.1 hx.2 _ (half_pos hε)
    refine ⟨δ,hδ,fun y hy hxy ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    exact le_of_tendsto ((hv y hy).dist (hv x hx))
      ((hd.filter_mono hL).mono fun n hn ↦ (hn y hy.1 hxy).le)
  have hl : TendstoLocallyUniformlyOn F v L W := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx ↦ ?_
    have hε' : 0 < ε / 3 := by positivity
    obtain ⟨δ,hδ,hd⟩ := he x hx.1 hx.2 _ hε'
    obtain ⟨d,hd',hcont⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) _ hε'
    refine ⟨ball x (min δ d) ∩ W, inter_mem
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (lt_min hδ hd'))) self_mem_nhdsWithin, ?_⟩
    filter_upwards [hd.filter_mono hL,Metric.tendsto_nhds.mp (hv x hx) _ hε'] with n hn ht
    intro y hy
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (mem_ball.mp hy.1)
    have h₃ := dist_triangle (v y) (v x) (F n y)
    have h₄ := dist_triangle (v x) (F n x) (F n y)
    rw [dist_comm (v x) (F n x),dist_comm (F n x) (F n y)] at h₄
    linarith only [h₃,h₄,ht,hn y hy.2.1 h₁,hcont hy.2 h₂]
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiag (k : ℕ) : ∃ n : ℕ, k ≤ n ∧
      ∀ x ∈ X \ ball q (a k), dist (v x) (F n x) < a k := by
    have hak : 0 < a k := by unfold a; positivity
    have hs : X \ ball q (a k) ⊆ W := sdiff_subset_sdiff_right (singleton_subset_iff.mpr
      (mem_ball_self hak))
    have hu := (hl.mono hs).tendstoUniformlyOn ((isCompact_closedBall _ _).diff isOpen_ball)
    exact (((eventually_ge_atTop k).filter_mono hL).and
      (Metric.tendstoUniformlyOn_iff.mp hu _ hak)).exists
  choose u hu hdiag' using hdiag
  obtain ⟨τ,hτ,hσ⟩ := strictMono_subseq_of_id_le hu
  refine ⟨u ∘ τ,v,hσ,hc,fun r hr ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(ha.comp hτ.tendsto_atTop).eventually_lt_const (lt_min hr hε)] with n hn
  intro x hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hn
  exact (hdiag' (τ n) x ⟨hx.1,fun h ↦ hx.2 (ball_subset_ball h₁.le h)⟩).trans h₂

/-- **去除边界点后由单点传播有界性**　
设 $`q\in Y`，$`F_n:\mathbb C\to\mathbb R` 在 $`X\setminus\{q\}` 上渐近等度连续。
若存在 $`x_0\in X\setminus\{q\}`、$`B\in\mathbb R`，对充分大的 $`n` 有
$`|F_n(x_0)|\le B`，则对每个 $`x\in X\setminus\{q\}`，存在 $`B_x\in\mathbb R`，
对充分大的 $`n` 有 $`|F_n(x)|\le B_x`。 -/
theorem EquicontinuousOff.bounded_of_anchor (he : EquicontinuousOff F q) (hq : q ∈ Y)
    {x₀ : ℂ} (hx₀ : x₀ ∈ X) (hne : x₀ ≠ q)
    (h₀ : ∃ B : ℝ, ∀ᶠ n in atTop, |F n x₀| ≤ B) :
    ∀ x ∈ X, x ≠ q → ∃ B : ℝ, ∀ᶠ n in atTop, |F n x| ≤ B := by
  classical
  let W := X \ {q}
  have hW : IsPreconnected W := by
    apply (convex_ball (0 : ℂ) 1).isPreconnected.subset_closure
    · intro x hx
      refine ⟨ball_subset_closedBall hx, ?_⟩
      rintro (rfl : x = q)
      exact (mem_sphere.mp hq).not_lt (mem_ball.mp hx)
    · rw [closure_ball _ one_ne_zero]
      exact sdiff_subset
  let P (x : ℂ) := ∃ B : ℝ, ∀ᶠ n in atTop, |F n x| ≤ B
  let g (x : ℂ) : Bool := decide (P x)
  have ht {x z : ℂ} (h : ∀ᶠ n in atTop, dist (F n z) (F n x) < 1) (hx : P x) : P z := by
    obtain ⟨B,hB⟩ := hx
    refine ⟨1+B, ?_⟩
    filter_upwards [h,hB] with n hn hb
    simpa only [Real.dist_eq,sub_zero] using
      (dist_triangle (F n z) (F n x) 0).trans
        (add_le_add hn.le (show dist (F n x) 0 ≤ B by simpa using hb))
  have hc : ContinuousOn g W := by
    intro x hx
    apply (continuousWithinAt_const (b := g x)).congr_of_eventuallyEq _ rfl
    obtain ⟨δ,hδ,hd⟩ := he x hx.1 hx.2 1 zero_lt_one
    filter_upwards [inter_mem_nhdsWithin W (ball_mem_nhds x hδ)] with z hz
    have h : ∀ᶠ n in atTop, dist (F n z) (F n x) < 1 :=
      hd.mono fun n hn ↦ hn z hz.1.1 (mem_ball.mp hz.2)
    have hi : P z ↔ P x :=
      ⟨ht (h.mono fun _ hn ↦ (dist_comm _ _).trans_lt hn),ht h⟩
    simp [g, hi]
  intro x hx hx'
  have h : g x = true := (hW.constant hc (show x ∈ W from ⟨hx,hx'⟩)
    (show x₀ ∈ W from ⟨hx₀,hne⟩)).trans (decide_eq_true (show P x₀ from h₀))
  exact of_decide_eq_true h

variable {s : ℕ → Solution} {p : ℂ} {y : ℕ → ℂ}

/-- **放大后峰值的极限**　
设 $`y_n` 是解列 $`s_n` 趋于 $`p` 的边界近似极大点，$`a_n=-(1-\ell_n)y_n`，
$`\ell_n=e^{-u_n(y_n)/2}`。则 $`u_n^{a_n}(y_n)\to-2\log 2`。 -/
theorem BoundaryPeak.pulled_at_peak (hy : BoundaryPeak s p y) :
    Tendsto (fun n ↦ pulled (s n) (peakParam s y n) (y n)) atTop (𝓝 (-2 * log 2)) := by
  have ht : Tendsto (fun n ↦ 2 - peakScale s y n) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds (x := (2 : ℝ)) |>.sub hy.2.2.1
  refine ((ht.log (by norm_num)).const_mul (-2)).congr' ?_
  filter_upwards [hy.2.2.1.eventually_le_const zero_lt_one] with n hn
  let l := peakScale s y n
  have hl : 0 < l := exp_pos _
  have hd : 0 < 2-l := by change l ≤ 1 at hn; linarith
  have hy' := hy.1 n
  have hym : y n ∈ X := sphere_subset_closedBall hy'
  obtain ⟨he,_,hm⟩ := zoom_distance hy' hym hl hn
  have hfix : mob (peakParam s y n) (y n) = y n := by
    rw [sub_self,norm_zero,zero_div] at hm
    exact dist_eq_zero.mp ((div_eq_zero_iff.mp hm).resolve_right hl.ne')
  have hj : jac (peakParam s y n) (y n) = l / (2-l) := by
    have hden : zoomDen (y n) l (y n) = 2-l := by
      have h : y n + (1-l) • y n = (2-l) • y n := by module
      rw [zoomDen,h,norm_smul,Real.norm_of_nonneg hd.le,mem_sphere_zero_iff_norm.mp hy',mul_one]
    change jac (zoomParam (y n) l) (y n) = _
    rw [jac,he,hden,(zoomParam_norm hy' hl hn).1]
    field_simp
    ring
  have hlog : log l = -(s n).u (y n) / 2 := log_exp _
  change -2 * log (2-l) = _
  rw [pulled,hfix,hj,log_div hl.ne' hd.ne',hlog]
  ring

/-- **放大后固定中心的极限**　
设 $`y_n` 是解列 $`s_n` 趋于 $`p` 的边界近似极大点，$`a_n=-(1-\ell_n)y_n`，
$`\ell_n=e^{-u_n(y_n)/2}`。若 $`u_n^{a_n}` 在 $`X\setminus\{-p\}` 上渐近等度连续，
则 $`u_n^{a_n}(p)\to-2\log 2`。 -/
theorem BoundaryPeak.pulled_at_center (hy : BoundaryPeak s p y)
    (he : EquicontinuousOff (fun n ↦ pulled (s n) (peakParam s y n)) (-p)) :
    Tendsto (fun n ↦ pulled (s n) (peakParam s y n) p) atTop (𝓝 (-2 * log 2)) := by
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hy.2.1 (Eventually.of_forall hy.1)
  have hn : p ≠ -p := CharZero.eq_neg_self_iff.not.mpr
    (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hp).trans_ne one_ne_zero))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,hd⟩ := he p (sphere_subset_closedBall hp) hn _ (half_pos hε)
  filter_upwards [hd, Metric.tendsto_nhds.mp hy.2.1 _ hδ,
    Metric.tendsto_nhds.mp hy.pulled_at_peak _ (half_pos hε)] with n hn hd' ht
  refine (dist_triangle _ (pulled (s n) (peakParam s y n) (y n)) _).trans_lt ?_
  rw [dist_comm (pulled _ _ p)]
  exact (add_lt_add (hn _ (sphere_subset_closedBall (hy.1 n)) hd') ht).trans_eq (add_halves _)

/-- **边界峰放大后的对角提取**　
设 $`y_n` 是解列 $`s_n` 趋于 $`p` 的边界近似极大点，$`a_n=-(1-\ell_n)y_n`，
$`\ell_n=e^{-u_n(y_n)/2}`。若 $`u_n^{a_n}` 在 $`X\setminus\{-p\}` 上渐近等度连续，
则存在严格递增的 $`\sigma:\mathbb N\to\mathbb N` 和 $`v:\mathbb C\to\mathbb R`，
使 $`v` 在 $`X\setminus\{-p\}` 上连续，且对每个 $`r>0`，
$`u_{\sigma(n)}^{a_{\sigma(n)}}\to v` 在 $`X\setminus B_r(-p)` 上一致收敛。 -/
theorem BoundaryPeak.diagonal (hy : BoundaryPeak s p y)
    (he : EquicontinuousOff (fun n ↦ pulled (s n) (peakParam s y n)) (-p)) :
    ∃ (σ : ℕ → ℕ) (v : Scalar), StrictMono σ ∧ ContinuousOn v (X \ {-p}) ∧
      ∀ r : ℝ, 0 < r → TendstoUniformlyOn
        (fun n ↦ pulled (s (σ n)) (peakParam s y (σ n))) v atTop (X \ ball (-p) r) := by
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hy.2.1 (Eventually.of_forall hy.1)
  have hn : p ≠ -p := CharZero.eq_neg_self_iff.not.mpr
    (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hp).trans_ne one_ne_zero))
  have hq : -p ∈ Y := mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp hp))
  refine he.diagonal (he.bounded_of_anchor hq (sphere_subset_closedBall hp) hn ?_)
  exact ⟨_,(hy.pulled_at_center he).abs.eventually_le_const (lt_add_one _)⟩

/-- **放大极限的逐点上界**　
设 $`y_n` 是解列 $`s_n` 趋于 $`p` 的边界近似极大点，$`a_n=-(1-\ell_n)y_n`，
$`\ell_n=e^{-u_n(y_n)/2}`。若在 $`z\in X\setminus\{-p\}` 处
$`u_n^{a_n}(z)\to b\in\mathbb R`，则 $`b\le 2\log(2/|z+p|^2)`。 -/
theorem BoundaryPeak.limit_upper (hy : BoundaryPeak s p y) {z : ℂ} {b : ℝ}
    (hz : z ∈ X) (hne : z ≠ -p)
    (ht : Tendsto (fun n ↦ pulled (s n) (peakParam s y n) z) atTop (𝓝 b)) :
    b ≤ 2 * log (2 / dist z (-p)^2) := by
  let d (n : ℕ) := zoomDen (y n) (peakScale s y n) z
  have hd : Tendsto d atTop (𝓝 (dist z (-p))) := by
    have h := hy.2.1.add ((hy.2.2.1.const_sub 1).smul_const z)
    simpa [d,zoomDen,dist_eq_norm,add_comm] using h.norm
  have hr : 0 < dist z (-p) := dist_pos.mpr hne
  have he := ((hy.2.2.1.const_sub 2).div (hd.pow 2) (by positivity)).log (by positivity)
  rw [sub_zero] at he
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto_of_tendsto ht ((he.const_mul 2).add_const ε)
  filter_upwards [hy.map_bound hr,hy.2.2.1.eventually_le_const zero_lt_one,
    hy.2.2.2 (4/dist z (-p)) ε (by positivity) hε] with n hn hl hu
  let l := peakScale s y n
  have hl' : 0 < l := exp_pos _
  have h₂ : 0 < 2-l := by change l ≤ 1 at hl; linarith
  obtain ⟨hden,hpos,_⟩ := zoom_distance (hy.1 n) hz hl' hl
  have hd' : 0 < d n := hpos
  have hj : jac (peakParam s y n) z = l * ((2-l) / d n ^ 2) := by
    change jac (zoomParam (y n) l) z = _
    rw [jac,hden,(zoomParam_norm (hy.1 n) hl' hl).1]
    change (1 - (1-l)^2) / d n ^ 2 = _
    ring
  have hlog : log l = -(s n).u (y n) / 2 := log_exp _
  have hu' := hu _ (mob_X hn.1 hz) (hn.2 _ hz le_rfl).1
  change pulled (s n) (peakParam s y n) z ≤ 2 * log ((2-l) / d n ^ 2) + ε
  rw [pulled,hj,log_mul hl'.ne' (by positivity),hlog]
  linarith only [hu']

end GeometricAnalysis.NegativeLiouville
end
