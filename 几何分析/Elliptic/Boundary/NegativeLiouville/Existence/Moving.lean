module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PeakHolder
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakFatou

set_option doc.verso true

/-!
# 圆周移动平方根奇性的积分收敛
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville


open GeometricAnalysis.DiskTools.Neumann
open scoped GeometricAnalysis.DiskTools.Neumann ENNReal

/-- **圆周上有界逐点趋零函数列的四次范数**　设 $`J=(-\pi,\pi]`，
$`g_n:\mathbb R\to\mathbb R` 最终连续且最终满足 $`|g_n(t)|\le C` 对所有
$`t\in\mathbb R` 成立。若 $`g_n\to0` 在 $`J` 几乎处处，则
$`\|g_n\|_{L^4(J)}\to0`。 -/
theorem moving_arc_four {g : ℕ → ℝ → ℝ} {C : ℝ}
    (hc : ∀ᶠ n in atTop, Continuous (g n))
    (hb : ∀ᶠ n in atTop, ∀ t, ‖g n t‖ ≤ C)
    (ht : ∀ᵐ t ∂arc, Tendsto (fun n ↦ g n t) atTop (𝓝 0)) :
    Tendsto (fun n ↦ lpNorm (g n) 4 arc) atTop (𝓝 0) := by
  have h4 : Tendsto (fun n ↦ ∫ t, ‖g n t‖ ^ 4 ∂arc) atTop (𝓝 0) := by
    have h0 : (∫ _ : ℝ, (0:ℝ) ∂arc) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C^4) ?_ ?_
      (integrable_const _) ?_
    · exact hc.mono fun _ h ↦ (h.norm.pow 4).aestronglyMeasurable
    · filter_upwards [hb] with n hn
      refine Eventually.of_forall fun t ↦ ?_
      rw [norm_pow,norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hn t) _
    · filter_upwards [ht] with t h
      simpa using h.norm.pow 4
  have hp : Tendsto (fun n ↦ (∫ t, ‖g n t‖ ^ 4 ∂arc) ^ ((4:ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using h4.rpow_const (p := (4:ℝ)⁻¹) (Or.inr (by norm_num))
  refine hp.congr' ?_
  filter_upwards [hc] with n hn
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness)
    hn.aestronglyMeasurable]
  norm_num

/-- **圆周移动平方根奇性的积分趋零**　设 $`y_n\in Y,\ y_n\to p`，实值函数列
$`F_n` 最终在圆周连续，且最终对每个 $`z\in Y\setminus\{-y_n\}` 满足
$`|F_n(z)|\le C/\sqrt{|z+y_n|}`。若在 $`Y\setminus\{-p\}` 逐点有
$`F_n(z)\to0`，则 $`\int_Y F_n\,ds\to0`。 -/
theorem ds_vanishing_moving {y : ℕ → ℂ} {p : ℂ} {F : ℕ → Scalar} {C : ℝ}
    (hy : ∀ n, y n ∈ Y) (hp : Tendsto y atTop (𝓝 p))
    (hF : ∀ᶠ n in atTop, ContinuousOn (F n) Y)
    (hb : ∀ᶠ n in atTop, ∀ z ∈ Y, z ≠ -y n → |F n z| ≤ C / √(dist z (-y n)))
    (ht : ∀ z ∈ Y, z ≠ -p → Tendsto (fun n ↦ F n z) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, F n z ∂ds) atTop (𝓝 0) := by
  let γ := circleMap 0 1
  have hγ : Continuous γ := continuous_circleMap _ _
  have hY (t : ℝ) : γ t ∈ Y := circleMap_mem_sphere 0 zero_le_one t
  have hq (z : ℂ) (hz : z ∈ Y) : -z ∈ X := mem_closedBall_zero_iff.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp hz)).le
  have hp' : p ∈ Y := isClosed_sphere.mem_of_tendsto hp (Eventually.of_forall hy)
  let g := fun n t ↦ F n (γ t) * √(dist (γ t) (-y n))
  have hc : ∀ᶠ n in atTop, Continuous (g n) := by
    filter_upwards [hF] with n hn
    exact (hn.comp_continuous hγ hY).mul (hγ.dist continuous_const).sqrt
  have hg : ∀ᶠ n in atTop, ∀ t, ‖g n t‖ ≤ |C| := by
    filter_upwards [hb] with n hn
    intro t
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    by_cases hne : γ t = -y n
    · simp [hne]
    exact ((le_div_iff₀ (sqrt_pos.mpr (dist_pos.mpr hne))).mp
      (hn _ (hY t) hne)).trans (le_abs_self _)
  have hg0 : ∀ᵐ t ∂arc, Tendsto (fun n ↦ g n t) atTop (𝓝 0) := by
    filter_upwards [arc_source.no_atom ⟨-p,hq _ hp'⟩] with t ht'
    simpa using (ht _ (hY t) ht'.symm).mul
      (((tendsto_const_nhds (x := γ t)).dist hp.neg).sqrt)
  let M := arcMoment ^ (3/4 : ℝ)
  have hL : Tendsto (fun n ↦ M * lpNorm (g n) 4 arc) atTop (𝓝 0) := by
    simpa using (moving_arc_four hc hg hg0).const_mul M
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hF,hc,hg] with n hn hc' hg'
  have hmem : MemLp (g n) 4 arc :=
    MemLp.of_bound hc'.aestronglyMeasurable |C| (Eventually.of_forall hg')
  let x : DiskPoint := ⟨-y n,hq _ (hy n)⟩
  have he : ‖hmem.toLp (g n)‖ = lpNorm (g n) 4 arc := Lp.norm_toLp _ _
  rw [ds,integral_map hγ.aemeasurable (int_ds hn).aestronglyMeasurable]
  refine (integral_bound (hmem.toLp (g n)) (arc_source.mem x) zero_le_one ?_).trans ?_
  · filter_upwards [hmem.coeFn_toLp,arc_source.no_atom x] with t ht' hx
    have hne : γ t ≠ -y n := hx.symm
    have hs := (sqrt_pos.mpr (dist_pos.mpr hne)).ne'
    rw [ht',one_mul]
    change ‖F n (γ t)‖ ≤ (√‖-y n - γ t‖)⁻¹ * ‖F n (γ t) * √(dist (γ t) (-y n))‖
    rw [← dist_eq_norm,dist_comm (-y n),norm_mul,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact le_of_eq (by field_simp)
  · rw [one_mul,he]
    exact mul_le_mul_of_nonneg_right (arc_source.bound x) lpNorm_nonneg

end GeometricAnalysis.NegativeLiouville
end

