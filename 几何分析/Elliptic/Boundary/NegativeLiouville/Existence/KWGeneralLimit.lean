module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWGeneralMass
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWHarmonic
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PeakBound

set_option doc.verso true

/-!
# 超临界峰极限的面积和边界矩
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h v : Scalar} {p : ℂ} {y : ℕ → ℂ} {b : ℝ}

/-- **峰拉回的连续权积分极限**　设 $`s_n` 在 $`p` 有去点峰极限 $`v`，
且相应拉回 $`v_n` 在闭盘最终不超过 $`b`。设有限测度 $`\mu` 集中在
紧集 $`p\in Z\subset X` 上，不在 $`-p` 处取原子，并且 $`m_a(Z)\subset Z`
对所有 $`|a|<1` 成立。设 $`f_n,f` 在 $`Z` 上连续，$`f_n\to f` 在
$`Z` 上一致，$`t>0`。记 $`a_n` 为峰参数，则
$`\int f_n(m_{a_n})e^{v_n/t}\,d\mu\to f(p)\int e^{v/t}\,d\mu`。 -/
theorem PeakLimit.kw_integral (hl : PeakLimit s y p K h v)
    (hb : ∀ᶠ n in atTop, ∀ z ∈ X, pulled (s n) (peakParam s y n) z ≤ b)
    {μ : Measure ℂ} [IsFiniteMeasure μ] {Z : Set ℂ} (hc : IsCompact Z) (hp : p ∈ Z)
    (hz : Z ⊆ X) (hm : ∀ᵐ z ∂μ, z ∈ Z) (hn : ∀ᵐ z ∂μ, z ≠ -p)
    (ha : ∀ a : ℂ, ‖a‖ < 1 → MapsTo (mob a) Z Z)
    {F : ℕ → Scalar} {f : Scalar} (hF : ∀ n, ContinuousOn (F n) Z)
    (hf : ContinuousOn f Z) (ht : TendstoUniformlyOn F f atTop Z)
    {t : ℝ} (ht' : 0 < t) :
    Tendsto (fun n ↦ ∫ z, F n (mob (peakParam s y n) z) *
      exp (pulled (s n) (peakParam s y n) z / t) ∂μ)
      atTop (𝓝 (f p * ∫ z, exp (v z / t) ∂μ)) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf
  have he := (hl.peak.map_bound zero_lt_one).mono fun _ h ↦ h.1
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (C+1)*exp (b/t)) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [he] with n hn
    have h₁ : ContinuousOn (mob (peakParam s y n)) Z :=
      fun z hz' ↦ (mob_reg hn z (hz hz')).continuousAt.continuousWithinAt
    have h₂ := ((hF n).comp h₁ (ha _ hn)).mul
      ((((pulled_reg (s n) hn).cont.mono hz).div_const t).rexp)
    have hi := h₂.integrableOn_compact (μ := μ) hc
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi
    exact hi.aestronglyMeasurable
  · filter_upwards [he,hb,Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one] with n hn hb' ht''
    filter_upwards [hm] with z hz'
    let x := mob (peakParam s y n) z
    have hx := ha _ hn hz'
    have h₁ : ‖F n x‖ ≤ C+1 := by
      have h₂ := ht'' x hx
      rw [dist_comm,dist_eq_norm] at h₂
      linarith [(abs_le.mp (abs_norm_sub_norm_le (F n x) (f x))).2,hC x hx]
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul h₁
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (hb' z (hz hz')) ht'.le))
      (exp_pos _).le ((norm_nonneg _).trans h₁)
  filter_upwards [hm,hn] with z hz' hn'
  exact (moving_coefficient hp hf ht (hl.peak.mob_tendsto (hz hz') hn')
    (he.mono fun _ h ↦ ha _ h hz')).mul (((hl.pointwise z (hz hz') hn').div_const t).rexp)

/-- **面积测度的矩极限**　假设 $`s_n` 在 $`p` 有去点峰极限 $`v`，
且峰拉回在闭盘最终不超过 $`b`。若 $`f_n,f` 在闭盘连续且 $`f_n\to f`
在闭盘一致，则 $`\int_D f_n e^{u_n}\,dA\to f(p)\int_D e^v\,dA`。 -/
theorem PeakLimit.kw_area (hl : PeakLimit s y p K h v)
    (hb : ∀ᶠ n in atTop, ∀ z ∈ X, pulled (s n) (peakParam s y n) z ≤ b)
    {F : ℕ → Scalar} {f : Scalar} (hF : ∀ n, ContinuousOn (F n) X)
    (hf : ContinuousOn f X) (ht : TendstoUniformlyOn F f atTop X) :
    Tendsto (fun n ↦ ∫ z, F n z * exp ((s n).u z) ∂area)
      atTop (𝓝 (f p * ∫ z, exp (v z) ∂area)) := by
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hl.peak.2.1 (.of_forall hl.peak.1)
  have hh := hl.kw_integral hb (isCompact_closedBall _ _) (sphere_subset_closedBall hp)
    (Subset.rfl) area_mem (ae_restrict_of_ae (volume.ae_ne _)) (fun _ ha _ hz ↦ mob_X ha hz)
    hF hf ht zero_lt_one
  simp only [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hl.peak.map_bound zero_lt_one] with n hn
  refine Eq.trans ?_ (mob_area hn.1 (f := fun z ↦ F n z * exp ((s n).u z))
    ((hF n).mul (s n).reg.cont.rexp))
  refine integral_congr_ae ?_
  filter_upwards [area_mem] with z hz
  rw [exp_pulled _ hn.1 hz]
  ring

/-- **边界测度的矩极限**　假设 $`s_n` 在 $`p` 有去点峰极限 $`v`，
且峰拉回在闭盘最终不超过 $`b`。若 $`f_n,f` 在圆周连续且 $`f_n\to f`
在圆周一致，则 $`\int_Y f_n e^{u_n/2}\,ds\to f(p)\int_Y e^{v/2}\,ds`。 -/
theorem PeakLimit.kw_length (hl : PeakLimit s y p K h v)
    (hb : ∀ᶠ n in atTop, ∀ z ∈ X, pulled (s n) (peakParam s y n) z ≤ b)
    {F : ℕ → Scalar} {f : Scalar} (hF : ∀ n, ContinuousOn (F n) Y)
    (hf : ContinuousOn f Y) (ht : TendstoUniformlyOn F f atTop Y) :
    Tendsto (fun n ↦ ∫ z, F n z * exp ((s n).u z / 2) ∂ds)
      atTop (𝓝 (f p * ∫ z, exp (v z / 2) ∂ds)) := by
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hl.peak.2.1 (.of_forall hl.peak.1)
  have hh := hl.kw_integral hb (isCompact_sphere _ _) hp sphere_subset_closedBall
    ds_mem (ds_ae_ne _) (fun _ ha _ hz ↦ mob_Y ha hz) hF hf ht zero_lt_two
  refine hh.congr' ?_
  filter_upwards [hl.peak.map_bound zero_lt_one] with n hn
  refine Eq.trans ?_ (mob_arc_continuous hn.1 (f := fun z ↦ F n z * exp ((s n).u z / 2))
    ((hF n).mul ((s n).reg.trace.div_const 2).rexp))
  refine integral_congr_ae ?_
  filter_upwards [ds_mem] with z hz
  rw [pulled,add_div,mul_div_cancel_left₀ _ two_ne_zero,exp_add,
    exp_log (jac_pos hn.1 (sphere_subset_closedBall hz))]
  ring

end GeometricAnalysis.NegativeLiouville
end
