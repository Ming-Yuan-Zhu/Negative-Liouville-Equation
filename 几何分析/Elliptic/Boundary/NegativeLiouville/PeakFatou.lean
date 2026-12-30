module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakLimit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option doc.verso true

/-!
# 由局部质量界控制放大极限的面积和边长

记 $`X=\overline D`，$`Y=\partial D`，$`U(p,r)=X\cap B_r(p)`。
对于边界峰 $`y_n\to p`，记 $`a_n=-(1-e^{-u_n(y_n)/2})y_n`，
$`v_n=u_n^{a_n}` 为共形拉回，$`v` 为去点极限。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set
open scoped Topology ENNReal
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h v : Scalar} {y : ℕ → ℂ} {p : ℂ}

/-- **非负共形密度的局部 Fatou 估计**

设 $`v` 为弱解列 $`s_n` 在边界峰 $`y_n\to p` 处的去点极限。
令 $`\mu` 为几乎处处落在 $`X\setminus\{-p\}` 的有限 Borel 测度，
$`g:\mathbb R\to[0,\infty)` 连续。若对每个满足 $`|a_n|<1` 的 $`n` 和
每个在 $`X` 连续的实函数 $`f` 均有
$`\int g(v_n)(f\circ m_{a_n})\,d\mu=\int g(u_n)f\,d\mu`，且
$`r>0,C\in\mathbb R` 满足对充分大的 $`n` 有
$`\int_{U(p,r)}g(u_n)\,d\mu\le C`，则
$`g(v)\in L^1(\mu)` 且 $`\int g(v)\,d\mu\le C`。 -/
theorem PeakLimit.local_fatou (hl : PeakLimit s y p K h v) {μ : Measure ℂ}
    [IsFiniteMeasure μ] (hm : ∀ᵐ x ∂μ, x ∈ X) (hn : ∀ᵐ x ∂μ, x ≠ -p)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    (hchange : ∀ n, ‖peakParam s y n‖ < 1 → ∀ f : Scalar, ContinuousOn f X →
      (∫ x, g (pulled (s n) (peakParam s y n) x) * f (mob (peakParam s y n) x) ∂μ) =
        ∫ x, g ((s n).u x) * f x ∂μ)
    {r C : ℝ} (hr : 0 < r)
    (hloc : ∀ᶠ n in atTop, (∫ x in U p r, g ((s n).u x) ∂μ) ≤ C) :
    Integrable (fun x ↦ g (v x)) μ ∧ (∫ x, g (v x) ∂μ) ≤ C := by
  let a := peakParam s y
  have ha : ∀ᶠ n in atTop, ‖a n‖ < 1 := (hl.peak.map_bound hr).mono fun _ h ↦ h.1
  let χ : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let F (n : ℕ) (x : ℂ) :=
    if ‖a n‖ < 1 then g (pulled (s n) (a n) x) * χ (mob (a n) x) else 0
  have hχ : ContinuousOn (χ : Scalar) X := χ.continuous.continuousOn
  have hi {f : Scalar} (hf : ContinuousOn f X) : Integrable f μ := by
    have h := hf.integrableOn_compact (μ := μ) (isCompact_closedBall _ _)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at h
  have hF (n : ℕ) : Integrable (F n) μ := by
    apply hi
    by_cases h : ‖a n‖ < 1
    · simp only [F, ite_eq_left h]
      have hm' : ContinuousOn (mob (a n)) X :=
        fun x hx ↦ (mob_reg h x hx).continuousAt.continuousWithinAt
      exact (hg.comp_continuousOn (pulled_reg _ h).cont).mul
        (χ.continuous.comp_continuousOn hm')
    simp only [F, ite_eq_right h]
    exact continuousOn_const
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (g (v x))) := by
    filter_upwards [hm,hn] with x hx he
    refine (hg.continuousAt.tendsto.comp (hl.pointwise x hx he)).congr' ?_
    filter_upwards [ha, (hl.peak.mob_tendsto hx he).eventually
      (ball_mem_nhds p (half_pos hr))] with n hn' h
    have heq : χ (mob (a n) x) = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall h)
    simp only [F, ite_eq_left hn', heq, mul_one, Function.comp_apply, a]
  have hb : ∀ᶠ n in atTop, (∫ x, ‖F n x‖ ∂μ) ≤ C := by
    filter_upwards [ha, hloc] with n h h'
    have hnorm (x : ℂ) : ‖F n x‖ = g (pulled (s n) (a n) x) * χ (mob (a n) x) := by
      unfold F
      rw [ite_eq_left h, Real.norm_of_nonneg (mul_nonneg (hg0 _) χ.nonneg)]
    simp_rw [hnorm]
    rw [hchange n h χ hχ]
    refine le_trans ?_ h'
    rw [← integral_indicator (measU _ _)]
    have hi' : Integrable (fun x ↦ g ((s n).u x)) μ :=
      hi (hg.comp_continuousOn (s n).reg.cont)
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg (hg0 _) χ.nonneg)
      (hi'.indicator (measU p r)) ?_
    filter_upwards [hm] with x hx
    by_cases he : x ∈ U p r
    · rw [indicator_of_mem he]
      exact mul_le_of_le_one_right (hg0 _) χ.le_one
    have hd : r ≤ dist x p := le_of_not_gt (fun h ↦ he ⟨hx, mem_ball.mpr h⟩)
    rw [indicator_of_notMem he, χ.zero_of_le_dist hd, mul_zero]
  have hlower : (∫⁻ x, ‖g (v x)‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop)
      (f := fun n x ↦ ‖F n x‖ₑ) (μ := μ)
      (fun n ↦ (hF n).aestronglyMeasurable.aemeasurable.eNorm)).trans
        (liminf_le_of_frequently_le' ?_))
    · exact (lintegral_congr_ae (ht.mono fun _ h ↦ h.eNorm.liminf_eq.symm)).le
    · refine (hb.mono fun n h ↦ ?_).frequently
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF n)]
      exact ENNReal.ofReal_le_ofReal h
  have hv : Integrable (fun x ↦ g (v x)) μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hF n).aestronglyMeasurable) ht,
      hlower.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨n,hC⟩ := hb.exists
  have hC' := (integral_nonneg (fun x ↦ norm_nonneg (F n x))).trans hC
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hv] at hlower
  exact ⟨hv,(le_trans (integral_mono hv hv.norm fun _ ↦ le_norm_self _)
    ((ENNReal.ofReal_le_ofReal_iff hC').mp hlower))⟩

/-- **局部面积界控制整个放大极限的面积**

设 $`v` 是圆盘解列 $`s_n` 在边界峰 $`y_n\to p` 处的去点极限。若 $`r>0`，
$`C\in\mathbb R`，充分大的 $`n` 满足 $`\int_{D\cap B_r(p)}e^{u_n}\,dA\le C`，
则 $`e^v\in L^1(D)` 且 $`\int_D e^v\,dA\le C`。 -/
theorem PeakLimit.area_of_local (hl : PeakLimit s y p K h v) {r C : ℝ} (hr : 0 < r)
    (hloc : ∀ᶠ n in atTop, (s n).volumeOn (U p r) ≤ C) :
    Integrable (fun x ↦ exp (v x)) area ∧ (∫ x, exp (v x) ∂area) ≤ C := by
  refine hl.local_fatou area_mem (ae_restrict_of_ae (volume.ae_ne _))
    continuous_exp (fun _ ↦ (exp_pos _).le)
    ?_ hr hloc
  intro n hn f hf
  refine Eq.trans ?_ (mob_area hn (f := fun x ↦ exp ((s n).u x) * f x)
    ((s n).reg.cont.rexp.mul hf))
  apply integral_congr_ae
  filter_upwards [area_mem] with x hx
  rw [exp_pulled _ hn hx, mul_assoc]

/-- **局部面积有界推出峰极限面积有限**

设 $`v` 是圆盘解列 $`s_n` 在边界峰 $`y_n\to p` 处的去点极限。若 $`r>0`，
$`C\in\mathbb R`，充分大的 $`n` 满足 $`\int_{D\cap B_r(p)}e^{u_n}\,dA\le C`，
则 $`e^v\in L^1(D)`。 -/
theorem PeakLimit.integrable_of_local (hl : PeakLimit s y p K h v) {r C : ℝ} (hr : 0 < r)
    (hloc : ∀ᶠ n in atTop, (s n).volumeOn (U p r) ≤ C) :
    Integrable (fun x ↦ exp (v x)) area :=
  (hl.area_of_local hr hloc).1

/-- **圆周弧长不含点质量**

给定 $`z\in\mathbb C`，对于 $`ds` 几乎处处的 $`x` 均有 $`x\ne z`。 -/
theorem ds_ae_ne (z : ℂ) : ∀ᵐ x ∂ds, x ≠ z := by
  rw [ds, ae_map_iff (continuous_circleMap 0 1).aemeasurable
    (show MeasurableSet {x | x ≠ z} from (measurableSet_singleton z).compl)]
  by_cases h : ∃ t ∈ Ioc (-π) π, circleMap 0 1 t = z
  · obtain ⟨t,ht,rfl⟩ := h
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne t)]
      with x hx hne
    intro he
    exact hne (eq_of_circleMap_eq one_ne_zero (abs_lt.mpr (by
      constructor <;> linarith [ht.1,ht.2,hx.1,hx.2])) he)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact fun he ↦ h ⟨x,hx,he⟩

/-- **局部边长界控制整个放大极限的边长**

设 $`v` 是圆盘解列 $`s_n` 在边界峰 $`y_n\to p` 处的去点极限。若 $`r>0`，
$`C\in\mathbb R`，充分大的 $`n` 满足 $`\int_{Y\cap B_r(p)}e^{u_n/2}\,ds\le C`，
则 $`e^{v/2}\in L^1(Y,ds)` 且 $`\int_Y e^{v/2}\,ds\le C`。 -/
theorem PeakLimit.length_of_local (hl : PeakLimit s y p K h v) {r C : ℝ} (hr : 0 < r)
    (hloc : ∀ᶠ n in atTop, (∫ x in U p r, exp ((s n).u x / 2) ∂ds) ≤ C) :
    Integrable (fun x ↦ exp (v x / 2)) ds ∧ (∫ x, exp (v x / 2) ∂ds) ≤ C := by
  refine hl.local_fatou (g := fun t ↦ exp (t/2))
    (ds_mem.mono fun _ hx ↦ sphere_subset_closedBall hx) (ds_ae_ne _)
    (by fun_prop) (fun _ ↦ (exp_pos _).le) ?_ hr hloc
  intro n hn f hf
  refine Eq.trans ?_ (mob_arc_continuous hn (f := fun x ↦ exp ((s n).u x / 2) * f x)
    (((s n).reg.trace.div_const 2).rexp.mul (hf.mono sphere_subset_closedBall)))
  apply integral_congr_ae
  filter_upwards [ds_mem] with x hx
  rw [pulled, add_div, mul_div_cancel_left₀ _ two_ne_zero, exp_add,
    exp_log (jac_pos hn (sphere_subset_closedBall hx))]
  ring

end GeometricAnalysis.NegativeLiouville
end
