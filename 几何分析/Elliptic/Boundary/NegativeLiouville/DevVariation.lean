module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakFatou
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Pi.Bounds

set_option doc.verso true

/-!
# 有限边长与边界导数集中
-/

public noncomputable section
open Metric Filter MeasureTheory Real Set
open scoped Topology
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **圆周小弧的长度下界**　若 $`p\in Y=\partial B_1(0)`，$`0<d\le1`，
则 $`\int_{Y\cap B_d(p)}ds\ge d`。 -/
theorem ds_ball_lower {p : ℂ} (hp : p ∈ Y) {d : ℝ} (hd : 0 < d) (h₁ : d ≤ 1) :
    d ≤ ds.real (ball p d) := by
  have hγ : circleMap 0 1 p.arg = p := by
    simpa only [mem_sphere_zero_iff_norm.mp hp] using circleMap_zero_norm_arg p
  have hnear (t : ℝ) (ht : |t - p.arg| < d) : circleMap 0 1 t ∈ ball p d := by
    have he := (lipschitzWith_circleMap 0 1).dist_le_mul t p.arg
    rw [hγ] at he
    exact mem_ball.mpr (he.trans_lt (by simpa [Real.dist_eq] using ht))
  have hlo := Complex.neg_pi_lt_arg p
  have hhi := Complex.arg_le_pi p
  have hπ := Real.pi_gt_three
  obtain ⟨a,ha,hb,hc,he⟩ : ∃ a : ℝ, -π ≤ a ∧ a + d ≤ π ∧
      a ≤ p.arg ∧ p.arg ≤ a + d := by
    rcases le_total p.arg 0 with h|h
    · exact ⟨p.arg, hlo.le, by linarith, le_rfl, by linarith⟩
    · exact ⟨p.arg - d, by linarith, by linarith, by linarith, by linarith⟩
  rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ds _),
    ds, Measure.map_apply (continuous_circleMap 0 1).measurable measurableSet_ball, arc,
    Measure.restrict_apply (measurableSet_ball.preimage (continuous_circleMap 0 1).measurable)]
  refine le_trans (le_of_eq (show ENNReal.ofReal d = volume (Ioo a (a+d)) by
    rw [Real.volume_Ioo, add_sub_cancel_left])) (measure_mono ?_)
  rintro t ⟨ht,ht'⟩
  exact ⟨hnear t (abs_lt.mpr ⟨by linarith, by linarith⟩), ha.trans_lt ht, ht'.le.trans hb⟩

/-- **可积函数在收缩圆弧上的绝对积分趋零**　若 $`q\in\mathbb C`，
$`g\in L^1(Y,ds;\mathbb R)`，则 $`\lim_{t\downarrow0}\int_{Y\cap B_t(q)}|g|\,ds=0`。 -/
theorem ds_integral_ball_zero (q : ℂ) {g : Scalar} (hi : Integrable g ds) :
    Tendsto (fun t ↦ ∫ z in ball q t, |g z| ∂ds) (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto (fun t ↦ ∫ z, (ball q t).indicator (fun z ↦ |g z|) z ∂ds)
      (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0 : ℝ) ∂ds)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖|g z|‖)
      (.of_forall fun _ ↦ hi.abs.aestronglyMeasurable.indicator measurableSet_ball)
      (.of_forall fun _ ↦ .of_forall fun z ↦ norm_indicator_le_norm_self _ _) hi.abs.norm ?_
    filter_upwards [ds_ae_ne q] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hz)] with t ht
    exact (indicator_of_notMem (fun h ↦ (mem_ball.mp h).not_ge ht.2.le) _).symm
  simpa only [integral_indicator measurableSet_ball, integral_zero] using hm

/-- **固定可积函数不能控制趋向边界的泊松核**　设 $`q\in Y=\partial D`，
$`g\in L^1(Y,ds;\mathbb R)`。存在 $`r>0`，使得任意 $`w\in D\cap B_r(q)`
均不满足 $`\forall z\in Y\setminus\{q\},\ (1-|w|)/8\le |z-w|^2g(z)`。 -/
theorem exclude_poisson_lower {q : ℂ} (hq : q ∈ Y) {g : Scalar} (hi : Integrable g ds) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball (0 : ℂ) 1, dist w q < r →
      ¬ (∀ z ∈ Y, z ≠ q → (1-‖w‖)/8 ≤ dist z w ^ 2 * g z) := by
  obtain ⟨R,hR,hint⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((ds_integral_ball_zero q hi).eventually_lt_const (by norm_num : (0:ℝ)<1/32))).exists
  refine ⟨R/3, by positivity, ?_⟩
  intro w hw hwq hbound
  let d := 1-‖w‖
  have hd : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  have hd' : d ≤ 1 := sub_le_self _ (norm_nonneg _)
  have hdq : d ≤ dist w q := by
    rw [dist_comm, dist_eq_norm]
    unfold d
    rw [← mem_sphere_zero_iff_norm.mp hq]
    exact norm_sub_norm_le _ _
  let p := circleMap 0 1 w.arg
  have hp : p ∈ Y := circleMap_mem_sphere 0 zero_le_one _
  have hpw : dist p w = d := by
    have hpol : ‖w‖ • p = w := by
      change ‖w‖ • circleMap 0 1 w.arg = w
      rw [Complex.real_smul, circleMap_zero, Complex.ofReal_one, one_mul,
        Complex.norm_mul_exp_arg_mul_I]
    have hs : p - w = d • p := by unfold d; rw [sub_smul, one_smul, hpol]
    rw [dist_eq_norm, hs, norm_smul, Real.norm_of_nonneg hd.le,
      mem_sphere_zero_iff_norm.mp hp, mul_one]
  have hne (z : ℂ) (hz : z ∈ ball p d) : dist z w < 2*d := by
    linarith [dist_triangle z p w, mem_ball.mp hz]
  have hsub : ball p d ⊆ ball q R := fun z hz ↦ mem_ball.mpr (by
    linarith [dist_triangle z w q, hne z hz])
  have hlo : (∫ _ in ball p d, (1/(32*d) : ℝ) ∂ds) ≤ ∫ z in ball p d, |g z| ∂ds := by
    apply integral_mono_ae (integrable_const _) hi.abs.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ds_mem,
      ae_restrict_of_ae (ds_ae_ne q)] with z hz hy hq'
    have h₁ := (hbound z hy hq').trans
      (mul_le_mul_of_nonneg_left (le_abs_self (g z)) (sq_nonneg _))
    have h₂ : d/8 ≤ (2*d)^2 * |g z| := h₁.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (hne z hz).le 2) (abs_nonneg _))
    change 1 / (32*d) ≤ |g z|
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hd
    linarith only [h₂]
  rw [setIntegral_const, smul_eq_mul] at hlo
  have hlow : 1/32 ≤ ∫ z in ball p d, |g z| ∂ds := by
    calc
      _ = d * (1/(32*d)) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right (ds_ball_lower hp hd hd') (by positivity)).trans hlo
  exact hint.not_ge (hlow.trans (setIntegral_mono_set hi.abs.integrableOn
    (ae_of_all _ fun z ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ @hsub _)))

end GeometricAnalysis.NegativeLiouville
end
