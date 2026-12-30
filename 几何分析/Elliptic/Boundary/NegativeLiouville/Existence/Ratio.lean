module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PeakBound
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevelopingPick
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakFatou

set_option doc.verso true

/-!
# 边界指数密度与峰的伸缩因子之比
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {s : ℕ → Solution} {K h v : Scalar} {y : ℕ → ℂ} {p : ℂ}

/-- **边界密度的逆变换**　若 $`s` 是标量弱解，$`|a|<1,|z|=1`，则
$`e^{u(z)/2}/J_a(z)=\exp(u^{-a}(m_a(z))/2)`。 -/
theorem inverse_density (u : Solution) {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ Y) :
    exp (u.u z / 2) / jac a z = exp (pulled u (-a) (mob a z) / 2) := by
  have hx := sphere_subset_closedBall hz
  have hn : ‖1 - star a * z‖ = ‖z - a‖ := by
    have h0 : ‖1-star a*z‖^2 - ‖z-a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
      simp [Complex.sq_norm,Complex.normSq_apply]
      ring
    rw [mem_sphere_zero_iff_norm.mp hz] at h0
    nlinarith [norm_nonneg (1 - star a * z),norm_nonneg (z-a)]
  have hj := jac_inverse_boundary ha hz
  rw [dist_eq_norm,← hn] at hj
  have hm : ‖-a‖ < 1 := by rwa [norm_neg]
  rw [pulled,mob_inv ha hx,add_div,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
    exp_add,exp_log (jac_pos hm (mob_X ha hx))]
  rw [div_eq_iff (jac_pos ha hx).ne',mul_assoc,show jac a z =
    (1-‖a‖^2)/‖1-star a*z‖^2 from rfl,mul_div_assoc',hj,
    div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr (mob_den ha hx))),mul_one]

/-- **逆变换的去点收缩**　若 $`y_n\to p` 为标量弱解列的边界峰，
$`a_n=(1-e^{-u_n(y_n)/2})y_n`，则对每个 $`z\in Y\setminus\{p\}`，
$`m_{a_n}(z)\to-p`。 -/
theorem BoundaryPeak.back_limit (hy : BoundaryPeak s p y) {z : ℂ} (hz : z ∈ Y)
    (hne : z ≠ p) : Tendsto (fun n ↦ mob (-peakParam s y n) z) atTop (𝓝 (-p)) := by
  have hx : -z ∈ X := mem_closedBall_zero_iff.mpr
    (by rw [norm_neg,mem_sphere_zero_iff_norm.mp hz])
  refine (hy.mob_tendsto hx (neg_injective.ne hne)).neg.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [mob,star_neg,neg_mul,mul_neg,← neg_div]
  ring

/-- **超临界峰的边界比值强收敛**　若弱解列的系数在闭盘和圆周 $`C^1` 收敛到
$`K<0,h>0`，$`p\in S_1`，边界峰
$`y_n\to p` 的拉回有去点峰极限，则存在 $`A>0`，对
$`a_n=(1-e^{-u_n(y_n)/2})y_n` 有
$`\int_Y(e^{u_n/2}/J_{a_n}-A)^2\,ds\to0`。 -/
theorem PeakLimit.normalized_ratio (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    (hp : p ∈ S₁ s K h) :
    ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun n ↦ ∫ z, (exp ((s n).u z / 2) / jac ((1-peakScale s y n) • y n) z - A)^2 ∂ds)
      atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := hl.pulled_upper cv hp
  obtain ⟨l,hL⟩ := hl.at_missing cv hb
  let A := exp (l/2)
  let a := fun n ↦ (1-peakScale s y n) • y n
  have ha : ∀ᶠ n in atTop, ‖a n‖ < 1 := by
    filter_upwards [hl.peak.map_bound zero_lt_one] with n hn
    simpa only [peakParam,zoomParam,norm_neg] using hn.1
  refine ⟨A,exp_pos _,?_⟩
  let f := fun n z ↦ (exp ((s n).u z / 2) / jac (a n) z - A)^2
  change Tendsto (fun n ↦ ∫ z, f n z ∂ds) atTop (𝓝 0)
  suffices Tendsto (fun n ↦ ∫ z, f n z ∂ds) atTop (𝓝 (∫ _z : ℂ, (0:ℝ) ∂ds)) by
    simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (exp (b/2)+A)^2)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [ha] with n hn
    have hc : ContinuousOn (f n) Y :=
      ((((s n).reg.trace.div_const 2).rexp.div (jac_reg hn).trace
        (fun _ hx ↦ (jac_pos hn (sphere_subset_closedBall hx)).ne')).sub continuousOn_const).pow 2
    exact (int_ds hc).aestronglyMeasurable
  · filter_upwards [ha,hb] with n hn hu
    filter_upwards [ds_mem] with z hz
    unfold f
    rw [inverse_density _ hn hz,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have he := hu _ (mob_X hn (sphere_subset_closedBall hz))
    have h1 : exp (pulled (s n) (-a n) (mob (a n) z) / 2) ≤ exp (b/2) :=
      exp_le_exp.mpr (div_le_div_of_nonneg_right he zero_le_two)
    exact sq_le_sq.mpr ((abs_sub _ _).trans (by
      rw [abs_of_pos (exp_pos _),abs_of_pos (show 0 < A from exp_pos _)]
      exact (add_le_add_left h1 A).trans (le_abs_self _)))
  filter_upwards [ds_mem,ds_ae_ne p] with z hz hzp
  have ht : Tendsto (fun n ↦ mob (a n) z) atTop (𝓝 (-p)) := by
    simpa only [peakParam,zoomParam,neg_neg] using hl.peak.back_limit hz hzp
  have hv := hL _ (ha.mono fun _ hn ↦ mob_X hn (sphere_subset_closedBall hz)) ht
  have h0 := (((hv.div_const 2).rexp.sub_const A).pow 2)
  rw [show exp (l/2) - A = 0 from sub_self _,zero_pow (by decide : 2 ≠ 0)] at h0
  refine h0.congr' ?_
  filter_upwards [ha] with n hn
  unfold f
  rw [inverse_density _ hn hz]
  rfl

end GeometricAnalysis.NegativeLiouville
end

