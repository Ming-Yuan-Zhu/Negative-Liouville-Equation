module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWIdentity
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DiskSingleton

set_option doc.verso true

/-!
# 常高斯曲率下超临界峰的切向必要条件
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h H : Scalar} {p : ℂ}

/-- **未加权边长的一致下界**　设 $`u` 为圆盘弱解，$`M>0`，
且 $`h\le M` 于边界，则 $`2\pi/M\le\int_Y e^{u/2}\,ds`。 -/
theorem Solution.kw_length_lower (w : Solution) {M : ℝ} (hM : 0 < M)
    (hh : ∀ z ∈ Y, w.h z ≤ M) :
    2 * π / M ≤ ∫ z, exp (w.u z / 2) ∂ds := by
  have hb := w.balance
  have ha : 0 ≤ w.A X := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (exp_pos _).le
  have hB : 2 * π ≤ w.B X := by linarith
  rw [Solution.B,Measure.restrict_eq_self_of_ae_mem
    (ds_mem.mono fun _ hz ↦ sphere_subset_closedBall hz)] at hB
  rw [div_le_iff₀' hM,← integral_const_mul]
  refine hB.trans (integral_mono_ae (int_ds w.contB)
    ((int_ds (w.reg.trace.div_const 2).rexp).const_mul M) ?_)
  filter_upwards [ds_mem] with z hz
  exact mul_le_mul_of_nonneg_right (hh z hz) (exp_pos _).le

/-- **超临界点的边界零矩条件**　设圆盘弱解列的系数满足 $`K_n\to K<0,h_n\to h>0`
在闭盘、圆周上的 $`C^1` 收敛，$`p\in S_1`。若 $`f` 在边界连续且
对充分大的 $`n` 有 $`\int_Y f e^{u_n/2}\,ds=0`，则 $`f(p)=0`。 -/
theorem kw_boundary_moment (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    {f : Scalar} (hf : ContinuousOn f Y)
    (he : ∀ᶠ n in atTop, (∫ z, f z * exp ((s n).u z / 2) ∂ds) = 0) :
    f p = 0 := by
  by_contra hh
  let c := f p ^ 2 / 2
  have hc : 0 < c := half_pos (sq_pos_of_ne_zero hh)
  let G := fun z ↦ c - f p * f z
  have hG : ContinuousOn G Y := continuousOn_const.sub (continuousOn_const.mul hf)
  have hGp : G p < 0 := by unfold G c; nlinarith [sq_pos_of_ne_zero hh]
  obtain ⟨r,hr,hlo⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hG p hp.2.1).preimage_mem_nhdsWithin (gt_mem_nhds hGp))
  obtain ⟨C,hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hG
  obtain ⟨_,M,_,hM,hm⟩ := cv.bounds
  let b := c / (2 * (M+1))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b * (M+1) = c / 2 := by unfold b; field_simp
  let t := 2 * log (b / (|C|+1))
  obtain ⟨n,hn,hz,hl⟩ := (hm.and (he.and (supercritical_exterior_low cv hp hr t))).exists
  have hL := (s n).kw_length_lower (show 0 < M+1 by positivity)
    (fun z hzy ↦ (hn.2 z hzy).2.trans (by linarith))
  have hu := ((s n).reg.trace.div_const 2).rexp
  have hj : (∫ z, G z * exp ((s n).u z / 2) ∂ds) ≤ ∫ _ : ℂ, b ∂ds := by
    refine integral_mono_ae (int_ds (hG.mul hu)) (integrable_const _) ?_
    filter_upwards [ds_mem] with z hzy
    by_cases hd : dist z p < r
    · have hg : G z < 0 := hlo ⟨mem_ball.mpr hd,hzy⟩
      exact (mul_nonpos_of_nonpos_of_nonneg hg.le (exp_pos _).le).trans hb.le
    have hu' := hl z (sphere_subset_closedBall hzy) (le_of_not_gt hd)
    have hge : G z ≤ |C| + 1 := by
      have hC' := hC z hzy
      rw [Real.norm_eq_abs] at hC'
      linarith [le_abs_self (G z),le_abs_self C]
    have hval : exp ((s n).u z / 2) ≤ b / (|C| + 1) := by
      rw [← Real.le_log_iff_exp_le (by positivity)]
      unfold t at hu'
      linarith
    exact (mul_le_mul hge hval (exp_pos _).le (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hi := int_ds hu
  unfold G at hj
  simp_rw [sub_mul,mul_assoc] at hj
  erw [integral_sub (hi.const_mul c) ((int_ds (hf.mul hu)).const_mul (f p)),
    integral_const_mul,integral_const_mul,hz,integral_const,smul_eq_mul,ds_length] at hj
  rw [div_le_iff₀ (by positivity)] at hL
  nlinarith [mul_le_mul_of_nonneg_left hL hc.le,
    mul_le_mul_of_nonneg_right hj (show 0 ≤ M+1 by positivity),
    congrArg (fun x ↦ 2 * π * x) hb',mul_pos pi_pos hc]

/-- **常高斯曲率下超临界点的切向必要条件**　设圆盘弱解列的系数满足
$`K_n\to K<0,h_n\to h>0` 在闭盘和圆周上的 $`C^1` 收敛，且每个
$`K_n=-t_n` 在闭盘恒定，$`h_n=H` 在圆周成立，$`H` 在闭盘每点附近为
$`C^1`。若 $`p\in S_1`，则 $`DH(p)[ip]=0`。 -/
theorem kw_tangent (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    (hH : Test H) (hK : ∀ n, ∃ t : ℝ, ∀ z ∈ X, (s n).K z = -t)
    (hh : ∀ n, EqOn (s n).h H Y) :
    fderiv ℝ H p (p * Complex.I) = 0 := by
  have hw := kw_boundary_moment cv hp
    ((kw_deriv_cont hH (p * Complex.I)).mono sphere_subset_closedBall)
    (.of_forall fun n ↦ (s n).kw_constant hH (hK n).choose_spec (hh n) _)
  have he : star p * p = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hp.2.1]
    norm_num
  have hV : kwField (p * Complex.I) p = -(p * Complex.I) - p * Complex.I := by
    unfold kwField
    rw [star_mul,show star Complex.I = -Complex.I from Complex.conj_I]
    linear_combination -(p * Complex.I) * he
  rw [hV,map_sub,map_neg] at hw
  linarith

end GeometricAnalysis.NegativeLiouville
end
