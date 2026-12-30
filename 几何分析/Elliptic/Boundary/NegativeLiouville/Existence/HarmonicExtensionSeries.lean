module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import Mathlib.Analysis.Complex.Harmonic.Analytic

public import «几何分析».DiskAnalysis.HarmonicExtension
import Mathlib.Analysis.Calculus.FDeriv.Extend

set_option doc.verso true

/-!
# 圆周光滑函数的非负 Fourier 模在闭盘上的正则性
-/

public noncomputable section
open Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.HarmonicExtension
open Complex
open scoped ComplexConjugate Real

variable {f : ℝ → ℂ}

/-- **圆周迹微分算子的周期性与光滑性**　若 $`f:\mathbb R\to\mathbb C` 为
$`2\pi` 周期光滑函数，则 $`g(t)=-ie^{-it}f'(t)` 也为 $`2\pi` 周期光滑函数。 -/
theorem trace_deriv_periodic (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π)) :
    ContDiff ℝ ∞ (nextTrace f) ∧ Function.Periodic (nextTrace f) (2*π) := by
  constructor
  · unfold nextTrace harmonic
    exact (contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul
      contDiff_const).cexp).mul (contDiff_infty_iff_deriv.mp hs).2
  · intro t
    rw [nextTrace,(harmonic_props _ _).2.1,deriv_periodic hp t]
    rfl

/-- **正频率投影的盘内复导数**　若 $`f:\mathbb R\to\mathbb C` 为 $`2\pi` 周期
光滑函数，记 $`Y_f(z)=\sum_{k\ge0}\hat f(k)z^k`、$`g(t)=-ie^{-it}f'(t)`。
对全部 $`|z|<1` 有 $`Y_f'(z)=Y_g(z)`。 -/
theorem positive_series_deriv (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (diskSeries f) (diskSeries (nextTrace f) z) z := by
  let a (k : ℕ) := coeff f k * k
  have he (k : ℕ) : a (k+1) = coeff (nextTrace f) k := by
    rw [coeff_next hs hp]
    simp [a,mul_comm]
  obtain ⟨hs',hp'⟩ := trace_deriv_periodic hs hp
  have hu : Summable a := by
    apply (summable_nat_add_iff 1).mp
    simp_rw [he]
    exact coeff_summable hs' hp'
  let dg (k : ℕ) (w : ℂ) := a k * w ^ (k-1)
  have hd (k : ℕ) (w : ℂ) (_ : w ∈ ball (0 : ℂ) 1) :
      HasDerivAt (fun y ↦ coeff f k * y ^ k) (dg k w) w := by
    simpa only [dg,a,mul_assoc] using (hasDerivAt_pow k w).const_mul (coeff f k)
  have hbound (k : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ‖dg k w‖ ≤ ‖a k‖ := by
    unfold dg
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le)
  have hs0 : Summable (fun k : ℕ ↦ coeff f k * z ^ k) := by
    refine Summable.of_norm_bounded (coeff_summable hs hp).norm fun k ↦ ?_
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)
  have h := hasDerivAt_tsum_of_isPreconnected hu.norm isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected hd hbound hz hs0 hz
  have hsz : Summable (fun k ↦ dg k z) := Summable.of_norm_bounded hu.norm (fun k ↦ hbound k z hz)
  rw [hsz.tsum_eq_zero_add] at h
  have h0 : dg 0 z = 0 := by simp [dg,a]
  rw [h0,zero_add] at h
  simpa only [dg,he,Nat.add_sub_cancel,diskSeries] using! h

/-- **正频率投影在闭盘的相对微分**　若 $`f:\mathbb R\to\mathbb C` 为
$`2\pi` 周期光滑函数，记 $`Y_f(z)=\sum_{k\ge0}\hat f(k)z^k`、$`g(t)=-ie^{-it}f'(t)`。
则闭盘上 $`D_XY_f(z)[v]=vY_g(z)`。 -/
theorem positive_series_fderiv (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    HasFDerivWithinAt (diskSeries f) (complexRight (diskSeries (nextTrace f) z))
      (closedBall 0 1) z := by
  have hd (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      HasFDerivAt (diskSeries f) (complexRight (diskSeries (nextTrace f) w)) w :=
    (positive_series_deriv hs hp hw).hasFDerivAt.restrictScalars ℝ
  have hc := series_continuous hs hp
  obtain ⟨hs',hp'⟩ := trace_deriv_periodic hs hp
  have hc' := complexRight.continuous.comp_continuousOn (series_continuous hs' hp')
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [← hcl]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
    (convex_ball (0 : ℂ) 1) isOpen_ball
    (fun w hw ↦ (hc w (hcl.le hw)).mono ball_subset_closedBall) ?_
  apply ((hc' z hz).mono ball_subset_closedBall).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw using (hd w hw).fderiv.symm

/-- **正频率投影的闭盘光滑性**　若 $`f:\mathbb R\to\mathbb C` 是 $`2\pi` 周期
光滑函数，则 $`Y_f(z)=\sum_{k\ge0}\hat f(k)z^k` 在闭盘相对光滑。 -/
theorem positive_series_smooth (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π)) :
    ContDiffOn ℝ ∞ (diskSeries f) (closedBall 0 1) := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing f with
  | zero => simpa using series_continuous hs hp
  | succ m ih =>
    obtain ⟨hs',hp'⟩ := trace_deriv_periodic hs hp
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro z hz
    refine ⟨closedBall 0 1,by rw [insert_eq_of_mem hz];exact self_mem_nhdsWithin,
      by simp,fun w ↦ complexRight (diskSeries (nextTrace f) w),?_,?_⟩
    · exact fun _ hw ↦ positive_series_fderiv hs hp hw
    · exact complexRight.contDiff.comp_contDiffOn (ih hs' hp')

end GeometricAnalysis.NegativeLiouville
end

