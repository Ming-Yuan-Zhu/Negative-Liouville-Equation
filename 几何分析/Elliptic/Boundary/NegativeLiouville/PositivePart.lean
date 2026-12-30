module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.BoundaryPeak
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

set_option doc.verso true

/-!
# 到圆周的距离与正部的积分界
-/

public noncomputable section
open Filter Metric Set Real MeasureTheory
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **到圆周距离的对数可积性**　
在单位圆盘 $`D\subset\mathbb C` 上有 $`\log(1-|z|)\in L^1(D)`。 -/
theorem integrable_log_boundary_distance :
    Integrable (fun x : ℂ ↦ log (1 - ‖x‖)) area := by
  have h : IntervalIntegrable (fun r : ℝ ↦ log (1-r)) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  apply (integrableOn_fun_norm_addHaar volume (f := fun r : ℝ ↦ log (1-r))).mpr
  simp only [smul_eq_mul]
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
  exact h.continuousOn_mul (by fun_prop)

/-- **负曲率解正部的点态上界**　
设 $`s=(K,h,u)` 是圆盘弱解，$`c>0` 且在闭盘 $`X` 上满足 $`|K|\ge c`。
对每个 $`z\in D`，有
$`\max(u(z),0)\le 2|\log\sqrt{8/c}|+2|\log(1-|z|)|`。 -/
theorem positive_part_le (s : Solution) {c : ℝ} (hc : 0 < c)
    (hk : ∀ x ∈ X, c ≤ |s.K x|) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    max (s.u z) 0 ≤ 2 * |log √(8/c)| + 2 * |log (1 - ‖z‖)| := by
  obtain ⟨y,hy,_,hd⟩ := boundary_near_level s hc hk (ball_subset_closedBall hz)
  have h : 1 - ‖z‖ ≤ √(8/c) * exp (-s.u z / 2) := by
    apply le_trans _ hd
    rw [dist_eq_norm,← mem_sphere_zero_iff_norm.mp hy]
    exact norm_sub_norm_le _ _
  have hl := log_le_log (sub_pos.mpr (mem_ball_zero_iff.mp hz)) h
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at hl
  refine max_le ?_ (by positivity)
  linarith only [hl, le_abs_self (log √(8/c)), neg_le_abs (log (1 - ‖z‖))]

/-- **圆盘解列正部的统一积分上界**　
若圆盘弱解列 $`s_n=(K_n,h_n,u_n)` 满足 $`K_n\to K<0` 于 $`C^1(X)`
且 $`h_n\to h>0` 于 $`C^1(Y)`，则存在 $`C\in\mathbb R`，使充分大的
$`n` 均有 $`\int_D\max(u_n,0)\,dA\le C`。 -/
theorem Converges.positivePart {s : ℕ → Solution} {K h : Scalar} (cv : Converges s K h) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (∫ x, max ((s n).u x) 0 ∂area) ≤ C := by
  obtain ⟨c,_,hc,_,hcoeff⟩ := cv.bounds
  let F (x : ℂ) := 2 * |log √(8/c)| + 2 * |log (1 - ‖x‖)|
  have hi : Integrable F area := (integrable_const _).add
    (integrable_log_boundary_distance.abs.const_mul 2)
  refine ⟨∫ x, F x ∂area,?_⟩
  filter_upwards [hcoeff] with n hn
  have hcont := (s n).reg.cont
  refine integral_mono_ae (int_area (hcont.sup continuousOn_const)) hi ?_
  filter_upwards [show ∀ᵐ x ∂area, x ∈ ball (0 : ℂ) 1 from
    ae_restrict_mem measurableSet_ball] with x hx
  exact positive_part_le (s n) hc (fun z hz ↦ (hn.1 z hz).1) hx

end GeometricAnalysis.NegativeLiouville
end
