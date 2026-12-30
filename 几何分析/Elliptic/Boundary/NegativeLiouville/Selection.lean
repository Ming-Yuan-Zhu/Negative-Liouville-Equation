module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 爆破峰的选取与圆盘截断
-/

public noncomputable section
open Filter Metric Set Real
open scoped Topology Gradient

namespace GeometricAnalysis.NegativeLiouville

/-- **同一爆破列上的近似峰选取**

设 $`s=(K_n,h_n,u_n)` 为圆盘弱解列，$`p\in S(s)`。存在
$`y_n\in X`，$`R_n>0`，$`a_n\in\mathbb R`，令 $`\lambda_n=e^{-u_n(y_n)/2}`，
则 $`y_n\to p`，$`u_n(y_n)\to+\infty`，$`\lambda_n\to0`，
$`R_n\to+\infty`，$`a_n\to0`，并且对充分大的 $`n` 及所有
$`x\in X\cap\overline B_{R_n\lambda_n}(y_n)`，有 $`u_n(x)\le u_n(y_n)+a_n`。 -/
theorem select_peak_sharp {s : ℕ → Solution} {p : ℂ} (hp : p ∈ S s) :
    ∃ y : ℕ → ℂ, ∃ R a : ℕ → ℝ, (∀ n, y n ∈ X) ∧ Tendsto y atTop (𝓝 p) ∧
      Tendsto (fun n => (s n).u (y n)) atTop atTop ∧
      Tendsto (fun n => exp (-(s n).u (y n) / 2)) atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ (∀ n, 0 < R n) ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x ∈ X, dist x (y n) ≤ R n * exp (-(s n).u (y n) / 2) →
        (s n).u x ≤ (s n).u (y n) + a n := by
  obtain ⟨_, z, hz, hzp, hhigh⟩ := hp
  let w (n : ℕ) (x : ℂ) := exp (-(s n).u x / 2)
  let ε (n : ℕ) := exp (-(s n).u (z n) / 6)
  let R (n : ℕ) := exp ((s n).u (z n) / 6)
  let F (n : ℕ) (x : ℂ) := w n x + ε n ^ 2 * dist x (z n)
  have he (n) : 0 < ε n := exp_pos _
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hhigh).atBot_div_const
      (by norm_num : (0 : ℝ) < 6))
  have hR : Tendsto R atTop atTop :=
    tendsto_exp_atTop.comp (hhigh.atTop_div_const (by norm_num : (0 : ℝ) < 6))
  have hmin (n : ℕ) : ∃ y ∈ X, IsMinOn (F n) X y := by
    have hw : ContinuousOn (w n) X := ((s n).reg.cont.neg.div_const 2).rexp
    exact (isCompact_closedBall _ _).exists_isMinOn ⟨z n, hz n⟩
      (hw.add (continuousOn_const.mul ((continuous_id.dist continuous_const).continuousOn)))
  choose y hy hm using hmin
  have hcomp (n : ℕ) : w n (y n) + ε n ^ 2 * dist (y n) (z n) ≤ w n (z n) := by
    simpa [F] using (show F n (y n) ≤ F n (z n) from hm n (hz n))
  have hnear (n : ℕ) : dist (y n) (z n) ≤ ε n := by
    apply le_of_mul_le_mul_left _ (pow_pos (he n) 2)
    have heq : w n (z n) = ε n ^ 2 * ε n := by
      unfold w ε
      rw [sq, ← exp_add, ← exp_add]
      ring_nf
    exact (le_add_of_nonneg_left (exp_pos _).le).trans ((hcomp n).trans_eq heq)
  have hyp : Tendsto y atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle _ (z n) _).trans (add_le_add (hnear n) le_rfl)) ?_
    simpa using hε.add (tendsto_iff_dist_tendsto_zero.mp hzp)
  have htop : Tendsto (fun n => (s n).u (y n)) atTop atTop := by
    apply tendsto_atTop_mono _ hhigh
    intro n
    have h := (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) dist_nonneg)).trans (hcomp n)
    have := exp_le_exp.mp h
    change -(s n).u (y n) / 2 ≤ -(s n).u (z n) / 2 at this
    linarith
  have ha : Tendsto (fun n => -2 * log (1 - ε n)) atTop (𝓝 0) := by
    simpa using ((hε.const_sub 1).log (by norm_num)).const_mul (-2)
  refine ⟨y, R, _, hy, hyp, htop, tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp htop).atBot_div_const (by norm_num : (0 : ℝ) < 2)),
    hR, fun _ => exp_pos _, ha, ?_⟩
  filter_upwards [hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  intro x hx hd
  have hi : w n (y n) + ε n ^ 2 * dist (y n) (z n) ≤
      w n x + ε n ^ 2 * dist x (z n) := hm n hx
  have hj := mul_le_mul_of_nonneg_left
    ((dist_triangle x (y n) (z n)).trans (add_le_add hd le_rfl)) (sq_nonneg (ε n))
  have heq : ε n * R n = 1 := by
    unfold ε R
    rw [← exp_add, show -(s n).u (z n) / 6 + (s n).u (z n) / 6 = 0 by ring, exp_zero]
  change ε n ^ 2 * _ ≤ ε n ^ 2 * (R n * w n (y n) + _) at hj
  have hk : (1 - ε n) * w n (y n) ≤ w n x := by
    linarith only [hi, hj, congrArg (fun t => ε n * t * w n (y n)) heq]
  have hp' : 0 < 1 - ε n := sub_pos.mpr hn
  unfold w at hk
  rw [← exp_log hp', ← exp_add, exp_le_exp] at hk
  linarith

/-- **同一爆破列上的有界重标度**

若圆盘弱解列 $`s=(K_n,h_n,u_n)` 满足 $`p\in S(s)`，则存在 $`y_n\in X` 和
$`R_n>0` 使得 $`y_n\to p`，$`u_n(y_n)\to+\infty`，$`\lambda_n=e^{-u_n(y_n)/2}\to0`，
$`R_n\to+\infty`。对充分大的 $`n` 和每个
$`x\in X\cap\overline B_{R_n\lambda_n}(y_n)` 有 $`u_n(x)\le u_n(y_n)+2`。 -/
theorem select_peak {s : ℕ → Solution} {p : ℂ} (hp : p ∈ S s) :
    ∃ y : ℕ → ℂ, ∃ R : ℕ → ℝ, (∀ n, y n ∈ X) ∧ Tendsto y atTop (𝓝 p) ∧
      Tendsto (fun n => (s n).u (y n)) atTop atTop ∧
      Tendsto (fun n => exp (-(s n).u (y n) / 2)) atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ (∀ n, 0 < R n) ∧
      ∀ᶠ n in atTop, ∀ x ∈ X, dist x (y n) ≤ R n * exp (-(s n).u (y n) / 2) →
        (s n).u x ≤ (s n).u (y n) + 2 := by
  obtain ⟨y, R, a, hy, hyp, ht, hscale, hR, hpos, ha, hbound⟩ := select_peak_sharp hp
  refine ⟨y, R, hy, hyp, ht, hscale, hR, hpos, ?_⟩
  filter_upwards [hbound, ha.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))] with n hn hb
  exact fun x hx hd => (hn x hx hd).trans (add_le_add le_rfl hb.le)

/-- **统一梯度控制的圆盘截断**

存在 $`C>0`，使得每个 $`y\in\mathbb C`、$`d>0` 都有测试函数 $`\eta`，
对所有 $`x\in X` 满足 $`0\le\eta(x)\le1` 和 $`|\nabla\eta(x)|\le C/d`，
在 $`|x-y|\le d` 时为 $`1`，在 $`|x-y|\ge2d` 时为 $`0`。 -/
theorem exists_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℂ) (d : ℝ), 0 < d → ∃ η : Scalar, Test η ∧
      ∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1 ∧ (dist x y ≤ d → η x = 1) ∧
        (2 * d ≤ dist x y → η x = 0) ∧ ‖∇ η x‖ ≤ C / d := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hφ : ContDiff ℝ 1 φ := φ.contDiff
  obtain ⟨C, hC⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hφ.continuous_fderiv one_ne_zero)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y d hd => ?_⟩
  let L : ℂ → ℂ := fun z => d⁻¹ • (z - y)
  have hL : ContDiff ℝ 1 L := (contDiff_id.sub contDiff_const).const_smul _
  refine ⟨φ ∘ L, fun x _ => (hφ.comp hL).contDiffAt, fun x _ => ⟨φ.nonneg, φ.le_one, ?_, ?_, ?_⟩⟩
  · intro hx
    apply φ.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right]
    change ‖d⁻¹ • (x - y)‖ ≤ (1 : ℝ)
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg hd.le, ← div_eq_inv_mul, div_le_one hd,
      ← dist_eq_norm]
  · intro hx
    apply φ.zero_of_le_dist
    rw [dist_zero_right]
    change (2 : ℝ) ≤ ‖d⁻¹ • (x - y)‖
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg hd.le, ← div_eq_inv_mul, le_div_iff₀ hd,
      ← dist_eq_norm]
  · have hderiv : HasFDerivAt L (d⁻¹ • ContinuousLinearMap.id ℝ ℂ) x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul d⁻¹
    rw [TauCeti.norm_gradient_eq_norm_fderiv, fderiv_comp x
      (hφ.differentiable one_ne_zero _) hderiv.differentiableAt, hderiv.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le, ContinuousLinearMap.norm_id,
      mul_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (inv_nonneg.mpr hd.le)

end GeometricAnalysis.NegativeLiouville
end
