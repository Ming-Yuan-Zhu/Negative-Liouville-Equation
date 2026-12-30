module

public import «几何分析».DiskAnalysis.Neumann

set_option doc.verso true

/-!
# 外部指数面积的逐层估计

记 $`D=B_1(0)\subset\mathbb C`。对 $`u:\mathbb C\to\mathbb R`，
$`E\subset\mathbb C` 和 $`k\in\mathbb R`，令
$`F_k=\int_{D\cap E}e^{\min(u,k)}`，$`m_k=|D\cap E\cap\{u>k\}|`。
-/

public noncomputable section

open MeasureTheory Real Filter Set Metric
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

@[expose] def levelArea (u : ℂ → ℝ) (E : Set ℂ) (k : ℝ) : ℝ :=
  ∫ x in E, exp (min (u x) k) ∂area

/-- **截断面积密度的可积性**

任意 $`u:\mathbb C\to\mathbb R` 在 $`\overline D` 上连续时，
对所有 $`k\in\mathbb R`，$`e^{\min(u,k)}\in L^1(D)`。 -/
theorem integrable_level {u : ℂ → ℝ} (hu : ContinuousOn u (closedBall (0 : ℂ) 1))
    (k : ℝ) : Integrable (fun x => exp (min (u x) k)) area := by
  have hm : ContinuousOn (fun x => min (u x) k) (closedBall (0 : ℂ) 1) :=
    (continuous_id.inf (continuous_const (y := k))).comp_continuousOn hu
  exact (hm.rexp.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)
    (μ := volume)).mono_set ball_subset_closedBall

/-- **相邻截断面积之差**

若 $`u:\mathbb C\to\mathbb R` 在 $`\overline D` 上连续，
则对任意 $`E\subset\mathbb C`、$`k\in\mathbb R`，
有 $`F_{k+1}\le F_k+(e-1)e^k m_k`。 -/
theorem levelArea_succ {u : ℂ → ℝ} (hu : ContinuousOn u (closedBall (0 : ℂ) 1))
    (E : Set ℂ) (k : ℝ) :
    levelArea u E (k + 1) ≤ levelArea u E k +
      (exp 1 - 1) * (exp k * area.real (E ∩ {x | k < u x})) := by
  let T := ball (0 : ℂ) 1 ∩ u ⁻¹' Ioi k
  have ht : MeasurableSet T :=
    ((hu.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Ioi).measurableSet
  have hm : area.real (E ∩ T) ≤ area.real (E ∩ {x | k < u x}) :=
    measureReal_mono (inter_subset_inter_right E inter_subset_right)
  let c := (exp 1 - 1) * exp k
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr (one_le_exp zero_le_one)) (exp_pos k).le
  have hf : Integrable (fun x => exp (min (u x) k)) (area.restrict E) :=
    (integrable_level hu k).restrict
  have hg : Integrable (T.indicator (fun _ => c)) (area.restrict E) :=
    (integrable_const c).indicator ht
  have hp : ∀ᵐ x ∂area.restrict E,
      exp (min (u x) (k + 1)) ≤ exp (min (u x) k) + T.indicator (fun _ => c) x := by
    have hb : ∀ᵐ x ∂area, x ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
    filter_upwards [ae_restrict_of_ae hb] with x hx
    by_cases h : k < u x
    · rw [indicator_of_mem (show x ∈ T from ⟨hx, h⟩), min_eq_right h.le]
      calc
        _ ≤ exp (k + 1) := exp_le_exp.mpr (min_le_right _ _)
        _ = _ := by rw [exp_add]; dsimp [c]; ring
    · have hl := le_of_not_gt h
      rw [indicator_of_notMem (show x ∉ T from fun hh => h hh.2), add_zero,
        min_eq_left hl, min_eq_left (by linarith : u x ≤ k + 1)]
  unfold levelArea
  refine (integral_mono_ae (integrable_level hu (k + 1)).restrict (hf.add hg) hp).trans ?_
  rw [integral_add' hf hg, setIntegral_indicator ht, setIntegral_const, smul_eq_mul]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right hm hc).trans_eq ?_
  dsimp [c]
  ring

/-- **两项实数递推的一致上界**

设 $`F,J:\mathbb R\to\mathbb R`，$`b,M,\delta\in\mathbb R`，$`C\ge0`。
若 $`F_b+2(e-1)J_b\le M`，$`C(\delta+M)\le1/2` 且对每个
$`k\ge b` 有 $`J_k\ge0`，$`F_{k+1}\le F_k+(e-1)J_k` 和
$`J_{k+1}\le C(\delta+F_k)J_k`，则对所有 $`j\in\mathbb N`，
$`F_{b+j}+2(e-1)J_{b+j}\le M`。 -/
theorem level_iteration {F J : ℝ → ℝ} {b M δ C : ℝ}
    (hc : 0 ≤ C) (hi : F b + 2 * (exp 1 - 1) * J b ≤ M)
    (hs : C * (δ + M) ≤ 1 / 2)
    (hj : ∀ k, b ≤ k → 0 ≤ J k)
    (hf : ∀ k, b ≤ k → F (k + 1) ≤ F k + (exp 1 - 1) * J k)
    (hstep : ∀ k, b ≤ k → J (k + 1) ≤ C * (δ + F k) * J k) (j : ℕ) :
    F (b + j) + 2 * (exp 1 - 1) * J (b + j) ≤ M := by
  induction j with
  | zero => simpa using hi
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc b]
    let k := b + (j : ℝ)
    have hk : b ≤ k := le_add_of_nonneg_right (Nat.cast_nonneg j)
    have he : 0 ≤ 2 * (exp 1 - 1) :=
      mul_nonneg zero_le_two (sub_nonneg.mpr (one_le_exp zero_le_one))
    have hF : F k ≤ M := (le_add_of_nonneg_right (mul_nonneg he (hj k hk))).trans ih
    have hC := (mul_le_mul_of_nonneg_left (add_le_add_right hF δ) hc).trans hs
    have hJ := (hstep k hk).trans (mul_le_mul_of_nonneg_right hC (hj k hk))
    refine (add_le_add (hf k hk) (mul_le_mul_of_nonneg_left hJ he)).trans ?_
    convert ih using 1
    dsimp [k]
    ring

/-- **由超水平集递推得到指数面积上界**

设 $`u:\mathbb C\to\mathbb R` 在 $`\overline D` 上连续，
$`E\subset\mathbb C` 可测，$`b,\delta\in\mathbb R`，$`C\ge0`。
若 $`eC(\delta+(2e-1)|D\cap E|e^b)\le1/2` 且对所有 $`k\ge b`
成立 $`m_{k+1}\le C(\delta+F_k)m_k`，则
$`\int_{D\cap E}e^u\le(2e-1)|D\cap E|e^b`。 -/
theorem iteration_on {u : ℂ → ℝ} {E : Set ℂ} {b δ C : ℝ}
    (hu : ContinuousOn u (closedBall (0 : ℂ) 1)) (hE : MeasurableSet E)
    (hc : 0 ≤ C)
    (hs : exp 1 * C * (δ + (2 * exp 1 - 1) * area.real E * exp b) ≤ 1 / 2)
    (hstep : ∀ k : ℝ, b ≤ k → area.real (E ∩ {x | k + 1 < u x}) ≤
      C * (δ + levelArea u E k) * area.real (E ∩ {x | k < u x})) :
    (∫ x in E, exp (u x) ∂area) ≤ (2 * exp 1 - 1) * area.real E * exp b := by
  let J := fun k : ℝ => exp k * area.real (E ∩ {x | k < u x})
  have he : 0 ≤ 2 * (exp 1 - 1) :=
    mul_nonneg zero_le_two (sub_nonneg.mpr (one_le_exp zero_le_one))
  have hj (k : ℝ) : 0 ≤ J k := mul_nonneg (exp_pos k).le measureReal_nonneg
  have hF : levelArea u E b ≤ area.real E * exp b := by
    refine (setIntegral_mono_on (integrable_level hu b).restrict
      (integrable_const (exp b)) hE fun x _ => exp_le_exp.mpr (min_le_right _ b)).trans ?_
    rw [setIntegral_const, smul_eq_mul]
  have hJ : J b ≤ area.real E * exp b :=
    (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (exp_pos b).le).trans_eq
      (mul_comm _ _)
  have hi : levelArea u E b + 2 * (exp 1 - 1) * J b ≤
      (2 * exp 1 - 1) * area.real E * exp b := by
    refine (add_le_add hF (mul_le_mul_of_nonneg_left hJ he)).trans_eq ?_
    ring
  have hr (k : ℝ) (hk : b ≤ k) :
      J (k + 1) ≤ exp 1 * C * (δ + levelArea u E k) * J k := by
    refine (mul_le_mul_of_nonneg_left (hstep k hk) (exp_pos (k + 1)).le).trans_eq ?_
    rw [exp_add]
    dsimp [J]
    ring
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hu
  obtain ⟨j, hmax⟩ := exists_nat_gt (M - b)
  have hbound := level_iteration (F := levelArea u E) (J := J)
    (mul_nonneg (exp_pos _).le hc) hi hs (fun k _ => hj k)
    (fun k _ => levelArea_succ hu E k) hr j
  refine le_trans ?_ ((le_add_of_nonneg_right (mul_nonneg he (hj _))).trans hbound)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae area_source.support] with x hx
  have hle := (le_abs_self (u x)).trans (hM x (mem_closedBall_zero_iff.mpr hx))
  rw [min_eq_left (by linarith : u x ≤ b + (j : ℝ))]

/-- **由超水平集递推得到指数面积上界**

设 $`u:\mathbb C\to\mathbb R` 在 $`\overline D` 上连续，
$`E\subset\mathbb C` 可测，$`b,\delta\in\mathbb R`，$`C\ge0`。
若 $`eC(\delta+(2e-1)|D|e^b)\le1/2` 且对所有 $`k\ge b`
成立 $`m_{k+1}\le C(\delta+F_k)m_k`，则
$`\int_{D\cap E}e^u\le(2e-1)|D|e^b`。 -/
theorem iteration {u : ℂ → ℝ} {E : Set ℂ} {b δ C : ℝ}
    (hu : ContinuousOn u (closedBall (0 : ℂ) 1)) (hE : MeasurableSet E)
    (hc : 0 ≤ C)
    (hs : exp 1 * C * (δ + (2 * exp 1 - 1) * area.real univ * exp b) ≤ 1 / 2)
    (hstep : ∀ k : ℝ, b ≤ k → area.real (E ∩ {x | k + 1 < u x}) ≤
      C * (δ + levelArea u E k) * area.real (E ∩ {x | k < u x})) :
    (∫ x in E, exp (u x) ∂area) ≤ (2 * exp 1 - 1) * area.real univ * exp b := by
  have hab : (2 * exp 1 - 1) * area.real E * exp b ≤
      (2 * exp 1 - 1) * area.real univ * exp b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ E))
      (by linarith [one_le_exp (show (0:ℝ) ≤ 1 by norm_num)])) (exp_pos _).le
  exact (iteration_on hu hE hc ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hab)
    (mul_nonneg (exp_pos 1).le hc)).trans hs) hstep).trans hab

end GeometricAnalysis.NegativeLiouville
end
