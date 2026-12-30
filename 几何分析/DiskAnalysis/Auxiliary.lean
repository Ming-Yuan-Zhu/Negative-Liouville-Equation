module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# 紧扰动的可逆性与 Li–Zhu 型积分
-/

set_option doc.verso true

public noncomputable section

open Filter Topology ContinuousLinearMap

namespace GeometricAnalysis.DiskTools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- 实 Banach 空间上恒等算子的紧扰动可逆性。
设 $`E` 为实 Banach 空间，$`D:E\to E` 为有界线性算子。
若 $`I-D` 紧且 $`\forall v\in E,\ Dv=0\Rightarrow v=0`，则 $`D` 是有界线性同构。 -/
theorem invertible_of_compact_defect (D : E →L[ℝ] E)
    (hK : IsCompactOperator (1 - D : E →L[ℝ] E))
    (hker : ∀ v, D v = 0 → v = 0) : D.IsInvertible := by
  rcases hK.hasEigenvalue_or_mem_resolventSet one_ne_zero with h | h
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have he : v - D v = v := by simpa using Module.End.mem_eigenspace_iff.mp hv.1
    exact (hv.2 (hker v (sub_eq_self.mp he))).elim
  · have hu : IsUnit D := by simpa [spectrum.mem_resolventSet_iff] using h
    obtain ⟨u, rfl⟩ := hu
    exact ⟨ContinuousLinearEquiv.ofUnit u, rfl⟩

end GeometricAnalysis.DiskTools
end

set_option doc.verso false

public noncomputable section

namespace GeometricAnalysis.LiZhu

open MeasureTheory Topology Filter Set Real

/-- 标准二次分母的平方倒数在实轴上的积分。 -/
theorem integral_inv_sq_one_add_sq :
    (∫ x : ℝ, ((1 + x ^ 2) ^ 2)⁻¹) = π / 2 := by
  let g := fun x : ℝ ↦ x / (1 + x ^ 2)
  let w := fun x : ℝ ↦ ((1 + x ^ 2) ^ 2)⁻¹
  have hw : Integrable w := by
    refine integrable_inv_one_add_sq.mono' (by unfold w; fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ w x by unfold w; positivity)]
    change ((1 + x ^ 2) ^ 2)⁻¹ ≤ (1 + x ^ 2)⁻¹
    exact inv_anti₀ (by positivity) (le_self_pow₀ (by simp [sq_nonneg]) (by norm_num))
  have hder (x : ℝ) : HasDerivAt g (2 * w x - (1 + x ^ 2)⁻¹) x := by
    have h : 1 + x ^ 2 ≠ 0 := by positivity
    convert (hasDerivAt_id' x).fun_div (((hasDerivAt_id' x).fun_pow 2).const_add 1) h using 1
    unfold w
    norm_num
    field_simp
    ring
  have ht : Tendsto g atTop (𝓝 0) := by
    apply squeeze_zero' _ _ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop 0] with x hx
      dsimp [g]
      positivity
    · filter_upwards [eventually_gt_atTop 0] with x hx
      dsimp [g]
      field_simp
      linarith
  have hb : Tendsto g atBot (𝓝 0) := by
    simpa [g, Function.comp_def, neg_div] using (ht.comp tendsto_neg_atBot_atTop).neg
  have h := integral_of_hasDerivAt_of_tendsto hder
    ((hw.const_mul 2).sub integrable_inv_one_add_sq) hb ht
  rw [integral_sub (hw.const_mul 2) integrable_inv_one_add_sq, integral_const_mul,
    integral_univ_inv_one_add_sq] at h
  change (∫ x, w x) = π / 2
  linarith

/-- 任意正尺度、任意中心的水平切片积分公式。 -/
theorem integral_div_sq_add_sq_sq {a : ℝ} (ha : 0 < a) (b k : ℝ) :
    (∫ x : ℝ, k / (a ^ 2 + (x - b) ^ 2) ^ 2) = k * π / (2 * a ^ 3) := by
  let w := fun x : ℝ ↦ ((1 + x ^ 2) ^ 2)⁻¹
  have he (x : ℝ) : k / (a ^ 2 + (x - b) ^ 2) ^ 2 = k / a ^ 4 * w ((x - b) / a) := by
    unfold w
    field_simp
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ w (x / a)) b,
    Measure.integral_comp_div w, abs_of_pos ha, smul_eq_mul]
  unfold w
  rw [integral_inv_sq_one_add_sq]
  field_simp

end GeometricAnalysis.LiZhu
end
