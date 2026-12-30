module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Selection
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option doc.verso true

/-!
# 峰值尺度上的加权截断能量
-/

public noncomputable section
open Filter Metric Set Real MeasureTheory
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **由面积控制截断的加权能量**

存在 $`C>0`，对任意圆盘弱解 $`s=(K,h,u)`、$`y\in\mathbb C` 和 $`d>0`，
存在测试函数 $`\eta`。在 $`X` 上，$`0\le\eta\le1`，$`|\nabla\eta|\le C/d`，
$`|x-y|\le d` 时 $`\eta(x)=1`，$`|x-y|\ge2d` 时 $`\eta(x)=0`。并且
$`\int_D e^{u/2}|\nabla\eta|^2\le(C/d)(\int_D e^u+1)`。 -/
theorem cutoff_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Solution) (y : ℂ) (d : ℝ), 0 < d →
      ∃ η : Scalar, Test η ∧
      (∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1 ∧ (dist x y ≤ d → η x = 1) ∧
        (2 * d ≤ dist x y → η x = 0) ∧ ‖∇ η x‖ ≤ C / d) ∧
      (∫ x, exp (s.u x / 2) * ‖∇ η x‖ ^ 2 ∂area) ≤ C / d * (s.volumeOn X + 1) := by
  obtain ⟨B, hB, hcut⟩ := exists_cutoff
  let C := max B (max (B ^ 2) (4 * π * B ^ 2))
  have hBC : B ≤ C := le_max_left _ _
  have hsq : B ^ 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hpi : 4 * π * B ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hB.trans_le hBC, fun s y d hd => ?_⟩
  obtain ⟨η, ht, hη⟩ := hcut y d hd
  refine ⟨η, ht, fun x hx => ?_, ?_⟩
  · obtain ⟨ha, hb, hu, hv, hg⟩ := hη x hx
    exact ⟨ha, hb, hu, hv, hg.trans (div_le_div_of_nonneg_right hBC hd.le)⟩
  let U := closedBall y (2 * d)
  have hU : MeasurableSet U := measurableSet_closedBall
  have harea : area.real U ≤ π * (2 * d) ^ 2 := by
    rw [area, measureReal_restrict_apply hU]
    exact (measureReal_mono inter_subset_left measure_closedBall_lt_top.ne).trans_eq
      (Complex.volume_real_closedBall y (by positivity))
  have hi : Integrable (fun x => exp (s.u x / 2) * ‖∇ η x‖ ^ 2) area :=
    int_area ((s.reg.cont.div_const 2).rexp.mul (ht.grad.norm.pow 2))
  have h1 := (int_area s.reg.cont.rexp).const_mul (B ^ 2 / d)
  have h2 : Integrable (U.indicator (fun _ => B ^ 2 / d ^ 3)) area :=
    (integrable_const _).indicator hU
  have hm : (∫ x, exp (s.u x / 2) * ‖∇ η x‖ ^ 2 ∂area) ≤
      ∫ x, B ^ 2 / d * exp (s.u x) + U.indicator (fun _ => B ^ 2 / d ^ 3) x ∂area := by
    refine integral_mono_ae hi (h1.add h2) ?_
    have hD : ∀ᵐ x ∂area, x ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
    filter_upwards [hD] with x hx
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu]
      have hg := (hη x (ball_subset_closedBall hx)).2.2.2.2
      have he : exp (s.u x / 2) ≤ d * exp (s.u x) + 1 / d := by
        rw [show exp (s.u x) = exp (s.u x / 2) ^ 2 by rw [sq, ← exp_add, add_halves]]
        field_simp
        nlinarith [sq_nonneg (d * exp (s.u x / 2) - 1), mul_pos hd (exp_pos (s.u x / 2))]
      refine (mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) hg 2) (sq_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
    · have hz : η =ᶠ[𝓝 x] Function.const ℂ 0 := by
        have hoc : IsClosed U := isClosed_closedBall
        filter_upwards [isOpen_ball.mem_nhds hx, hoc.isOpen_compl.mem_nhds hu] with z hz hz'
        exact (hη z (ball_subset_closedBall hz)).2.2.2.1 (lt_of_not_ge
          (fun h => hz' (mem_closedBall.mpr h))).le
      rw [hz.gradient_eq, gradient_const, indicator_of_notMem hu]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero]
      positivity
  rw [integral_add h1 h2, integral_const_mul, integral_indicator hU, setIntegral_const,
    smul_eq_mul] at hm
  rw [Solution.volumeOn, Measure.restrict_eq_self_of_ae_mem area_mem, mul_add, mul_one]
  refine hm.trans (add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hsq hd.le) (integral_nonneg fun _ => (exp_pos _).le)) ?_)
  refine (mul_le_mul_of_nonneg_right harea (by positivity : 0 ≤ B ^ 2 / d ^ 3)).trans ?_
  convert div_le_div_of_nonneg_right hpi hd.le using 1
  field_simp
  ring

end GeometricAnalysis.NegativeLiouville
end
