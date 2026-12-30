module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Cap
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 圆盘上的单点零容量
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **单个环带截断的尺度无关能量界**

存在 $`C>0`，使得对任意 $`q\in\mathbb C` 和 $`d>0`，有测试函数 $`\chi`，
在 $`X` 上满足 $`0\le\chi\le1`，$`|x-q|\le d` 时 $`\chi(x)=1`，
$`|x-q|\ge2d` 时 $`\chi(x)=0`，并且 $`\int_D|\nabla\chi|^2\le C`。 -/
theorem capacity_layer :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℂ) (d : ℝ), 0 < d →
      ∃ χ : Scalar, Test χ ∧ (∀ x ∈ X, 0 ≤ χ x ∧ χ x ≤ 1 ∧
        (dist x q ≤ d → χ x = 1) ∧ (2*d ≤ dist x q → χ x = 0)) ∧
      (∫ x, ‖∇ χ x‖ ^ 2 ∂area) ≤ C := by
  obtain ⟨B, hB, hcut⟩ := exists_cutoff
  refine ⟨4 * π * B^2, by positivity, ?_⟩
  intro q d hd
  obtain ⟨χ, hχ, hc⟩ := hcut q d hd
  obtain ⟨hm, ha⟩ := cap_area q hd
  refine ⟨χ, hχ, fun x hx => ?_, ?_⟩
  · obtain ⟨h0, h1, hin, hout, _⟩ := hc x hx
    exact ⟨h0, h1, hin, hout⟩
  have hle : (∫ x, ‖∇ χ x‖ ^ 2 ∂area) ≤
      ∫ x, (cap q d).indicator (fun _ => (B/d)^2) x ∂area := by
    refine integral_mono_ae (int_area (hχ.grad.norm.pow 2)) ((integrable_const _).indicator hm) ?_
    have hD : ∀ᵐ x ∂area, x ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
    filter_upwards [hD] with x hx
    by_cases h : x ∈ cap q d
    · rw [indicator_of_mem h]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc _ h.1).2.2.2.2 2
    · have hd' : 2*d < dist x q := lt_of_not_ge
        fun hh => h ⟨ball_subset_closedBall hx, mem_closedBall.mpr hh⟩
      have hz : χ =ᶠ[𝓝 x] Function.const ℂ 0 := by
        have ht : ContinuousAt (fun y => dist y q) x := continuousAt_id.dist continuousAt_const
        filter_upwards [isOpen_ball.mem_nhds hx, continuousAt_const.eventually_lt ht hd']
          with y hy hy'
        exact (hc _ (ball_subset_closedBall hy)).2.2.2.1 hy'.le
      rw [indicator_of_notMem h, hz.gradient_eq, gradient_const]
      simp
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul] at hle
  refine hle.trans ((mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans_eq ?_)
  field_simp
  ring

/-- **多层环带截断的能量上界**

存在 $`C>0`，使任意 $`n\in\mathbb N`、$`q\in\mathbb C` 和 $`R>0` 都有
$`0<r<R` 及测试函数 $`f`，满足 $`0\le f\le n` 于 $`X`，
$`f=n` 于 $`X\cap\overline B_r(q)`，$`f=0` 于 $`X\setminus B_R(q)`，
且 $`\int_D|\nabla f|^2\le nC`。 -/
theorem capacity_layers :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (q : ℂ) (R : ℝ), 0 < R →
      ∃ (r : ℝ) (f : Scalar), 0 < r ∧ r < R ∧ Test f ∧
        (∀ x ∈ X, 0 ≤ f x ∧ f x ≤ n ∧ (dist x q ≤ r → f x = n) ∧
          (R ≤ dist x q → f x = 0)) ∧ (∫ x, ‖∇ f x‖ ^ 2 ∂area) ≤ n * C := by
  obtain ⟨C, hC, hcut⟩ := capacity_layer
  refine ⟨C, hC, ?_⟩
  intro n
  induction n with
  | zero =>
    intro q R hR
    refine ⟨R/2, Function.const ℂ 0, half_pos hR, half_lt_self hR,
      fun _ _ => contDiffAt_const, ?_, ?_⟩
    · simp
    · simp
  | succ n ih =>
    intro q R hR
    obtain ⟨χ, hχ, hc, he⟩ := hcut q (R/2) (half_pos hR)
    obtain ⟨r, f, hr, hr', hf, hs, hi⟩ := ih q (R/4) (by positivity)
    refine ⟨r, f + χ, hr, by linarith, fun x hx => (hf x hx).add (hχ x hx), ?_, ?_⟩
    · intro x hx
      obtain ⟨hf0, hf1, hfi, hfo⟩ := hs x hx
      obtain ⟨hc0, hc1, hci, hco⟩ := hc x hx
      rw [Pi.add_apply, Nat.cast_succ]
      refine ⟨add_nonneg hf0 hc0, add_le_add hf1 hc1, ?_, ?_⟩
      · intro h
        rw [hfi h, hci (by linarith)]
      · intro h
        rw [hfo (by linarith), hco (by linarith), add_zero]
    · have hD : ∀ᵐ x ∂area, x ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
      have hsplit : (∫ x, ‖∇ (f + χ) x‖ ^ 2 ∂area) =
          ∫ x, ‖∇ f x‖ ^ 2 + ‖∇ χ x‖ ^ 2 ∂area := by
        apply integral_congr_ae
        filter_upwards [hD] with x hx
        have hx' := ball_subset_closedBall hx
        rw [TauCeti.gradient_add ((hf x hx').differentiableAt one_ne_zero)
          ((hχ x hx').differentiableAt one_ne_zero)]
        have ht : ContinuousAt (fun y => dist y q) x := continuousAt_id.dist continuousAt_const
        rcases lt_or_ge (dist x q) (R/2) with hin | hout
        · have hz : χ =ᶠ[𝓝 x] Function.const ℂ 1 := by
            filter_upwards [isOpen_ball.mem_nhds hx, ht.eventually_lt continuousAt_const hin]
              with y hy hy'
            exact (hc _ (ball_subset_closedBall hy)).2.2.1 hy'.le
          rw [hz.gradient_eq, gradient_const]
          simp
        · have hz : f =ᶠ[𝓝 x] Function.const ℂ 0 := by
            have hfar : R/4 < dist x q := by linarith
            filter_upwards [isOpen_ball.mem_nhds hx, continuousAt_const.eventually_lt ht hfar]
              with y hy hy'
            exact (hs _ (ball_subset_closedBall hy)).2.2.2 hy'.le
          rw [hz.gradient_eq, gradient_const]
          simp
      have hif : Integrable (fun x => ‖∇ f x‖ ^ 2) area := int_area (hf.grad.norm.pow 2)
      have hiχ : Integrable (fun x => ‖∇ χ x‖ ^ 2) area := int_area (hχ.grad.norm.pow 2)
      rw [hsplit, integral_add hif hiχ, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add hi he

/-- **二维圆盘上单点的零容量**

对任意 $`q\in\mathbb C`、$`R,\varepsilon>0`，存在 $`0<r<R` 和测试函数
$`\eta`，使得 $`0\le\eta\le1` 于 $`X`，$`\eta=1` 于 $`X\cap\overline B_r(q)`，
$`\eta=0` 于 $`X\setminus B_R(q)`，且 $`\int_D|\nabla\eta|^2\le\varepsilon`。 -/
theorem capacity_cutoff (q : ℂ) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ (r : ℝ) (η : Scalar), 0 < r ∧ r < R ∧ Test η ∧
      (∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1 ∧ (dist x q ≤ r → η x = 1) ∧
        (R ≤ dist x q → η x = 0)) ∧ (∫ x, ‖∇ η x‖ ^ 2 ∂area) ≤ ε := by
  obtain ⟨C, hC, hcut⟩ := capacity_layers
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  have hp : 0 < (n : ℝ) := (div_pos hC he).trans hn
  obtain ⟨r, f, hr, hr', hf, hs, hi⟩ := hcut n q R hR
  refine ⟨r, (n : ℝ)⁻¹ • f, hr, hr', fun x hx => (hf x hx).const_smul (n : ℝ)⁻¹, ?_, ?_⟩
  · intro x hx
    obtain ⟨h0, h1, hin, hout⟩ := hs x hx
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    exact ⟨div_nonneg h0 hp.le, (div_le_one hp).mpr h1,
      fun h => by rw [hin h, div_self hp.ne'], fun h => by rw [hout h, zero_div]⟩
  · simp only [TauCeti.gradient_const_smul, conj_trivial, norm_smul, norm_inv,
      Real.norm_of_nonneg hp.le, mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans ?_
    rw [show (n : ℝ)⁻¹ ^ 2 * (n * C) = C / n by field_simp]
    exact (div_le_iff₀ hp).mpr (((div_lt_iff₀ he).mp hn).le.trans_eq (mul_comm _ _))

end GeometricAnalysis.NegativeLiouville
end
