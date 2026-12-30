module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Truncation
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 圆盘峰值的超水平截断
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

@[expose] def peak (s : Solution) (y : ℂ) (l : ℝ) (x : ℂ) :=
  s.u x - s.u y + 1 - (4 / l ^ 2) * ‖x-y‖ ^ 2

@[expose] def peakSet (s : Solution) (y : ℂ) (l k : ℝ) :=
  X ∩ ball y l ∩ {x | k < peak s y l x}

variable {s : Solution} {y : ℂ} {l k d : ℝ}

/-- **峰值辅助函数的正则性**　对圆盘弱解 $`s`、$`y\in\mathbb C`、$`\ell\in\mathbb R`，
$`w(x)=u(x)-u(y)+1-4|x-y|^2/\ell^2` 在闭盘每点附近为 $`C^1`。 -/
theorem peak_reg (s : Solution) (y : ℂ) (l : ℝ) : Test (peak s y l) :=
  fun x hx ↦ (((s.reg x hx).sub contDiffAt_const).add contDiffAt_const).sub
    (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ))

/-- **峰值超水平集的可测性**　对圆盘弱解 $`s`、$`y\in\mathbb C`、$`\ell,k\in\mathbb R`，
$`L_k=X\cap B_\ell(y)\cap\{w>k\}` 是 Borel 集。 -/
theorem peak_meas (s : Solution) (y : ℂ) (l k : ℝ) : MeasurableSet (peakSet s y l k) := by
  have h := ((peak_reg s y l).cont.preimage_isClosed_of_isClosed isClosed_closedBall
    (isClosed_Iic (a := k))).measurableSet
  have he : peakSet s y l k = (X ∩ ball y l) \ (X ∩ peak s y l ⁻¹' Iic k) :=
    Set.ext fun _ ↦ ⟨fun hx ↦ ⟨hx.1, fun h' ↦ (not_le.mpr hx.2) h'.2⟩,
      fun hx ↦ ⟨hx.1, lt_of_not_ge fun h' ↦ hx.2 ⟨hx.1.1, h'⟩⟩⟩
  rw [he]
  exact (measurableSet_closedBall.inter measurableSet_ball).diff h

/-- **峰值辅助函数的梯度**　对圆盘弱解 $`s`、$`y\in\mathbb C`、$`\ell\in\mathbb R`，
任意 $`x\in X` 满足 $`\nabla w(x)=\nabla u(x)-(8/\ell^2)(x-y)`。 -/
theorem peak_grad (s : Solution) (y : ℂ) (l : ℝ) {x : ℂ} (hx : x ∈ X) :
    ∇ (peak s y l) x = ∇ s.u x - (8 / l ^ 2) • (x - y) := by
  have hd := (((s.reg x hx).differentiableAt one_ne_zero).hasFDerivAt.sub_const
    (s.u y)).add_const 1
  have hq := (TauCeti.hasGradientAt_norm_sq_sub y x).hasFDerivAt
  have h := hd.sub (hq.const_smul (4 / l ^ 2))
  exact h.hasGradientAt.gradient.trans (by
    simp [gradient]; ring)

/-- **峰值截断的梯度局部化**

设 $`s` 是圆盘弱解，$`y\in\mathbb C`，$`\ell,d>0`，$`k\ge0`，
且 $`u\le u(y)+2` 于 $`X\cap\overline{B_\ell(y)}`。则存在测试函数 $`f`，
使 $`0\le f\le1` 于 $`X`，$`f=1` 于 $`L_{k+d}`，$`f=|\nabla f|=0`
于 $`X\setminus L_k` 且 $`d|\nabla f|^2\le 2\nabla w\cdot\nabla f` 于 $`X`。 -/
theorem peak_test (hl : 0 < l) (hd : 0 < d) (hk : 0 ≤ k)
    (hup : ∀ x ∈ X, dist x y ≤ l → s.u x ≤ s.u y + 2) :
    ∃ f : Scalar, Test f ∧ (∀ x ∈ X, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x ∈ peakSet s y l (k+d), f x = 1) ∧
      (∀ x ∈ X, x ∉ peakSet s y l k → f x = 0 ∧ ∇ f x = 0) ∧
      (∀ x ∈ X, d * ‖∇ f x‖ ^ 2 ≤ 2 * inner ℝ (∇ (peak s y l) x) (∇ f x)) := by
  let w := peak s y l
  let v (x : ℂ) := d⁻¹ * (w x - k)
  let f (x : ℂ) := if dist x y < l then truncStep (v x) else 0
  have hw : Test w := peak_reg s y l
  have hv : Test v := fun x hx ↦ contDiffAt_const.mul ((hw x hx).sub contDiffAt_const)
  obtain ⟨hc, hs⟩ := truncStep_spec
  have hr (x : ℂ) : ContinuousAt (fun z ↦ dist z y) x :=
    continuousAt_id.dist continuousAt_const
  have hz (x : ℂ) (hx : x ∈ X) (h : l ≤ dist x y) :
      f =ᶠ[𝓝 x] Function.const ℂ 0 := by
    rcases h.eq_or_lt with he | h'
    · have ht : w x < k := by
        have hb := hup x hx he.ge
        unfold w peak
        rw [← dist_eq_norm, ← he, div_mul_cancel₀ _ (by positivity)]
        linarith
      filter_upwards [(hw x hx).continuousAt.eventually_lt continuousAt_const ht] with z h'
      have he' : v z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h'.le)
      simp [f, ((hs (v z)).2.2.2.2.2.1 he').1]
    · filter_upwards [continuousAt_const.eventually_lt (hr x) h'] with z he
      exact ite_eq_right (not_lt.mpr he.le)
  have hin (x : ℂ) (h : dist x y < l) : f =ᶠ[𝓝 x] truncStep ∘ v := by
    filter_upwards [(hr x).eventually_lt continuousAt_const h] with z he
    exact ite_eq_left he
  have hg (x : ℂ) (hx : x ∈ X) (h : dist x y < l) :
      ∇ f x = (truncSlope (v x) * d⁻¹) • ∇ w x := by
    have hv' : HasFDerivAt v (d⁻¹ • fderiv ℝ w x) x :=
      (((hw x hx).differentiableAt one_ne_zero).hasFDerivAt.sub_const k).const_smul d⁻¹
    rw [(hin x h).gradient_eq, ((hs (v x)).2.2.1.comp_hasFDerivAt x hv').hasGradientAt.gradient]
    simp [gradient, mul_assoc]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases lt_or_ge (dist x y) l with h | h
    · exact (hc.contDiffAt.comp x (hv x hx)).congr_of_eventuallyEq (hin x h)
    · exact contDiffAt_const.congr_of_eventuallyEq (hz x hx h)
  · intro x _
    unfold f
    split
    · exact ⟨(hs _).1, (hs _).2.1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro x hx
    have ht : k + d < w x := hx.2
    have he : 1 ≤ v x := by
      unfold v; rw [inv_mul_eq_div, le_div_iff₀ hd]; linarith
    exact (ite_eq_left (mem_ball.mp hx.1.2)).trans ((hs _).2.2.2.2.2.2 he)
  · intro x hx hne
    rcases lt_or_ge (dist x y) l with h | h
    · have ht : w x ≤ k := le_of_not_gt fun h' ↦ hne ⟨⟨hx, mem_ball.mpr h⟩, h'⟩
      have he : v x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)
      obtain ⟨hf, hd'⟩ := (hs _).2.2.2.2.2.1 he
      rw [hg x hx h, hd', zero_mul, zero_smul]
      exact ⟨(ite_eq_left h).trans hf, rfl⟩
    · exact ⟨(hz x hx h).eq_of_nhds, (hz x hx h).gradient_eq.trans (gradient_const x 0)⟩
  · intro x hx
    rcases lt_or_ge (dist x y) l with h | h
    · change _ ≤ 2 * inner ℝ (∇ w x) _
      rw [← real_inner_self_eq_norm_sq, hg x hx h, real_inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, ← mul_assoc d, mul_left_comm d, mul_inv_cancel₀ hd.ne', mul_one]
      exact mul_le_mul_of_nonneg_right (hs _).2.2.2.2.1
        (mul_nonneg (mul_nonneg (hs _).2.2.2.1 (by positivity)) (sq_nonneg _))
    · rw [(hz x hx h).gradient_eq, gradient_const]
      simp

end GeometricAnalysis.NegativeLiouville
end
