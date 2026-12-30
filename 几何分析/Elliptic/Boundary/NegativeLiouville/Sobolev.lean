module

public import «几何分析».DiskAnalysis.Neumann
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.CriticalSobolev
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option doc.verso true

/-!
# 单位圆盘上的临界 Sobolev 估计

记 $`D=\{z\in\mathbb C:|z|<1\}`，$`|W|_D=|D\cap W|`，$`\bar f=|D|^{-1}\int_D f`。
以下 $`C^1(\overline D)` 指在每个闭盘点附近均为 $`C^1` 的实值函数。
-/

public noncomputable section

open Metric Filter MeasureTheory Set
open scoped Gradient ENNReal
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **圆盘上连续函数的可积性**

对任意赋范加法交换群 $`V` 及 $`f:\mathbb C\to V`，若 $`f` 在 $`\overline D`
上连续，则对所有 $`p\in[0,\infty]` 有 $`f\in L^p(D)`。 -/
theorem sobolev_disk_memLp {V : Type*} [NormedAddCommGroup V] {f : ℂ → V}
    (hf : ContinuousOn f (closedBall 0 1)) (p : ℝ≥0∞) : MemLp f p area := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    C (area_source.support.mono fun x hx ↦ hC x (mem_closedBall_zero_iff.mpr hx))

/-- **圆盘上光滑函数的临界 Sobolev–Poincaré 不等式**

存在 $`C\ge0`，使对所有 $`f\in C^1(\overline D)` 有
$`\int_D(f-\bar f)^2\le C(\int_D|\nabla f|)^2`。 -/
theorem disk_critical_sobolev :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℝ,
      (∀ x ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 f x) →
      (∫ x, (f x - ⨍ y, f y ∂area) ^ 2 ∂area) ≤ C * (∫ x, ‖∇ f x‖ ∂area) ^ 2 := by
  have hexp : (2 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ ℂ : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞)⁻¹ := by
    simpa only [Complex.finrank_real_complex, Nat.cast_ofNat, inv_one]
      using ENNReal.inv_two_add_inv_two
  obtain ⟨C,hC,hp⟩ := (TauCeti.W1p.exists_forall_ball_eLpNorm_value_sub_setAverage_le_iff
    (E := ℂ) (mu := volume) (p := 1) (q := 2) two_ne_zero ENNReal.ofNat_ne_top).2 hexp
  refine ⟨C.toReal ^ 2, sq_nonneg _, ?_⟩
  intro f hf
  have hv : MemLp f 1 area := sobolev_disk_memLp
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) _
  have hg : MemLp (∇ f) 1 area := sobolev_disk_memLp
    ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn
      (show ContinuousOn (fderiv ℝ f) (closedBall 0 1) from
        fun x hx ↦ ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt)) _
  obtain ⟨u,hu,hg'⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := ⟨ball (0 : ℂ) 1, isOpen_ball⟩) (p := 1)
    (fun x hx ↦ (hf x (ball_subset_closedBall hx)).contDiffWithinAt) hv hg
  change (TauCeti.W1p.gradient u : ℂ → ℂ) =ᵐ[area] ∇ f at hg'
  let a := ⨍ y, f y ∂area
  have he : (fun x ↦ TauCeti.W1p.value u x - ⨍ y, TauCeti.W1p.value u y ∂area)
      =ᵐ[area] fun x ↦ f x - a :=
    hu.mono fun _ hx ↦ congrArg₂ (· - ·) hx (average_congr hu)
  have h : eLpNorm (fun x ↦ f x - a) 2 area ≤ C * eLpNorm (∇ f) 1 area := by
    rw [← eLpNorm_congr_ae he, ← eLpNorm_congr_ae hg']
    exact hp 0 1 u
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hg.eLpNorm_ne_top) h
  rw [ENNReal.toReal_mul, toReal_eLpNorm, toReal_eLpNorm,
    lpNorm_one_eq_integral_norm hg.aestronglyMeasurable] at h'
  have hm : AEStronglyMeasurable (fun x ↦ f x - a) area :=
    hv.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hs := pow_le_pow_left₀ lpNorm_nonneg h' 2
  rw [mul_pow] at hs
  have heq := lpNorm_natCast_pow_eq_integral_norm_pow hm (n := 2) two_ne_zero
  simp only [Nat.cast_ofNat, Real.norm_eq_abs, sq_abs] at heq
  rw [heq] at hs
  exact hs

/-- **正面积零集上的均值控制**

对可测集 $`Z\subset\mathbb C`，若 $`|Z|_D>0`，则对所有 $`f\in L^2(D;\mathbb R)`
和 $`a\in\mathbb R`，只要 $`f=0` 在 $`Z\cap\overline D` 上成立，就有
$`\int_D f^2\le(2+2|D|/|Z|_D)\int_D(f-a)^2`。 -/
theorem disk_sq_le_centered {Z : Set ℂ} (hZ : MeasurableSet Z) (hz : 0 < area.real Z)
    {f : ℂ → ℝ} (hf : MemLp f 2 area)
    (hfZ : ∀ x ∈ closedBall (0 : ℂ) 1, x ∈ Z → f x = 0) (a : ℝ) :
    (∫ x, f x ^ 2 ∂area) ≤ (2 + 2 * area.real univ / area.real Z) *
      ∫ x, (f x - a) ^ 2 ∂area := by
  have hi : Integrable (fun x ↦ (f x - a) ^ 2) area :=
    (hf.sub (memLp_const a)).integrable_sq
  have ha : a ^ 2 ≤ (∫ x, (f x - a) ^ 2 ∂area) / area.real Z := by
    rw [le_div_iff₀ hz, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine le_trans (le_of_eq (setIntegral_congr_ae hZ ?_))
      (setIntegral_le_integral hi (ae_of_all _ fun x ↦ sq_nonneg _))
    filter_upwards [area_source.support] with x hx hxZ
    simp [hfZ x (mem_closedBall_zero_iff.mpr hx) hxZ]
  calc
    _ ≤ ∫ x, 2 * (f x - a) ^ 2 + 2 * a ^ 2 ∂area := by
      exact integral_mono hf.integrable_sq ((hi.const_mul _).add (integrable_const _))
        fun x ↦ by dsimp; nlinarith [sq_nonneg (f x - 2 * a)]
    _ = 2 * (∫ x, (f x - a) ^ 2 ∂area) + area.real univ * (2 * a ^ 2) := by
      rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul]
    _ ≤ 2 * (∫ x, (f x - a) ^ 2 ∂area) +
        area.real univ * (2 * ((∫ x, (f x - a) ^ 2 ∂area) / area.real Z)) := by
      gcongr
    _ = _ := by ring

/-- **圆盘上固定正面积零集的临界 Sobolev 不等式**

若 $`Z\subset\mathbb C` 可测且 $`|Z|_D>0`，则存在 $`C\ge0`，使对所有
$`f\in C^1(\overline D)`，若 $`f|_{Z\cap\overline D}=0`，则
$`\int_D f^2\le C(\int_D|\nabla f|)^2`。 -/
theorem disk_zero_set_sobolev {Z : Set ℂ} (hZ : MeasurableSet Z) (hz : 0 < area.real Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℝ,
      (∀ x ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 f x) →
      (∀ x ∈ closedBall (0 : ℂ) 1, x ∈ Z → f x = 0) →
      (∫ x, f x ^ 2 ∂area) ≤ C * (∫ x, ‖∇ f x‖ ∂area) ^ 2 := by
  obtain ⟨C,hC,hp⟩ := disk_critical_sobolev
  refine ⟨(2 + 2 * area.real univ / area.real Z) * C, by positivity, ?_⟩
  intro f hf hfZ
  have hv : MemLp f 2 area := sobolev_disk_memLp
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) _
  rw [mul_assoc]
  exact (disk_sq_le_centered hZ hz hv hfZ _).trans
    (mul_le_mul_of_nonneg_left (hp f hf) (by positivity))

/-- **圆盘上的超水平集面积估计**

若 $`Z\subset\mathbb C` 可测且 $`|Z|_D>0`，则存在 $`C\ge0`，使对所有
$`f\in C^1(\overline D)` 和可测集 $`L,H\subset\mathbb C`，若在闭盘上
$`f|_Z=0`、$`f|_H=1`、$`\nabla f|_{L^c}=0`，则
$`|H|_D\le C|L|_D\int_D|\nabla f|^2`。 -/
theorem disk_level_measure_le {Z : Set ℂ} (hZ : MeasurableSet Z) (hz : 0 < area.real Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → ℝ) (L H : Set ℂ),
      (∀ x ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 f x) →
      MeasurableSet L → MeasurableSet H →
      (∀ x ∈ closedBall (0 : ℂ) 1, x ∈ Z → f x = 0) →
      (∀ x ∈ closedBall (0 : ℂ) 1, x ∈ H → f x = 1) →
      (∀ x ∈ closedBall (0 : ℂ) 1, x ∉ L → ∇ f x = 0) →
      area.real H ≤ C * area.real L * (∫ x, ‖∇ f x‖ ^ 2 ∂area) := by
  obtain ⟨C,hC,hp⟩ := disk_zero_set_sobolev hZ hz
  refine ⟨C,hC,?_⟩
  intro f L H hf hL hH hfZ hfH hfL
  have hv : MemLp f 2 area := sobolev_disk_memLp
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) _
  have hg : MemLp (∇ f) 2 area := sobolev_disk_memLp
    ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn
      (show ContinuousOn (fderiv ℝ f) (closedBall 0 1) from
        fun x hx ↦ ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt)) _
  have h1 : area.real H ≤ ∫ x, f x ^ 2 ∂area := by
    calc
      _ = ∫ _ in H, (1 : ℝ) ∂area := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ x in H, f x ^ 2 ∂area := by
        refine setIntegral_congr_ae hH ?_
        filter_upwards [area_source.support] with x hx hxH
        simp [hfH x (mem_closedBall_zero_iff.mpr hx) hxH]
      _ ≤ _ := setIntegral_le_integral hv.integrable_sq (ae_of_all _ fun x ↦ sq_nonneg _)
  refine h1.trans ((hp f hf hfZ).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hi : Integrable (fun x ↦ ‖∇ f x‖ ^ 2) area := hg.norm.integrable_sq
  have he : (∫ x in L, ‖∇ f x‖ ∂area) = ∫ x, ‖∇ f x‖ ∂area := by
    rw [← integral_indicator hL]
    refine integral_congr_ae ?_
    filter_upwards [area_source.support] with x hx
    by_cases hxL : x ∈ L
    · exact indicator_of_mem hxL _
    · rw [indicator_of_notMem hxL, hfL x (mem_closedBall_zero_iff.mpr hx) hxL, norm_zero]
  rw [← he]
  exact (TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun x ↦ ‖∇ f x‖) L (measure_ne_top area _) hi.integrableOn).trans
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
      (ae_of_all _ fun x ↦ sq_nonneg _)) measureReal_nonneg)

end GeometricAnalysis.NegativeLiouville
