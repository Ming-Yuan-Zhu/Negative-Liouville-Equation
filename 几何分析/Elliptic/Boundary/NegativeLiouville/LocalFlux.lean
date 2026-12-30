module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Truncation
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PulledEquation
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PositivePart
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 不用指数的局部通量上界
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped Laplacian

@[expose] def posPrimitive (s : ℝ) := ∫ t in (0 : ℝ)..s, truncStep t
@[expose] def fluxTest (η u : Scalar) : Scalar := 1 - (1 - η) * (truncStep ∘ u)
@[expose] def weightedArea (η u : Scalar) := ∫ x, η x * exp (u x) ∂area
@[expose] def weightedLength (η u : Scalar) := ∫ x, η x * exp (u x / 2) ∂ds

/-- **正部的平滑原函数**　令 $`F(t)=\int_0^t \sigma`，其中 $`\sigma`
为上述单调截断，则 $`F\in C^1(\mathbb R)`，对每个 $`t\in\mathbb R`，
$`F'(t)=\sigma(t)` 且 $`0\le F(t)\le t^+`。 -/
theorem posPrimitive_spec :
    ContDiff ℝ 1 posPrimitive ∧ ∀ t : ℝ, HasDerivAt posPrimitive (truncStep t) t ∧
    0 ≤ posPrimitive t ∧ posPrimitive t ≤ max t 0 := by
  have hc := truncStep_spec.1.continuous
  have hd (s : ℝ) : HasDerivAt posPrimitive (truncStep s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hd s).differentiableAt,
    (show deriv posPrimitive = truncStep from funext fun s ↦ (hd s).deriv).symm ▸ hc⟩,
    fun t ↦ ⟨hd t, ?_⟩⟩
  rcases le_total t 0 with ht|ht
  · have he : EqOn truncStep (fun _ ↦ (0 : ℝ)) (uIcc 0 t) := by
      rw [uIcc_of_ge ht]
      exact fun z hz ↦ ((truncStep_spec.2 z).2.2.2.2.2.1 hz.2).1
    rw [posPrimitive,intervalIntegral.integral_congr he]
    simp [ht]
  refine ⟨intervalIntegral.integral_nonneg ht fun z _ ↦ (truncStep_spec.2 z).1, ?_⟩
  have h := intervalIntegral.integral_mono_on ht (hc.intervalIntegrable (μ := volume) 0 t)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun z _ ↦ (truncStep_spec.2 z).2.1)
  simpa [posPrimitive,max_eq_left ht] using h

variable {u η : Scalar}

/-- **通量测试的符号**　若 $`\eta,u` 在 $`x` 处可微，$`\eta(x)\le 1`，
令 $`\varphi=1-(1-\eta)\sigma(u)`，则在 $`x` 有
$`\nabla u\cdot\nabla\varphi\le\nabla F(u)\cdot\nabla\eta`。 -/
theorem fluxTest_gradient {x : ℂ} (he : DifferentiableAt ℝ η x)
    (hu : DifferentiableAt ℝ u x) (h1 : η x ≤ 1) :
    inner ℝ (∇ u x) (∇ (fluxTest η u) x) ≤ inner ℝ (∇ (posPrimitive ∘ u) x) (∇ η x) := by
  have h₁ := ((posPrimitive_spec.2 (u x)).1.comp_hasFDerivAt x hu.hasFDerivAt).fderiv
  have h₂ := (truncStep_spec.2 (u x)).2.2.1.comp_hasFDerivAt x hu.hasFDerivAt
  have ho := hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x
  have h₃ : HasFDerivAt (1 : Scalar) (0 : ℂ →L[ℝ] ℝ) x := ho
  have hd := (h₃.sub ((h₃.sub he.hasFDerivAt).mul h₂)).fderiv
  simp only [fluxTest,gradient,hd,h₁,Pi.one_apply,Pi.sub_apply,Function.comp_apply,
    map_sub,map_add,map_zero,map_smulₛₗ,conj_trivial,inner_sub_right,inner_zero_right,
    inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have h := (truncStep_spec.2 (u x)).2.2.2.1
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) h)
    (sq_nonneg (‖(toDual ℝ ℂ).symm (fderiv ℝ u x)‖))]

/-- **通量测试中梯度项的控制**　设 $`u` 在闭盘各点附近 $`C^1`，
$`\eta\in C^2(\mathbb C)`，在闭盘上 $`\eta\le1,|\Delta\eta|\le L`，
且圆周上 $`\partial_\nu\eta=0`。对 $`\varphi=1-(1-\eta)\sigma(u)`，
$`\int_D\nabla u\cdot\nabla\varphi\le L\int_D u^+`。 -/
theorem fluxTest_energy (hu : Test u) (he : ContDiff ℝ 2 η)
    (h1 : ∀ x ∈ X, η x ≤ 1) (hn : ∀ x ∈ Y, fderiv ℝ η x x = 0)
    {L : ℝ} (hl : ∀ x ∈ X, |Δ η x| ≤ L) :
    (∫ x, inner ℝ (∇ u x) (∇ (fluxTest η u) x) ∂area) ≤
      L * ∫ x, max (u x) 0 ∂area := by
  have het : Test η := fun _ _ ↦ he.contDiffAt.of_le (by decide)
  have ht : Test (fluxTest η u) := fun x hx ↦ contDiffAt_const.sub
    ((contDiffAt_const.sub (het x hx)).mul (truncStep_spec.1.contDiffAt.comp _ (hu x hx)))
  have hf : Test (posPrimitive ∘ u) := fun x hx ↦ posPrimitive_spec.1.contDiffAt.comp _ (hu x hx)
  have hd : ContinuousOn (Δ η) X :=
    fun _ _ ↦ he.contDiffAt.continuousAt_laplacian.continuousWithinAt
  refine le_trans (integral_mono_ae (int_area (hu.grad.inner (𝕜 := ℝ) ht.grad))
    (int_area (hf.grad.inner (𝕜 := ℝ) het.grad)) (area_mem.mono fun x hx ↦
      fluxTest_gradient ((het x hx).differentiableAt one_ne_zero)
        ((hu x hx).differentiableAt one_ne_zero) (h1 x hx))) ?_
  have hz : (∫ x, (posPrimitive ∘ u) x * inner ℝ (∇ η x) x ∂ds) = 0 := by
    refine integral_eq_zero_of_ae (ds_mem.mono fun x hx ↦ ?_)
    simp [inner_gradient_left,hn x hx]
  rw [disk_transpose hf (fun _ _ ↦ he.contDiffAt),hz,zero_sub,← integral_neg,
    ← integral_const_mul]
  refine integral_mono_ae (int_area (hf.cont.mul hd)).neg
    (int_area (continuousOn_const.mul (hu.cont.sup continuousOn_const))) ?_
  filter_upwards [area_mem] with x hx
  obtain ⟨_,h0,hp⟩ := posPrimitive_spec.2 (u x)
  have hL := hl x hx
  dsimp only [Function.comp_apply]
  simpa [mul_comm] using mul_le_mul (neg_le_abs _ |>.trans hL) hp h0
    ((abs_nonneg _).trans hL)

/-- **单个解的加权通量上界**　设 $`s` 是圆盘弱解，$`0\le B,M`，
闭盘上 $`|K|\le M`，圆周上 $`h\ge0`。设 $`\eta\in C^2(\mathbb C)`，
闭盘上 $`0\le\eta\le1,|\Delta\eta|\le L`，圆周上 $`\partial_\nu\eta=0`。
在 $`\eta\ne0` 处另有 $`|K|\le B` 及边界上的 $`h\ge H`。则
$`H\int_Y\eta e^{u/2}\le B\int_D\eta e^u+Me|D|+|Y|+(L/2)\int_Du^+`。 -/
theorem Solution.weighted_flux (s : Solution) {B H M L : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hK : ∀ x ∈ X, |s.K x| ≤ M) (hh : ∀ x ∈ Y, 0 ≤ s.h x)
    (he : ContDiff ℝ 2 η) (hb : ∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1)
    (hn : ∀ x ∈ Y, fderiv ℝ η x x = 0) (hl : ∀ x ∈ X, |Δ η x| ≤ L)
    (hk : ∀ x ∈ X, η x ≠ 0 → |s.K x| ≤ B)
    (hg : ∀ x ∈ Y, η x ≠ 0 → H ≤ s.h x) :
    H * weightedLength η s.u ≤ B * weightedArea η s.u + M * exp 1 * area.real univ +
      ds.real univ + L/2 * ∫ x, max (s.u x) 0 ∂area := by
  let f := fluxTest η s.u
  have het : Test η := fun _ _ ↦ he.contDiffAt.of_le (by decide)
  have hf : Test f := fun x hx ↦ contDiffAt_const.sub
    ((contDiffAt_const.sub (het x hx)).mul (truncStep_spec.1.contDiffAt.comp _ (s.reg x hx)))
  have hm (x : ℂ) (hx : x ∈ X) : η x ≤ f x ∧ f x ≤ 1 := by
    obtain ⟨h0,h1,_⟩ := truncStep_spec.2 (s.u x)
    have he' := (hb x hx).2
    change η x ≤ 1 - (1 - η x) * truncStep (s.u x) ∧
      1 - (1 - η x) * truncStep (s.u x) ≤ 1
    constructor <;> nlinarith
  have hi : Integrable (fun x ↦ η x * exp (s.u x)) area := int_area (het.cont.mul s.reg.cont.rexp)
  have hj : Integrable (fun x ↦ η x * exp (s.u x / 2)) ds :=
    int_ds (het.trace.mul (s.reg.trace.div_const 2).rexp)
  have ha : (∫ x, density s.K s.u x * f x ∂area) ≤
      B * weightedArea η s.u + M * exp 1 * area.real univ := by
    have hi' := hi.const_mul B
    have hc := integrable_const (μ := area) (M * exp 1)
    have hle : (∫ x, density s.K s.u x * f x ∂area) ≤
        ∫ x, B * (η x * exp (s.u x)) + M * exp 1 ∂area := by
      apply integral_mono_ae (int_area (s.contA.mul hf.cont)) (hi'.add hc)
      filter_upwards [area_mem] with x hx
      change |s.K x| * exp (s.u x) * f x ≤ B * (η x * exp (s.u x)) + M * exp 1
      have h0 := (hb x hx).1
      by_cases hv : 1 ≤ s.u x
      · have heq : f x = η x := by
          simp [f,fluxTest,(truncStep_spec.2 _).2.2.2.2.2.2 hv]
        rw [heq]
        by_cases h : η x = 0
        · rw [h,mul_zero,zero_mul,mul_zero,zero_add]
          exact mul_nonneg hM (exp_pos _).le
        apply le_add_of_le_of_nonneg _ (by positivity)
        rw [mul_right_comm, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hk x hx h) (by positivity)
      have h' := mul_le_of_le_one_right (show 0 ≤ |s.K x| * exp (s.u x) by positivity)
        (hm x hx).2
      exact h'.trans (le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul (hK x hx) (exp_le_exp.mpr (lt_of_not_ge hv).le) (by positivity) hM))
    rw [integral_add hi' hc,integral_const_mul,integral_const,smul_eq_mul,mul_comm
      (area.real univ)] at hle
    exact hle
  have hd : H * weightedLength η s.u - ds.real univ ≤
      ∫ x, (lineDensity s.h s.u x - 1) * f x ∂ds := by
    have hj' := hj.const_mul H
    have hc := integrable_const (μ := ds) (1 : ℝ)
    have hle : (∫ x, H * (η x * exp (s.u x / 2)) - 1 ∂ds) ≤
        ∫ x, (lineDensity s.h s.u x - 1) * f x ∂ds := by
      apply integral_mono_ae (hj'.sub hc) (int_ds ((s.contB.sub continuousOn_const).mul hf.trace))
      filter_upwards [ds_mem] with x hx
      have hx' := sphere_subset_closedBall hx
      have h0 := (hb x hx').1
      have hmul : H * η x ≤ s.h x * f x := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm x hx').1 (hh x hx))
        by_cases heq : η x = 0
        · simp [heq]
        exact mul_le_mul_of_nonneg_right (hg x hx heq) h0
      change H * (η x * exp (s.u x / 2)) - 1 ≤ (s.h x * exp (s.u x / 2) - 1) * f x
      linarith only [(hm x hx').2,mul_le_mul_of_nonneg_right hmul (exp_pos (s.u x / 2)).le]
    rw [integral_sub hj' hc,integral_const_mul,integral_const,smul_eq_mul,mul_one] at hle
    exact hle
  have hgr := fluxTest_energy s.reg he (fun x hx ↦ (hb x hx).2) hn hl
  rw [s.weak f hf] at hgr
  linarith only [ha,hd,hgr]

/-- **收敛系数下的加权通量界**　设 $`K_n\to K<0,h_n\to h>0` 在闭盘及圆周
分别 $`C^1` 收敛。设 $`0\le B,\ H\in\mathbb R`，$`\eta\in C^2(\mathbb C)` 在闭盘上
取值于 $`[0,1]`，圆周上 $`\partial_\nu\eta=0`。对充分大 $`n`，在 $`\eta\ne0`
处有 $`|K_n|\le B` 以及边界上的 $`h_n\ge H`。则存在常数 $`C`，使充分大 $`n`
均有 $`H\int_Y\eta e^{u_n/2}\le B\int_D\eta e^{u_n}+C`。 -/
theorem Converges.weighted_flux {s : ℕ → Solution} {K h : Scalar} (cv : Converges s K h)
    {B H : ℝ} (hB : 0 ≤ B) (he : ContDiff ℝ 2 η) (hb : ∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1)
    (hn : ∀ x ∈ Y, fderiv ℝ η x x = 0)
    (hco : ∀ᶠ n in atTop, (∀ x ∈ X, η x ≠ 0 → |(s n).K x| ≤ B) ∧
      (∀ x ∈ Y, η x ≠ 0 → H ≤ (s n).h x)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      H * weightedLength η (s n).u ≤ B * weightedArea η (s n).u + C := by
  obtain ⟨c,M,hc,hM,hb'⟩ := cv.bounds
  obtain ⟨C,hC⟩ := cv.positivePart
  have hd : ContinuousOn (Δ η) X :=
    fun _ _ ↦ he.contDiffAt.continuousAt_laplacian.continuousWithinAt
  obtain ⟨L,hl⟩ := ((isCompact_closedBall _ _).image_of_continuousOn hd.abs).bddAbove
  refine ⟨M * exp 1 * area.real univ + ds.real univ + |L|/2 * C, ?_⟩
  filter_upwards [hco,hb',hC] with n hco' h' hC'
  have hle := (s n).weighted_flux hB hM (fun x hx ↦ (h'.1 x hx).2)
    (fun x hx ↦ hc.le.trans (h'.2 x hx).1) he hb hn
    (fun x hx ↦ (hl (mem_image_of_mem _ hx)).trans (le_abs_self L)) hco'.1 hco'.2
  linarith only [hle,mul_le_mul_of_nonneg_left hC' (show 0 ≤ |L|/2 by positivity)]

end GeometricAnalysis.NegativeLiouville
end
