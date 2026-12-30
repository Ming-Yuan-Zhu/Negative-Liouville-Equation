module

public import «几何分析».DiskAnalysis.Neumann
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
public import TauCeti.Analysis.PDE.GreenFunction.Poisson
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Jensen
public import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log
public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# 圆盘上的 Green 表示、分布恒等式与内部正则性
-/

set_option doc.verso false

public noncomputable section
namespace GeometricAnalysis.DiskTools.Neumann

open InnerProductSpace Real
open scoped ComplexConjugate ContDiff

theorem kernel_smooth {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ContDiffAt ℝ ∞ (fun z ↦ kernel z y) x := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hq := hp.trans_le (image_ge hx hy)
  have h₁ : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z - y) x := contDiffAt_id.sub contDiffAt_const
  have h₂ : ContDiffAt ℝ ∞ (fun z : ℂ ↦ 1 - conj y * z) x :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  exact (((((h₁.norm ℝ (sub_ne_zero.mpr hxy)).log hp.ne').add
    ((h₂.norm ℝ (norm_pos_iff.mp hq)).log hq.ne')).neg).div_const (2 * π))

theorem kernel_normal {x y : ℂ} (hx : ‖x‖ = 1) (hxy : x ≠ y) :
    fderiv ℝ (fun z ↦ kernel z y) x x = -1 / (2 * π) := by
  have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2
  have he : (fun z ↦ kernel z y) = fun z ↦ -1 / (4 * π) *
      (log (‖z - y‖ ^ 2) + log (‖z - y‖ ^ 2 + (1 - ‖z‖ ^ 2) * (1 - ‖y‖ ^ 2))) := by
    funext z
    have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z y
    rw [kernel, ← h, add_sub_cancel, log_pow, log_pow]
    push_cast
    ring
  have hm : ‖x - y‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) = ‖x - y‖ ^ 2 := by simp [hx]
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq
  have hf := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_sub 1).mul_const (1 - ‖y‖ ^ 2)
  have hg := ((hd.log hp.ne').add ((hd.add hf).log (hm.trans_ne hp.ne'))).const_mul
    (-1 / (4 * π))
  rw [he]
  erw [hg.fderiv]
  change -1 / (4 * π) *
    ((‖x - y‖ ^ 2)⁻¹ * ((2 : ℕ) • inner ℝ (x - y) x) +
    (‖x - y‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))⁻¹ *
      (((2 : ℕ) • inner ℝ (x - y) x) + (1 - ‖y‖ ^ 2) * -((2 : ℕ) • inner ℝ x x))) = _
  have hi : inner ℝ (x - y) x + inner ℝ (x - y) x -
      inner ℝ x x * (1 - ‖y‖ ^ 2) = ‖x - y‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm y x, hx]
    ring
  rw [hm, two_smul, two_smul, ← mul_add,
    show inner ℝ (x - y) x + inner ℝ (x - y) x + (inner ℝ (x - y) x +
      inner ℝ (x - y) x + (1 - ‖y‖ ^ 2) * -(inner ℝ x x + inner ℝ x x)) =
      2 * ‖x - y‖ ^ 2 by linarith]
  rw [mul_left_comm _ (2 : ℝ) (‖x - y‖ ^ 2), inv_mul_cancel₀ hp.ne', mul_one]
  ring

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section

open MeasureTheory Complex Metric InnerProductSpace
open scoped Laplacian Real
namespace GeometricAnalysis.DiskTools.Neumann

@[expose] def greenForm (u v : ℂ → ℝ) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    ((u z • fderiv ℝ v z - v z • fderiv ℝ u z).comp (ContinuousLinearMap.mul ℝ ℂ (-I)))

theorem greenForm_apply (u v : ℂ → ℝ) (z : ℂ) (e : Fin 1 → ℂ) :
    greenForm u v z e =
      u z * fderiv ℝ v z (-I * e 0) - v z * fderiv ℝ u z (-I * e 0) := by
  rfl

theorem greenForm_c1 {u v : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    ContDiffAt ℝ 1 (greenForm u v) z := by
  have hf : ContDiffAt ℝ 1 (fun z ↦ u z • fderiv ℝ v z - v z • fderiv ℝ u z) z :=
    ((hu.of_le (by decide)).smul (hv.fderiv_right (by decide))).sub
      ((hv.of_le (by decide)).smul (hu.fderiv_right (by decide)))
  let L : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv
      |>.toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp z (hf.clm_comp contDiffAt_const)

theorem greenForm_d {u v : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    extDeriv (greenForm u v) z ![1,I] = u z * (Δ v) z - v z * (Δ u) z := by
  have h := (greenForm_c1 hu hv).differentiableAt one_ne_zero
  have h₁ := hu.differentiableAt (by decide)
  have h₂ := hv.differentiableAt (by decide)
  have d₁ := (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have d₂ := (hv.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [TauCeti.extDeriv_apply_pair, ← fderiv_continuousAlternatingMap_apply_const_apply h,
    ← fderiv_continuousAlternatingMap_apply_const_apply h]
  have hd (w : ℂ) : fderiv ℝ (fun y ↦ u y * fderiv ℝ v y w - v y * fderiv ℝ u y w) z =
      _ := ((h₁.hasFDerivAt.fun_mul (d₂.hasFDerivAt.clm_apply (hasFDerivAt_const w z))).fun_sub
         (h₂.hasFDerivAt.fun_mul (d₁.hasFDerivAt.clm_apply (hasFDerivAt_const w z)))).fderiv
  simp only [greenForm_apply, hd, laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply]
  simp [neg_mul]
  ring

theorem disk_green_second {u v : ℂ → ℝ}
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 v z) :
    (∫ z in ball (0 : ℂ) 1, u z * (Δ v) z - v z * (Δ u) z) =
      ∫ θ in Set.Ioc (-π) π, u (circleMap 0 1 θ) *
        fderiv ℝ v (circleMap 0 1 θ) (circleMap 0 1 θ) -
        v (circleMap 0 1 θ) * fderiv ℝ u (circleMap 0 1 θ) (circleMap 0 1 θ) := by
  have h := TauCeti.integral_extDeriv_closedBall (z₀ := 0) (r := 1) zero_le_one
    (fun z hz ↦ greenForm_c1 (hu z hz) (hv z hz))
  rw [setIntegral_congr_fun measurableSet_closedBall (fun z hz ↦ greenForm_d (hu z hz) (hv z hz)),
    setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball 0 1),
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  have he (w : ℂ) : -I * (w * I) = w := by
    rw [neg_mul, mul_left_comm, I_mul_I, mul_neg_one, neg_neg]
  simp only [greenForm_apply, he]

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section

open Filter MeasureTheory Real Set Metric
open scoped Topology Interval
namespace GeometricAnalysis.DiskTools

@[expose] def onCircle (θ : ℝ) := Complex.exp (θ * Complex.I)

end GeometricAnalysis.DiskTools
end

set_option doc.verso false

public noncomputable section
open MeasureTheory Real Metric Set
open scoped Laplacian
namespace GeometricAnalysis.DiskTools

@[expose] def DiskTransposition (q f g : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ →
    (∫ z in ball (0 : ℂ) 1, f z * φ z + q z * (Δ φ) z) +
    (∫ θ in Ioo 0 (2 * π), g (onCircle θ) * φ (onCircle θ) -
      q (onCircle θ) * fderiv ℝ φ (onCircle θ) (onCircle θ)) = 0

end GeometricAnalysis.DiskTools
end

set_option doc.verso false

public noncomputable section

open Real Filter MeasureTheory Metric Set
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskTools.Neumann

open InnerProductSpace
open scoped Laplacian

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Y : α → ℂ} {M : ℝ}

theorem Source.memLp_comp (S : Source μ Y M) {F : ℂ → ℝ} (hF : Continuous F) :
    MemLp (F ∘ Y) 4 μ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound (hF.measurable.comp S.measurable).aestronglyMeasurable C
    (S.support.mono fun a ha => hC _ (mem_closedBall_zero_iff.mpr ha))

theorem Source.integrable_pair (S : Source μ Y M) (f : Lp ℝ 4 μ) (w : DiskPoint →ᵇ ℝ) :
    Integrable (fun a => w (diskValue (Y a)) * f a) μ := by
  exact ((Lp.memLp f).integrable (by norm_num)).bdd_mul
    (w.continuous.measurable.comp (measurable_diskValue.comp S.measurable)).aestronglyMeasurable
    (Eventually.of_forall fun _ => w.norm_coe_le_norm _)

theorem Source.cross_identity (S : Source μ Y M) (f g : Lp ℝ 4 μ) (w v : DiskPoint →ᵇ ℝ)
    {F G ψ W : α → ℝ} {b c : ℝ} (hf : (f : α → ℝ) =ᵐ[μ] F)
    (hg : (g : α → ℝ) =ᵐ[μ] G) (hψ : ∀ᵐ a ∂μ, ψ a = b + v (diskValue (Y a)))
    (hw : ∀ᵐ a ∂μ, W a = c + w (diskValue (Y a))) :
    (∫ a, F a * ψ a - W a * G a ∂μ) =
      (b * (∫ a, f a ∂μ) + pair Y f v) - (c * (∫ a, g a ∂μ) + pair Y g w) := by
  have hi := ((Lp.memLp f).integrable (by norm_num)).const_mul b
  have hj := ((Lp.memLp g).integrable (by norm_num)).const_mul c
  have h₁ := S.integrable_pair f v
  have h₂ := S.integrable_pair g w
  unfold pair
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi h₁, ← integral_add hj h₂]
  erw [← integral_sub (hi.add h₁) (hj.add h₂)]
  refine integral_congr_ae ?_
  filter_upwards [hf,hg,hψ,hw] with a ha hb hc hd
  rw [← ha, ← hb, hc, hd]
  simp only [Pi.add_apply]
  ring

theorem totalSource_zero_iff (u : Data) : totalSource u = 0 ↔
    (∫ z, u.1 z ∂area) + (∫ θ, u.2 θ ∂arc) = 0 := by
  rw [totalSource_apply, mul_eq_zero]
  exact or_iff_right (by positivity)

theorem test_flux {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∫ z, (-(Δ φ) z) ∂area) +
      (∫ θ, fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ) ∂arc) = 0 := by
  have h := disk_green_second (u := fun _ => 1) (v := φ)
    (fun _ _ => contDiffAt_const) (fun _ _ => hφ.contDiffAt)
  simp only [one_mul, laplacian_const, Pi.zero_apply, mul_zero, sub_zero, fderiv_fun_const,
    zero_apply] at h
  rw [area, arc, integral_neg, h, neg_add_cancel]

theorem test_data {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∃ v : Data, totalSource v = 0 ∧
      ((v.1 : ℂ → ℝ) =ᵐ[area] fun z => -(Δ φ) z) ∧
      ((v.2 : ℝ → ℝ) =ᵐ[arc] fun θ =>
        fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ)) := by
  have ha : MemLp (fun z => -(Δ φ) z) 4 area :=
    area_source.memLp_comp hφ.continuous_laplacian.neg
  have hb : MemLp (fun θ => fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ)) 4 arc :=
    arc_source.memLp_comp ((hφ.continuous_fderiv (by decide)).clm_apply continuous_id)
  refine ⟨(ha.toLp _, hb.toLp _), ?_, ha.coeFn_toLp, hb.coeFn_toLp⟩
  rw [totalSource_zero_iff]
  dsimp only
  rw [integral_congr_ae ha.coeFn_toLp, integral_congr_ae hb.coeFn_toLp]
  exact test_flux hφ

theorem boundary_shift (F : ℂ → ℝ) :
    (∫ θ in Ioo 0 (2 * π), F (onCircle θ)) = ∫ θ, F (circleMap 0 1 θ) ∂arc := by
  have hp : Function.Periodic (fun θ => F (circleMap 0 1 θ)) (2 * π) :=
    fun θ => congrArg F (periodic_circleMap 0 1 θ)
  have h := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring,
    intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo] at h
  simpa [onCircle, circleMap, arc] using h

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section
open MeasureTheory Metric InnerProductSpace Real TauCeti Set
open scoped Laplacian ComplexConjugate
namespace GeometricAnalysis.DiskTools.Neumann

@[expose] def mirror (x z : ℂ) := (-1 / π) * log ‖1 - conj x * z‖

theorem mirror_harmonic {x z : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ ≤ 1) :
    HarmonicAt (mirror x) z := by
  have hh : ‖conj x * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hx
  have hn : 1 - conj x * z ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ by rw [← h, norm_one] at hh; exact lt_irrefl _ hh)
  exact (AnalyticAt.harmonicAt_log_norm (f := fun w ↦ 1 - conj x * w)
    (by fun_prop) hn).const_smul (c := -1 / π)

theorem kernel_decomposition (x z : ℂ) :
    kernel z x = planarGreenKernelDisk 0 1 x z + mirror x z := by
  rw [kernel, planarGreenKernelDisk_zero_one, planarGreenKernel_def,
    planarNewtonianKernel_def, planarNewtonianKernel_def, mirror]
  field_simp
  ring

theorem mirror_normal {x z : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ = 1) :
    fderiv ℝ (mirror x) z z = (poissonKernel 0 x z - 1) / (2 * π) := by
  have hn : z ≠ x := fun h ↦ hx.ne (h ▸ hz)
  have ha : ‖x - 0‖ < 1 := by simpa using hx
  have hb : ‖z - 0‖ = 1 := by simpa using hz
  have hd := fderiv_planarGreenKernelDisk_normal zero_lt_one ha hb
  rw [Complex.ofReal_one, inv_one, one_mul, sub_zero, mul_one] at hd
  have h := kernel_normal hz hn
  have he : (fun y ↦ kernel y x) = planarGreenKernelDisk 0 1 x + mirror x :=
    funext (kernel_decomposition x)
  rw [he, fderiv_add (differentiableAt_planarGreenKernelDisk ha.le hb.le hn)
    ((mirror_harmonic hx hz.le).1.differentiableAt (by decide))] at h
  change fderiv ℝ (planarGreenKernelDisk 0 1 x) z z + fderiv ℝ (mirror x) z z = _ at h
  rw [hd] at h
  field_simp at h ⊢
  linarith

theorem mean_arc (f : ℂ → ℝ) :
    circleAverage f 0 1 = (2 * π)⁻¹ * (∫ θ, f (circleMap 0 1 θ) ∂arc) := by
  have hper : Function.Periodic (fun θ ↦ f (circleMap 0 1 θ)) (2 * π) :=
    fun θ ↦ congrArg f (periodic_circleMap 0 1 θ)
  have he := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add,
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] at he
  rw [circleAverage_def, smul_eq_mul, ← he]
  rfl

@[expose] def flux (φ : ℂ → ℝ) (θ : ℝ) :=
  fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ)

theorem flux_continuous {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (flux φ) :=
  ((hφ.continuous_fderiv (by decide)).comp (continuous_circleMap 0 1)).clm_apply
    (continuous_circleMap 0 1)

theorem mirror_identity {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {x : ℂ} (hx : ‖x‖ < 1) :
    (∫ z, mirror x z * (Δ φ) z ∂area) =
      (∫ θ, kernel x (circleMap 0 1 θ) * flux φ θ ∂arc) -
        planarPoissonIntegral φ 0 1 x + circleAverage φ 0 1 := by
  let γ := circleMap 0 1
  have hγ : Continuous γ := continuous_circleMap 0 1
  have hn (θ : ℝ) : ‖γ θ‖ = 1 := by simp [γ, norm_circleMap_zero]
  have hmh (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :=
    mirror_harmonic hx (mem_closedBall_zero_iff.mp hz)
  have hmir : Continuous (fun θ ↦ mirror x (γ θ)) := by
    exact (show ContinuousOn (mirror x) (closedBall 0 1) from
      fun z hz ↦ (hmh z hz).1.continuousAt.continuousWithinAt).comp_continuous hγ
        (fun θ ↦ mem_closedBall_zero_iff.mpr (hn θ).le)
  have hpo : Continuous (fun θ ↦ poissonKernel 0 x (γ θ)) := by
    have hx' : x ∉ sphere (0 : ℂ) |(1 : ℝ)| := by simpa using hx.ne
    exact (continuousOn_poissonKernel_sphere hx').comp_continuous hγ
      (fun θ ↦ by simp [hn])
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable f arc :=
    hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (θ : ℝ) : kernel x (circleMap 0 1 θ) = mirror x (γ θ) := by
    rw [kernel_symm, kernel_decomposition, planarGreenKernelDisk_eq_zero_of_norm_sub_eq
      zero_lt_one (by simp [norm_circleMap_zero] : ‖circleMap 0 1 θ - 0‖ = 1), zero_add]
  have hG := disk_green_second (fun z hz ↦ (hmh z hz).1) (fun _ _ ↦ hφ.contDiffAt)
  have hd : (∫ z, mirror x z * (Δ φ) z ∂area) =
      ∫ θ, (mirror x (γ θ) * flux φ θ -
        (2 * π)⁻¹ * (poissonKernel 0 x (γ θ) * φ (γ θ))) +
        (2 * π)⁻¹ * φ (γ θ) ∂arc := by
    refine Eq.trans ?_ (hG.trans ?_)
    · refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      rw [(hmh z (ball_subset_closedBall hz)).2.self_of_nhds, Pi.zero_apply, mul_zero, sub_zero]
    · refine integral_congr_ae (.of_forall fun θ ↦ ?_)
      change mirror x (γ θ) * flux φ θ - φ (γ θ) * fderiv ℝ (mirror x) (γ θ) (γ θ) = _
      rw [mirror_normal hx (hn θ)]
      ring
  have hi₁ := hi _ (hmir.mul (flux_continuous hφ))
  have hi₂ := hi _ (continuous_const.mul (hpo.mul (hφ.continuous.comp hγ)) :
    Continuous (fun θ ↦ (2 * π)⁻¹ * (poissonKernel 0 x (γ θ) * φ (γ θ))))
  have hi₃ := (hi _ (hφ.continuous.comp hγ)).const_mul ((2 * π)⁻¹)
  simp_rw [he]
  erw [hd, integral_add (hi₁.sub hi₂) hi₃, integral_sub hi₁ hi₂, integral_const_mul,
    integral_const_mul, planarPoissonIntegral_def, mean_arc, mean_arc]
  rfl

theorem representation_inner {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {x : ℂ} (hx : ‖x‖ < 1) :
    φ x - circleAverage φ 0 1 =
      (∫ z, kernel x z * (-(Δ φ) z) ∂area) +
        ∫ θ, kernel x (circleMap 0 1 θ) * flux φ θ ∂arc := by
  have hx' := mem_ball_zero_iff.mpr hx
  have hj := eq_planarPoissonIntegral_sub_setIntegral_planarGreenKernelDisk_mul_laplacian
    (fun _ _ ↦ hφ.contDiffAt) hx'
  have ht := mirror_identity hφ hx
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hφ.continuous_laplacian.continuousOn
  have hi := integrableOn_planarGreenKernelDisk_mul
    hφ.continuous_laplacian.aestronglyMeasurable
    (fun z hz ↦ hB z (ball_subset_closedBall hz)) (ball_subset_closedBall hx')
  have hc : ContinuousOn (mirror x) (closedBall (0 : ℂ) 1) :=
    fun z hz ↦
      (mirror_harmonic hx (mem_closedBall_zero_iff.mp hz)).1.continuousAt.continuousWithinAt
  have hm : Integrable (fun z ↦ mirror x z * (Δ φ) z) area :=
    ((hc.mul hφ.continuous_laplacian.continuousOn).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have he (z : ℂ) : kernel x z * (-(Δ φ) z) =
      -(planarGreenKernelDisk 0 1 z x * (Δ φ) z + mirror x z * (Δ φ) z) := by
    rw [kernel_symm, kernel_decomposition, planarGreenKernelDisk_comm 0 1 x z]
    ring
  simp_rw [he]
  rw [integral_neg, integral_add (show Integrable _ area from hi) hm, ht]
  unfold area
  linarith

theorem green_representation {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : DiskPoint) :
    φ x - circleAverage φ 0 1 =
      (∫ z, kernel x z * (-(Δ φ) z) ∂area) +
        ∫ θ, kernel x (circleMap 0 1 θ) *
          fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ) ∂arc := by
  obtain ⟨v, _, hv, hv'⟩ := test_data hφ
  have ht (z : DiskPoint) : T v z = (∫ y, kernel z y * (-(Δ φ) y) ∂area) +
      ∫ θ, kernel z (circleMap 0 1 θ) * flux φ θ ∂arc := by
    rw [T_apply]
    congr 1
    · exact integral_congr_ae (hv.mono fun y hy ↦ congrArg (kernel z y * ·) hy)
    · exact integral_congr_ae (hv'.mono fun θ hθ ↦ congrArg (kernel z (circleMap 0 1 θ) * ·) hθ)
  have he : EqOn (fun z ↦ φ z - circleAverage φ 0 1) (diskExtension (TC v))
      (ball (0 : ℂ) 1) := by
    intro z hz
    change φ z - circleAverage φ 0 1 = T v (diskValue z)
    have hn := mem_ball_zero_iff.mp hz
    rw [ht, diskValue_eq hn.le]
    exact representation_inner hφ hn
  have hh := he.of_subset_closure (hφ.continuous.sub continuous_const).continuousOn
    (continuousOn_diskExtension (TC v)) ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
    x.property
  change φ x - circleAverage φ 0 1 = T v (diskValue x) at hh
  rw [show diskValue x = x from Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp x.property)),
    ht] at hh
  exact hh

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section

open Real Filter MeasureTheory Metric Set
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskTools.Neumann

open InnerProductSpace
open scoped Laplacian

theorem test_T
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∃ v : Data, totalSource v = 0 ∧
      ((v.1 : ℂ → ℝ) =ᵐ[area] fun z => -(Δ φ) z) ∧
      ((v.2 : ℝ → ℝ) =ᵐ[arc] fun θ =>
        fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ)) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → φ z = Real.circleAverage φ 0 1 + T v (diskValue z) := by
  obtain ⟨v, hv, ha, hb⟩ := test_data hφ
  refine ⟨v, hv, ha, hb, fun z hz => ?_⟩
  have hr := green_representation hφ (diskValue z)
  rw [diskValue_eq hz] at hr
  rw [add_comm, ← sub_eq_iff_eq_add, hr, T_apply, diskValue_eq hz]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [ha] with y hy
    rw [hy]
  · refine integral_congr_ae ?_
    filter_upwards [hb] with θ hθ
    rw [hθ]

theorem TC_test
    {u : Data} {q : DiskFunction} {c : ℝ}
    (hq : q = constantDisk c + TC u) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∫ z, u.1 z * φ z + diskExtension q z * (Δ φ) z ∂area) +
      (∫ θ, u.2 θ * φ (circleMap 0 1 θ) -
        diskExtension q (circleMap 0 1 θ) * fderiv ℝ φ (circleMap 0 1 θ) (circleMap 0 1 θ) ∂arc) =
      Real.circleAverage φ 0 1 * ((∫ z, u.1 z ∂area) + (∫ θ, u.2 θ ∂arc)) := by
  obtain ⟨v,hv,ha,hb,hp⟩ := test_T hφ
  have hQ (z : ℂ) : diskExtension q z = c + T u (diskValue z) := by
    rw [hq]
    change c * 1 + T u (diskValue z) = _
    rw [mul_one]
  have hD := area_source.cross_identity u.1 v.1 (T u) (T v) EventuallyEq.rfl ha
    (ψ := φ) (b := Real.circleAverage φ 0 1)
    (area_source.support.mono fun z hz => hp z hz) (Eventually.of_forall hQ)
  have hS := arc_source.cross_identity u.2 v.2 (T u) (T v) EventuallyEq.rfl hb
    (ψ := fun θ => φ (circleMap 0 1 θ)) (b := Real.circleAverage φ 0 1)
    (arc_source.support.mono fun θ hθ => hp _ hθ)
    (Eventually.of_forall fun θ => hQ (circleMap 0 1 θ))
  simp only [mul_neg, sub_neg_eq_add] at hD
  rw [hD, hS]
  have hcomm := T_symm u v
  unfold pairing at hcomm
  rw [totalSource_zero_iff] at hv
  linear_combination hcomm - c * hv

theorem TC_transposition
    {u : Data} {q : DiskFunction} {c : ℝ} {f g : ℂ → ℝ}
    (hu : totalSource u = 0) (hq : q = constantDisk c + TC u)
    (hf : (u.1 : ℂ → ℝ) =ᵐ[area] f)
    (hg : (u.2 : ℝ → ℝ) =ᵐ[arc] fun θ => g (circleMap 0 1 θ)) :
    DiskTransposition (diskExtension q) f g := by
  intro φ hφ
  have h := TC_test hq hφ
  rw [(totalSource_zero_iff u).mp hu, mul_zero] at h
  have hshift := boundary_shift (fun z => g z * φ z - diskExtension q z * fderiv ℝ φ z z)
  rw [hshift]
  change (∫ z, f z * φ z + diskExtension q z * (Δ φ) z ∂area) + _ = 0
  refine Eq.trans ?_ h
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hf] with y hy
    rw [hy]
  · refine integral_congr_ae ?_
    filter_upwards [hg] with θ hθ
    rw [hθ]

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section
namespace GeometricAnalysis.DiskTools.Neumann

open InnerProductSpace Real Set Metric MeasureTheory TauCeti
open scoped ComplexConjugate Laplacian

theorem image_pairing {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hK : HasCompactSupport φ) (hs : tsupport φ ⊆ ball (0 : ℂ) 1)
    {y : ℂ} (hy : ‖y‖ ≤ 1) :
    Integrable (fun z ↦ Δ φ z * log ‖1 - conj y * z‖) ∧
    (∫ z, Δ φ z * log ‖1 - conj y * z‖) = 0 := by
  by_cases h : y = 0
  · subst y
    simp
  let p := (conj y)⁻¹
  have hp : 1 ≤ ‖p‖ := by
    unfold p
    rw [norm_inv, Complex.norm_conj]
    exact (one_le_inv₀ (norm_pos_iff.mpr h)).mpr hy
  have hz : φ p = 0 := image_eq_zero_of_notMem_tsupport
    (fun hm ↦ hp.not_gt (mem_ball_zero_iff.mp (hs hm)))
  have he : (fun z ↦ Δ φ z * log ‖1 - conj y * z‖) =
      fun z ↦ Δ φ z * log ‖y‖ + Δ φ z * log ‖z - p‖ := by
    funext z
    by_cases ha : z = p
    · have hzero : Δ φ z = 0 := image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hp.not_gt (ha ▸ mem_ball_zero_iff.mp (hs (tsupport_laplacian_subset φ hm))))
      simp [hzero]
    have hh : conj y ≠ 0 := by simp [h]
    have he' : 1 - conj y * z = conj y * (p - z) := by
      rw [mul_sub, show conj y * p = 1 from mul_inv_cancel₀ hh]
    rw [he', norm_mul, Complex.norm_conj, norm_sub_rev p z, log_mul (norm_ne_zero_iff.mpr h)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha)), mul_add]
  have hi := (hφ.continuous_laplacian.integrable_of_hasCompactSupport
    (μ := volume) hK.laplacian).mul_const (log ‖y‖)
  have hj : Integrable (fun z ↦ Δ φ z * log ‖z - p‖) := by
    simp_rw [norm_sub_rev _ p]
    exact (locallyIntegrable_log_norm_sub p).integrable_smul_left_of_hasCompactSupport
      hφ.continuous_laplacian hK.laplacian
  rw [he]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, integral_mul_const, integral_laplacian_eq_zero_of_hasCompactSupport hφ hK,
    integral_laplacian_mul_log_norm_sub hφ hK p, hz, zero_mul, mul_zero, add_zero]

theorem kernel_pairing {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hK : HasCompactSupport φ) (hs : tsupport φ ⊆ ball (0 : ℂ) 1)
    {y : ℂ} (hy : ‖y‖ ≤ 1) :
    (∫ z in ball (0 : ℂ) 1, Δ φ z * kernel z y) = -φ y := by
  have hi : Integrable (fun z ↦ Δ φ z * log ‖z - y‖) := by
    simp_rw [norm_sub_rev _ y]
    exact (locallyIntegrable_log_norm_sub y).integrable_smul_left_of_hasCompactSupport
      hφ.continuous_laplacian hK.laplacian
  obtain ⟨hj,he⟩ := image_pairing hφ hK hs hy
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
      (fun hm ↦ hz (hs (tsupport_laplacian_subset φ hm)))) _)]
  have hf (z : ℂ) : Δ φ z * kernel z y = -(Δ φ z * log ‖z - y‖ +
      Δ φ z * log ‖1 - conj y * z‖) / (2 * π) := by rw [kernel]; ring
  simp_rw [hf]
  rw [integral_div, integral_neg, integral_add hi hj, he, add_zero,
    integral_laplacian_mul_log_norm_sub hφ hK y]
  field_simp

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section
namespace GeometricAnalysis.DiskTools.Neumann
open MeasureTheory InnerProductSpace Metric Set TauCeti
open scoped Laplacian

theorem area_operator_test {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hK : HasCompactSupport φ) (hs : tsupport φ ⊆ ball (0 : ℂ) 1)
    {h : Lp ℝ 4 area} (hh : h =ᵐ[area] Δ φ) (x : DiskPoint) :
    area_source.operator h x = -φ x := by
  rw [area_source.operator_apply, ← kernel_pairing hφ hK hs (mem_closedBall_zero_iff.mp x.property)]
  refine integral_congr_ae ?_
  filter_upwards [hh] with y hy
  rw [hy, id_eq, kernel_symm, mul_comm]

theorem T_interior (u : Data) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hK : HasCompactSupport φ) (hs : tsupport φ ⊆ ball (0 : ℂ) 1) :
    (∫ z, T u (diskValue z) * Δ φ z ∂area) = -(∫ z, φ z * u.1 z ∂area) := by
  have hd : MemLp (Δ φ) 4 area :=
    hφ.continuous_laplacian.memLp_of_hasCompactSupport hK.laplacian
  let h := hd.toLp (Δ φ)
  have hh : h =ᵐ[area] Δ φ := hd.coeFn_toLp
  have ht := area_operator_test hφ hK hs hh
  have heq : (∫ z, T u (diskValue z) * Δ φ z ∂area) = pair id h (T u) := by
    refine integral_congr_ae ?_
    filter_upwards [hh] with z hz
    rw [hz, id_eq]
  have hzero : pair (circleMap 0 1) u.2 (area_source.operator h) = 0 := by
    unfold pair
    refine integral_eq_zero_of_ae ?_
    filter_upwards [arc_source.support] with θ hθ
    have hne : circleMap 0 1 θ ∉ tsupport φ := by
      intro hm
      have := mem_ball_zero_iff.mp (hs hm)
      simp [norm_circleMap_zero] at this
    rw [ht, diskValue_eq hθ, image_eq_zero_of_notMem_tsupport hne, neg_zero, zero_mul]
    rfl
  rw [heq, area_source.pair_T, area_source.pair_symm area_source h,
    area_source.pair_symm arc_source h, hzero, add_zero, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [area_source.support] with z hz
  rw [ht, diskValue_eq hz, id_eq, neg_mul]

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section
namespace GeometricAnalysis.DiskTools.Neumann
open MeasureTheory InnerProductSpace Metric Set TopologicalSpace TauCeti
open scoped Laplacian ContDiff Distributions

@[expose] def unitOpen : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩

@[expose] def InteriorWeak (w h : ℂ → ℝ) : Prop :=
  ∀ φ : 𝓓(unitOpen, ℝ), (∫ z, Δ (φ : ℂ → ℝ) z * w z) = ∫ z, φ z * (-h z)

theorem interiorWeak_of_representation {w : DiskFunction} {u : Data} {h : ℂ → ℝ}
    (hw : w = constantDisk (boundaryMean w) + TC u) (hf : u.1 =ᵐ[area] h) :
    InteriorWeak (diskExtension w) h := by
  intro φ
  have hφ : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hs : tsupport (φ : ℂ → ℝ) ⊆ ball (0 : ℂ) 1 := φ.tsupport_subset
  have hz {z : ℂ} (h : z ∉ ball (0 : ℂ) 1) : Δ (φ : ℂ → ℝ) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm ↦ h (hs (tsupport_laplacian_subset _ hm)))
  have hd : (∫ z, Δ (φ : ℂ → ℝ) z ∂area) = 0 := by
    rw [area, setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h ↦ hz h)]
    exact integral_laplacian_eq_zero_of_hasCompactSupport hφ φ.hasCompactSupport
  have hg (z : ℂ) : Δ (φ : ℂ → ℝ) z * diskExtension w z =
      Δ (φ : ℂ → ℝ) z * boundaryMean w + T u (diskValue z) * Δ (φ : ℂ → ℝ) z := by
    have he := congrArg (fun v : DiskFunction ↦ v (diskValue z)) hw
    change diskExtension w z = boundaryMean w * 1 + T u (diskValue z) at he
    rw [he]
    ring
  have hi : Integrable (Δ (φ : ℂ → ℝ)) area :=
    (hφ.continuous_laplacian.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hj : Integrable (fun z ↦ T u (diskValue z) * Δ (φ : ℂ → ℝ) z) area :=
    (((continuousOn_diskExtension (TC u)).mul hφ.continuous_laplacian.continuousOn)
      |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) 1)
      (fun z h ↦ mul_eq_zero_of_left (hz h) _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) 1)
      (fun z h ↦ mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
        (fun hm ↦ h (hs hm))) _)]
  simp_rw [hg]
  erw [integral_add (hi.mul_const _) hj, integral_mul_const, hd, zero_mul, zero_add,
    T_interior u hφ φ.hasCompactSupport hs, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hf] with z he
  rw [he, mul_neg]

end GeometricAnalysis.DiskTools.Neumann
end
