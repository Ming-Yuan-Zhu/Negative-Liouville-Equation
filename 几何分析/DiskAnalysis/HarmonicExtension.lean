module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
public import TauCeti.Analysis.Calculus.TangentCone.Basic
public import TauCeti.Analysis.Complex.Conformal.Laplacian
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-!
# Cayley 变换、傅里叶系数与调和延拓
-/

open MeasureTheory
open scoped ContDiff Laplacian

public noncomputable section
namespace GeometricAnalysis.DiskTools

@[expose] def Hbar : Set Complex := {z | 0 ≤ z.im}

end GeometricAnalysis.DiskTools
end

set_option doc.verso false

public noncomputable section
namespace GeometricAnalysis.DiskTools

open Complex Metric Set InnerProductSpace
open scoped Laplacian ContDiff

@[expose] def cayley (z : ℂ) : ℂ := (z - I) / (z + I)

@[expose] def cayleyDisk : Set ℂ := closedBall 0 1 \ {1}

theorem cayley_smooth {z : ℂ} (hz : z ∈ Hbar) :
    ContDiffAt ℂ ∞ cayley z :=
  (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const)
    (TauCeti.add_I_ne_zero_of_im_nonneg hz)

end GeometricAnalysis.DiskTools
end

set_option doc.verso true

@[expose] public noncomputable section
namespace GeometricAnalysis.ConformalCalculus

open DiskTools Complex Metric Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian Topology Real

def fromDisk (w : ℂ) := I * (1 + w) / (1 - w)

variable {u U v V : ℂ → ℝ} {c d : ℝ}

/-- 逆 Cayley 变换的光滑性。若 $`w\ne1`，则 $`g(w)=i(1+w)/(1-w)` 在该点实光滑。 -/
theorem fromDisk_smooth {w : ℂ} (hw : w ≠ 1) : ContDiffAt ℝ ∞ fromDisk w := by
  have h : ContDiffAt ℂ ∞ fromDisk w :=
    (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.mpr hw.symm)
  exact h.restrict_scalars ℝ

end GeometricAnalysis.ConformalCalculus
end

set_option doc.verso true
@[expose] public noncomputable section
namespace GeometricAnalysis.HarmonicExtension

open Metric Set Filter InnerProductSpace
open scoped Topology Laplacian ContDiff ComplexConjugate

set_option backward.isDefEq.respectTransparency false

open Complex
open scoped Real

variable {f : ℝ → ℂ}

def harmonic (j : ℤ) (t : ℝ) : ℂ := Complex.exp ((j:ℂ) * t * I)

def coeff (f : ℝ → ℂ) (j : ℤ) : ℂ :=
  (1 / (2*π:ℝ)) • (∫ t : ℝ in 0..2*π, harmonic (-j) t * f t)

def nextTrace (f : ℝ → ℂ) (t : ℝ) : ℂ := -I * harmonic (-1) t * deriv f t

/-- 整数频率的基本性质。对 $`j\in\mathbb Z,t\in\mathbb R`，
$`e^{\mathrm ijt}` 的模为一、周期为 $`2\pi`、导数为 $`\mathrm ij e^{\mathrm ijt}`。 -/
theorem harmonic_props (j : ℤ) (t : ℝ) :
    ‖harmonic j t‖ = 1 ∧ harmonic j (t+2*π) = harmonic j t ∧
      HasDerivAt (harmonic j) ((j:ℂ) * I * harmonic j t) t := by
  refine ⟨?_, ?_, ?_⟩
  · simp [harmonic, Complex.norm_exp_mul_I]
  · unfold harmonic
    push_cast
    rw [mul_add, add_mul, mul_assoc (j:ℂ) (2*π), Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      mul_one]
  · simpa [harmonic, mul_comm (Complex.exp _)] using!
      ((((hasDerivAt_id' t).ofReal_comp).const_mul (j:ℂ)).mul_const I).cexp

/-- 导数保持周期。若 $`f:\mathbb R\to\mathbb C` 以 $`2\pi` 为周期，则 $`f'` 亦然。 -/
theorem deriv_periodic (hp : Function.Periodic f (2*π)) : Function.Periodic (deriv f) (2*π) := by
  intro t
  rw [← deriv_comp_add_const, show (fun u => f (u+2*π)) = f from funext hp]

/-- 周期函数导数的 Fourier 系数。若 $`f:\mathbb R\to\mathbb C` 光滑且以 $`2\pi` 为周期，
则对 $`j\in\mathbb Z` 有 $`\widehat{f'}(j)=\mathrm ij\hat f(j)`。 -/
theorem coeff_deriv (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π)) (j : ℤ) :
    coeff (deriv f) j = (j:ℂ) * I * coeff f j := by
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2*π)
    (fun t _ => (harmonic_props (-j) t).2.2)
    (fun t _ => (hs.differentiable (by simp) t).hasDerivAt)
    ((show Continuous (fun t => (↑(-j):ℂ) * I * harmonic (-j) t) by
      unfold harmonic; fun_prop).intervalIntegrable _ _)
    ((hs.continuous_deriv (by simp)).intervalIntegrable _ _)
  have h0 := (harmonic_props (-j) 0).2.1
  have h1 := hp 0
  rw [zero_add] at h0 h1
  simp_rw [mul_assoc ((↑(-j):ℂ) * I)] at he
  rw [h0, h1, sub_self, intervalIntegral.integral_const_mul] at he
  rw [coeff, coeff, he, real_smul, real_smul, Int.cast_neg]
  ring

/-- 周期光滑函数的 Fourier 系数绝对收敛。若 $`f:\mathbb R\to\mathbb C` 光滑且以 $`2\pi` 为周期，
则 $`\sum_{k=0}^\infty|\hat f(k)|<\infty`。 -/
theorem coeff_summable (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π)) :
    Summable (fun k : ℕ => coeff f k) := by
  let C := (1 / (2*π:ℝ)) * ∫ t : ℝ in 0..2*π, ‖deriv (deriv f) t‖
  have hb (j : ℤ) : ‖coeff (deriv (deriv f)) j‖ ≤ C := by
    rw [coeff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := intervalIntegral.norm_integral_le_integral_norm
      (f := fun t => harmonic (-j) t * deriv (deriv f) t) (μ := MeasureTheory.volume) Real.two_pi_pos.le
    simpa only [norm_mul, (harmonic_props _ _).1, one_mul] using h
  apply (summable_nat_add_iff 1).mp
  have hg := (summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv.mpr
    (by decide : 1 < 2)).mul_left C)
  refine Summable.of_norm_bounded hg ?_
  intro k
  have e := hb (k+1)
  rw [coeff_deriv (contDiff_infty_iff_deriv.mp hs).2 (deriv_periodic hp), coeff_deriv hs hp] at e
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, norm_mul, Complex.norm_I, mul_one,
    ← ofReal_natCast, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < (k:ℝ)+1 by positivity)] at e
  push_cast
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  convert e using 1
  ring

/-- 微分后移位的 Fourier 系数。若 $`f` 光滑且以 $`2\pi` 为周期，置
$`g(t)=-\mathrm i e^{-\mathrm it}f'(t)`，则对每个 $`j\in\mathbb Z`，
$`\hat g(j)=(j+1)\hat f(j+1)`。 -/
theorem coeff_next (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π)) (j : ℤ) :
    coeff (nextTrace f) j = ((j:ℂ)+1) * coeff f (j+1) := by
  have e (t : ℝ) : harmonic (-j) t * nextTrace f t =
      -I * (harmonic (-(j+1)) t * deriv f t) := by
    rw [nextTrace, harmonic, harmonic, harmonic,
      show ((↑(-(j+1)):ℂ) * t * I) =
        ((↑(-j):ℂ) * t * I) + ((↑(-1:ℤ):ℂ) * t * I) by push_cast; ring,
      Complex.exp_add]
    ring
  rw [show coeff (nextTrace f) j = -I * coeff (deriv f) (j+1) by
        simp only [coeff, e, intervalIntegral.integral_const_mul, real_smul]; ring,
    coeff_deriv hs hp]
  push_cast
  ring_nf
  simp [Complex.I_sq]

end GeometricAnalysis.HarmonicExtension
end

set_option doc.verso true
@[expose] public noncomputable section
namespace GeometricAnalysis.HarmonicExtension

open Metric Set Filter InnerProductSpace
open scoped Topology Laplacian ContDiff ComplexConjugate

set_option backward.isDefEq.respectTransparency false

open Complex
open scoped Real

variable {f : ℝ → ℂ}

def diskSeries (f : ℝ → ℂ) (z : ℂ) := ∑' k : ℕ, coeff f k * z ^ k

/-- 非负模幂级数在闭盘连续。若 $`f:\mathbb R\to\mathbb C` 光滑且以 $`2\pi` 为周期，
则 $`Y(z)=\sum_{k\ge0}\hat f(k)z^k` 在 $`\bar D` 连续。 -/
theorem series_continuous (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π)) :
    ContinuousOn (diskSeries f) (closedBall 0 1) := by
  refine continuousOn_tsum (f := fun (k : ℕ) z => coeff f k * z ^ k)
    (fun k => by fun_prop) (coeff_summable hs hp).norm ?_
  intro k z hz
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (mem_closedBall_zero_iff.mp hz))

def complexRight : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℂ ℂ ℂ (ContinuousLinearMap.id ℝ ℂ)

end GeometricAnalysis.HarmonicExtension
end

set_option doc.verso true
@[expose] public noncomputable section
namespace GeometricAnalysis.HarmonicExtension

open Metric Set Filter InnerProductSpace ConformalCalculus
open scoped Topology Laplacian ContDiff ComplexConjugate

set_option backward.isDefEq.respectTransparency false

open Complex
open scoped Real

variable {f : ℝ → ℂ}

open DiskTools
variable {u : ℂ → ℂ}

/-- 由闭盘去点图得到的光滑扩张。若 $`u:\mathbb C\to\mathbb C` 在闭单位盘相对光滑，
则存在 $`g:\mathbb C\to\mathbb C` 在 $`\mathbb C\setminus\{1\}` 光滑，
且在 $`\bar D\setminus\{1\}` 与 $`u` 相等。 -/
theorem punctured_extension (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) :
    ∃ g : ℂ → ℂ, (∀ z, z ≠ 1 → ContDiffAt ℝ ∞ g z) ∧ EqOn g u cayleyDisk := by
  have hm : MapsTo cayley Hbar cayleyDisk := TauCeti.bijOn_sub_I_div_add_I_im_nonneg.mapsTo
  have hv : ContDiffOn ℝ ∞ (u ∘ cayley) Hbar :=
    hu.comp (fun _ hz => ((cayley_smooth hz).restrict_scalars ℝ).contDiffWithinAt)
      (fun _ hz => (hm hz).1)
  have hs : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  have h : ContDiffOn ℝ ∞ ((u ∘ cayley) ∘ equivRealProdCLM.symm ∘ Prod.swap) (Ici 0 ×ˢ univ) :=
    hv.comp (equivRealProdCLM.symm.contDiff.comp hs).contDiffOn fun _ hx => hx.1
  obtain ⟨g, hg, he⟩ := TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_Ici_prod h
  let w := g ∘ Prod.swap ∘ equivRealProdCLM
  have hw : ContDiff ℝ ∞ w := hg.comp (hs.comp equivRealProdCLM.contDiff)
  have ew : EqOn w (u ∘ cayley) Hbar := by
    intro z hz
    exact (he (show Prod.swap (equivRealProdCLM z) ∈ Ici 0 ×ˢ univ from ⟨hz, mem_univ _⟩)).trans
      (congrArg (u ∘ cayley) (equivRealProdCLM.symm_apply_apply z))
  refine ⟨w ∘ fromDisk, fun z hz => hw.contDiffAt.comp z (fromDisk_smooth hz), ?_⟩
  intro z hz
  have hz' : fromDisk z ∈ Hbar := TauCeti.bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo hz
  exact (ew hz').trans (congrArg u (TauCeti.sub_I_div_add_I_I_mul_one_add_div_one_sub
    (show z ≠ 1 from hz.2)))

/-- 闭圆盘复值函数的光滑扩张。若 $`u:\mathbb C\to\mathbb C` 在闭单位盘相对光滑，
则存在全平面光滑 $`g:\mathbb C\to\mathbb C` 与 $`u` 在闭盘上一致。 -/
theorem closed_extension (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ EqOn g u (closedBall 0 1) := by
  have hm : MapsTo (fun z : ℂ => -z) (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    simpa using hz
  obtain ⟨g, hg, eg⟩ := punctured_extension hu
  obtain ⟨r, hr, er⟩ := punctured_extension (hu.comp contDiffOn_id.neg hm)
  let a (z : ℂ) := (Real.smoothTransition (z.re + 1/2) : ℂ)
  have ha : ContDiff ℝ ∞ a := ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (reCLM.contDiff.add contDiff_const))
  have hp : ∀ᶠ z : ℂ in 𝓝 1, a z = 1 := by
    filter_upwards [((continuous_re.continuousAt.add continuousAt_const).eventually
      (lt_mem_nhds (show (1:ℝ) < (1:ℂ).re + 1/2 by norm_num)))] with z hz
    unfold a
    simp only [Pi.add_apply] at hz
    rw [Real.smoothTransition.one_of_one_le (le_of_lt hz), ofReal_one]
  have hn : ∀ᶠ z : ℂ in 𝓝 (-1), a z = 0 := by
    filter_upwards [((continuous_re.continuousAt.add continuousAt_const).eventually
      (gt_mem_nhds (show (-1:ℂ).re + 1/2 < (0:ℝ) by norm_num)))] with z hz
    unfold a
    simp only [Pi.add_apply] at hz
    rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hz), ofReal_zero]
  refine ⟨fun z => (1-a z) * g z + a z * r (-z), ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    apply ContDiffAt.add
    · by_cases e : z = 1
      · subst z
        exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq <|
          hp.mono fun w hw => by simp [hw]
      exact (contDiffAt_const.sub ha.contDiffAt).mul (hg z e)
    · by_cases e : z = -1
      · subst z
        exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq <|
          hn.mono fun w hw => by simp [hw]
      exact ha.contDiffAt.mul ((hr _ (fun hx => e (neg_eq_iff_eq_neg.mp hx) : -z ≠ 1)).comp z contDiffAt_id.neg)
  · intro z hz
    have e₁ : (1-a z) * g z = (1-a z) * u z := by
      by_cases e : z = 1
      · subst z
        simp [hp.self_of_nhds]
      rw [eg (show z ∈ cayleyDisk from ⟨hz,e⟩)]
    have e₂ : a z * r (-z) = a z * u z := by
      by_cases e : z = -1
      · subst z
        simp [hn.self_of_nhds]
      rw [er (show -z ∈ cayleyDisk from ⟨hm hz, show -z ≠ 1 from fun hx => e (neg_eq_iff_eq_neg.mp hx)⟩)]
      simp
    dsimp only
    rw [e₁, e₂]
    ring

end GeometricAnalysis.HarmonicExtension
end
