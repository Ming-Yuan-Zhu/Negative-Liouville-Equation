module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.HarmonicExtensionSeries
import Mathlib.Analysis.Fourier.AddCircle

set_option doc.verso true

/-!
# 实值边界数据的 Fourier 复原
-/

public noncomputable section
open Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.HarmonicExtension Complex
open scoped ComplexConjugate Real

variable {f : ℝ → ℂ}

/-- **整数频率的共轭**　对 $`j\in\mathbb Z,t\in\mathbb R`，
有 $`e^{-ijt}=\overline{e^{ijt}}`。 -/
theorem trace_frequency_neg (j : ℤ) (t : ℝ) :
    harmonic (-j) t = conj (harmonic j t) := by
  simp [harmonic,← Complex.exp_conj]

/-- **实值周期迹的 Fourier 系数共轭对称性**　若 $`f:\mathbb R\to\mathbb C`
连续且实值，则对每个 $`j\in\mathbb Z`，
$`\hat f(-j)=\overline{\hat f(j)}`，其中系数在 $`[0,2\pi]` 上计算。 -/
theorem trace_coeff_neg (hc : Continuous f) (hr : ∀ t, conj (f t) = f t) (j : ℤ) :
    coeff f (-j) = conj (coeff f j) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hL (z : ℂ) : L z = conj z := rfl
  have hi : IntervalIntegrable (fun t ↦ harmonic (-j) t * f t) volume 0 (2*π) :=
    ((show Continuous (harmonic (-j)) by unfold harmonic;fun_prop).mul hc).intervalIntegrable _ _
  change _ = L (coeff f j)
  rw [coeff,coeff,map_smul,← L.intervalIntegral_comp_comm hi]
  simp only [hL,map_mul,hr,← trace_frequency_neg]

/-- **实值光滑周期迹由正频率投影复原**　若 $`f:\mathbb R\to\mathbb C` 光滑、
$`2\pi` 周期且实值，记 $`Y_f(z)=\sum_{k\ge0}\hat f(k)z^k`。则对全部
$`t\in\mathbb R` 有 $`f(t)=2\Re Y_f(e^{it})-\hat f(0)`。 -/
theorem positive_series_trace (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π))
    (hr : ∀ t, conj (f t) = f t) (t : ℝ) :
    f t = 2 * (diskSeries f (circleMap 0 1 t)).re - coeff f 0 := by
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hc : Continuous (hp.lift : AddCircle (2 * π) → ℂ) := by
    rw [← AddCircle.liftIco_eq_periodicLift hp 0]
    exact AddCircle.liftIco_continuous (hp 0).symm hs.continuous.continuousOn
  let F : C(AddCircle (2 * π), ℂ) := ⟨hp.lift,hc⟩
  have hF (x : ℝ) : F x = f x := hp.lift_coe x
  have hex (j : ℤ) (x : ℝ) :
      AddCircle.fourier j (x : AddCircle (2 * π)) = harmonic j x := by
    rw [AddCircle.fourier_coe_apply,harmonic]
    congr 1
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')]
    push_cast
    ring
  have he : AddCircle.fourierCoeff F = coeff f := by
    funext j
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,coeff]
    simp_rw [hex,smul_eq_mul,hF]
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hL (z : ℂ) : L z = conj z := rfl
  have hu : Summable (AddCircle.fourierCoeff F) := by
    rw [he]
    refine Summable.of_nat_of_neg (coeff_summable hs hp) ?_
    simp_rw [trace_coeff_neg hs.continuous hr]
    exact ((coeff_summable hs hp).hasSum.mapL L).summable
  have e := AddCircle.hasSum_fourier_series_apply_of_summable (f := F) hu t
  simp only [hF,he,hex,smul_eq_mul] at e
  have eh (k : ℕ) : harmonic k t = circleMap 0 1 t ^ k := by
    rw [harmonic,circleMap_zero,ofReal_one,one_mul,Int.cast_natCast,mul_assoc,
      Complex.exp_natCast_mul]
  have hpos : HasSum (fun k : ℕ ↦ coeff f k * harmonic k t) (diskSeries f (circleMap 0 1 t)) := by
    have hm : Summable (fun k : ℕ ↦ coeff f k * harmonic k t) := by
      refine Summable.of_norm_bounded (coeff_summable hs hp).norm fun k ↦ ?_
      rw [norm_mul,(harmonic_props _ _).1,mul_one]
    simpa only [diskSeries,eh] using hm.hasSum
  have hneg : HasSum (fun k : ℕ ↦ coeff f (-k) * harmonic (-k) t)
      (conj (diskSeries f (circleMap 0 1 t))) := by
    simpa only [trace_coeff_neg hs.continuous hr,trace_frequency_neg,hL,map_mul] using hpos.mapL L
  have h := e.unique (HasSum.of_nat_of_neg hpos hneg)
  have hzero : harmonic 0 t = 1 := by simp [harmonic]
  simpa only [hzero,mul_one,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat] using h

end GeometricAnalysis.NegativeLiouville
end

