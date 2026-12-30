module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.ArcCenter
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 圆周参数和单位法向量的转角导数
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped ComplexConjugate
open Complex (I)

/-- **单位向量的转角导数**　若 $`u:\mathbb R\to\mathbb C` 在 $`t` 处满足
$`u(t)\ne0,u'(t)=i b u(t)`，$`b\in\mathbb C`，则 $`n=u/|u|` 满足
$`n'(t)=i\operatorname{Re}(b)n(t)`。 -/
theorem angle_derivative {u : ℝ → ℂ} {t : ℝ} {b : ℂ} (hu : u t ≠ 0)
    (hd : HasDerivAt u (I * b * u t) t) :
    HasDerivAt (fun s ↦ u s / (‖u s‖ : ℂ)) (I * b.re * (u t / (‖u t‖ : ℂ))) t := by
  have hn := norm_pos_iff.mpr hu
  have h₁ : inner ℝ (u t) (I * b * u t) = -b.im * ‖u t‖^2 := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
    change ((I * b * u t) * conj (u t)).re = _
    rw [mul_assoc,Complex.mul_conj,← Complex.sq_norm]
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]; simp
  have h₂ : HasDerivAt (fun s ↦ ‖u s‖) (-b.im * ‖u t‖) t := by
    have h := hd.norm_sq.sqrt (by positivity)
    simp only [sqrt_sq (norm_nonneg _),h₁] at h
    apply h.congr_deriv
    field_simp
  refine (hd.div h₂.ofReal_comp (Complex.ofReal_ne_zero.mpr hn.ne')).congr_deriv ?_
  have hI : I*b = I*b.re - b.im := by apply Complex.ext <;> simp
  rw [hI]
  push_cast
  field_simp
  ring

@[expose] def puncturedArc (q : ℂ) (t : ℝ) := -q * circleMap 0 1 t

/-- **去点圆周的正向参数**　设 $`q\in Y`，则 $`\gamma(t)=-qe^{it}` 满足
$`\gamma(\mathbb R)\subseteq Y`，$`\gamma'=i\gamma`，
$`\gamma((-\pi,\pi))=Y\setminus\{q\}`。 -/
theorem puncturedArc_spec {q : ℂ} (hq : q ∈ Y) :
    (∀ t, puncturedArc q t ∈ Y) ∧
    (∀ t, HasDerivAt (puncturedArc q) (I * puncturedArc q t) t) ∧
    puncturedArc q '' Ioo (-π) π = Y \ {q} := by
  have h := mem_sphere_zero_iff_norm.mp hq
  have h0 := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  have hm (t : ℝ) : puncturedArc q t ∈ Y := by
    rw [mem_sphere_zero_iff_norm,puncturedArc,norm_mul,norm_neg,h,one_mul]
    exact mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one t)
  have hp : circleMap 0 1 π = -1 := by simp [circleMap,Complex.exp_pi_mul_I]
  refine ⟨hm,fun t ↦ ((hasDerivAt_circleMap 0 1 t).const_mul (-q)).congr_deriv
    (by unfold puncturedArc; ring),?_⟩
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨hm t,?_⟩
    intro he
    change -q * circleMap 0 1 t = q at he
    have hh : circleMap 0 1 t = circleMap 0 1 π := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr h0)
      rw [hp,he]; ring
    exact ht.2.ne (eq_of_circleMap_eq one_ne_zero
      (abs_lt.mpr (by constructor <;> linarith [ht.1,ht.2,pi_pos])) hh)
  · rintro ⟨hz,hne⟩
    let w := z / -q
    have hw : ‖w‖ = 1 := by
      unfold w
      rw [norm_div,norm_neg,h,mem_sphere_zero_iff_norm.mp hz,div_one]
    have he : puncturedArc q w.arg = z := by
      have hh : circleMap 0 1 w.arg = w := by
        simpa only [hw] using circleMap_zero_norm_arg w
      rw [puncturedArc,hh]
      exact mul_div_cancel₀ _ (neg_ne_zero.mpr h0)
    refine ⟨w.arg,⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩,he⟩
    intro ha
    rw [ha,puncturedArc,hp,mul_neg_one,neg_neg] at he
    exact hne he.symm

end GeometricAnalysis.NegativeLiouville
end
