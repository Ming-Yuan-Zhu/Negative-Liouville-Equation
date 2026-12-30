module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Mobius
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 超临界常测地曲率边界弧的圆心
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped ComplexConjugate
open Complex (I)

@[expose] def arcCenter (c : ℝ) (x n : ℂ) := -mob x (c * n)

/-- **常测地曲率的圆心导数**　设 $`0<c<1`，$`t,r,A\in\mathbb R`，
$`x,n:\mathbb R\to\mathbb C` 在 $`t` 处满足 $`|x|<1,|n|=1`，
$`x'=irn,n'=iAn` 以及
$`cA(1-|x|^2)=r(1+c^2-2c\operatorname{Re}(x\bar n))`。
则 $`(x-cn)/(1-c n\bar x)` 在 $`t` 的导数为零。 -/
theorem arcCenter_deriv {c r A t : ℝ} {x n : ℝ → ℂ} (hc : 0 < c) (hc' : c < 1)
    (hx : ‖x t‖ < 1) (hn : ‖n t‖ = 1)
    (hd : HasDerivAt x (I * r * n t) t) (he : HasDerivAt n (I * A * n t) t)
    (hk : c*A*(1-‖x t‖^2) = r*(1+c^2-2*c*(x t * conj (n t)).re)) :
    HasDerivAt (fun u ↦ arcCenter c (x u) (n u)) 0 t := by
  have hcn : ‖(c:ℂ) * n t‖ < 1 := by
    rwa [norm_mul,hn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_one]
  have hden := mob_den hx (mem_closedBall_zero_iff.mpr hcn.le)
  have hf := he.const_mul (c:ℂ)
  have hh : HasDerivAt (fun u ↦ conj (x u)) (conj (I * r * n t)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have ha := ((hf.sub hd).div ((hh.mul hf).const_sub (1:ℂ)) hden).neg
  refine ha.congr_deriv ?_
  have h : (c:ℂ)*A*(1-x t*conj (x t)) =
      r*(1+(c:ℂ)^2-c*(x t * conj (n t) + conj (x t) * n t)) := by
    have h' := congrArg Complex.ofReal hk
    rw [Complex.mul_conj,← Complex.sq_norm]
    have h₂ : x t * conj (n t) + conj (x t) * n t =
        2 * ((x t * conj (n t)).re : ℂ) := by
      simpa using Complex.add_conj (x t * conj (n t))
    rw [h₂]
    push_cast at h' ⊢
    linear_combination h'
  have nh : n t * conj (n t) = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hn]; norm_num
  simp only [Pi.mul_apply,Pi.sub_apply,map_mul,Complex.conj_ofReal,Complex.conj_I]
  apply neg_eq_zero.mpr
  apply div_eq_zero_iff.mpr
  left
  linear_combination I * n t * h - I * n t * r * (c:ℂ)^2 * nh

/-- **圆心归一化**　若 $`|x|<1,|n|=1,0<c<1`，则
$`a=(x-cn)/(1-cn\bar x)` 满足 $`|a|<1, |m_a(x)|=c`。 -/
theorem arcCenter_norm {c : ℝ} {x n : ℂ} (hc : 0 < c) (hc' : c < 1)
    (hx : ‖x‖ < 1) (hn : ‖n‖ = 1) :
    ‖arcCenter c x n‖ < 1 ∧ ‖mob (arcCenter c x n) x‖ = c := by
  have hcn : ‖(c:ℂ) * n‖ = c := by
    rw [norm_mul,hn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_one]
  have hd := mem_ball_zero_iff.mpr (hcn.trans_lt hc')
  let a := arcCenter c x n
  have he : mob x a = -((c:ℂ) * n) := by
    have h : mob x a = -mob (-x) (mob x (c*n)) := by
      simp only [a,arcCenter,mob,star_neg,neg_mul,mul_neg]
      ring
    rw [h,mob_inv hx (ball_subset_closedBall hd)]
  have hden : ‖1 - star a*x‖ = ‖1 - star x*a‖ := by
    rw [← Complex.norm_conj (1 - star a*x)]
    change ‖conj (1 - conj a*x)‖ = ‖1 - conj x*a‖
    simp [mul_comm]
  constructor
  · rw [arcCenter,norm_neg]
    exact mem_ball_zero_iff.mp (mob_D hx hd)
  rw [show arcCenter c x n = a from rfl,mob,norm_div,hden,norm_sub_rev,← norm_div]
  change ‖mob x a‖ = c
  rw [he,norm_neg,hcn]

/-- **常测地曲率弧的圆周像**　设 $`0<c<1`，$`x,n:(-\pi,\pi)\to\mathbb C`
处处满足 $`|x|<1,|n|=1`，且在每一点存在 $`r,A\in\mathbb R` 使
$`x'=irn,n'=iAn` 以及 $`cA(1-|x|^2)=r(1+c^2-2c\operatorname{Re}(x\bar n))`。
则存在 $`|a|<1`，使 $`|m_a(x(t))|=c` 在整个区间成立。 -/
theorem arcCenter_constant {c : ℝ} (hc : 0 < c) (hc' : c < 1) (x n : ℝ → ℂ)
    (h : ∀ t ∈ Ioo (-π) π, ‖x t‖ < 1 ∧ ‖n t‖ = 1 ∧ ∃ r A : ℝ,
      HasDerivAt x (I * r * n t) t ∧ HasDerivAt n (I * A * n t) t ∧
      c*A*(1-‖x t‖^2) = r*(1+c^2-2*c*(x t * conj (n t)).re)) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ ∀ t ∈ Ioo (-π) π, ‖mob a (x t)‖ = c := by
  let f := fun t ↦ arcCenter c (x t) (n t)
  have hf (t : ℝ) (ht : t ∈ Ioo (-π) π) : HasDerivAt f 0 t := by
    obtain ⟨hx,hn,r,A,hd,he,hk⟩ := h t ht
    exact arcCenter_deriv hc hc' hx hn hd he hk
  have h0 : (0 : ℝ) ∈ Ioo (-π) π := ⟨neg_neg_of_pos pi_pos,pi_pos⟩
  refine ⟨f 0,(arcCenter_norm hc hc' (h 0 h0).1 (h 0 h0).2.1).1,fun t ht ↦ ?_⟩
  have he : f 0 = f t := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu ↦ (hf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hf u hu).deriv) h0 ht
  rw [he]
  exact (arcCenter_norm hc hc' (h t ht).1 (h t ht).2.1).2

end GeometricAnalysis.NegativeLiouville
end
