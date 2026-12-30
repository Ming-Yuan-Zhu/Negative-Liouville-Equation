module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Angle
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 展开后的边界曲率方程
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped ComplexConjugate
open Complex (I)

/-- **超临界半径**　若 $`\kappa>0,H>\sqrt\kappa`，则存在 $`0<c<1` 使
$`H=\sqrt\kappa(1+c^2)/(2c)`。 -/
theorem supercritical_radius {κ H : ℝ} (hk : 0 < κ) (hh : √κ < H) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ H = √κ * (1+c^2) / (2*c) := by
  let P := fun c : ℝ ↦ √κ * (1+c^2) - H * (2*c)
  have h0 : 0 < P 0 := by simp [P,hk]
  have h1 : P 1 < 0 := by simp only [P]; linarith
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc' zero_le_one
    (show ContinuousOn P (Icc 0 1) by unfold P; fun_prop) (show (0 : ℝ) ∈ Icc (P 1) (P 0)
      from ⟨h1.le,h0.le⟩)
  have hp := lt_of_le_of_ne hc.1 (fun h ↦ h0.ne (he.symm.trans (congrArg P h.symm)))
  refine ⟨c,hp,lt_of_le_of_ne hc.2 (fun h ↦ h1.ne ((congrArg P h.symm).trans he)),?_⟩
  exact (eq_div_iff (by positivity : (2:ℝ)*c ≠ 0)).mpr (sub_eq_zero.mp he).symm

/-- **由边界法向导数求转角速度**　设 $`\kappa>0,0<c<1`，
$`H=\sqrt\kappa(1+c^2)/(2c)`，$`t,b\in\mathbb R,x,u\in\mathbb C`，
$`|x|<1,u\ne0`。若 $`\kappa e^t=4|u|^2/(1-|x|^2)^2`，
$`2b=2(He^{t/2}-1)-4\operatorname{Re}(\bar x u)/(1-|x|^2)`，则
$`c(1+b)(1-|x|^2)=|u|(1+c^2-2c\operatorname{Re}(x\overline{u/|u|}))`。 -/
theorem turning_law {κ H c t b : ℝ} {x u : ℂ} (hk : 0 < κ) (hc : 0 < c) (_hc' : c < 1)
    (hH : H = √κ * (1+c^2) / (2*c)) (hx : ‖x‖ < 1) (hu : u ≠ 0)
    (hm : κ * exp t = 4 * ‖u‖^2 / (1-‖x‖^2)^2)
    (hn : 2*b = 2 * (H * exp (t/2) - 1) - 4 * (conj x * u).re / (1-‖x‖^2)) :
    c*(1+b)*(1-‖x‖^2) =
      ‖u‖ * (1+c^2-2*c*(x * conj (u / (‖u‖:ℂ))).re) := by
  have hd : 0 < 1-‖x‖^2 := by nlinarith [norm_nonneg x]
  have hr := norm_pos_iff.mpr hu
  have he : √κ * exp (t/2) * (1-‖x‖^2) = 2 * ‖u‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt hk.le,show exp (t/2)^2 = exp t by
      rw [sq,← exp_add,add_halves],mul_pow]
    linarith [(eq_div_iff (pow_ne_zero 2 hd.ne')).mp hm]
  have hs : (x * conj (u / (‖u‖:ℂ))).re * ‖u‖ = (conj x * u).re := by
    have hreal (a : ℂ) (s : ℝ) : (a * s).re = a.re * s := by simp
    rw [← hreal,mul_assoc,map_div₀,Complex.conj_ofReal,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    simp
  have ht : (2*(H*exp (t/2)-1)-2*b)*(1-‖x‖^2) = 4*(conj x * u).re := by
    have heq : 2*(H*exp (t/2)-1)-2*b = 4*(conj x * u).re / (1-‖x‖^2) := by
      linarith
    exact (eq_div_iff hd.ne').mp heq
  have hf : c * H * exp (t/2) * (1-‖x‖^2) = (1+c^2)*‖u‖ := by
    rw [hH]
    field_simp
    exact he
  linarith only [hf,congrArg (fun x ↦ c*x) ht,congrArg (fun x ↦ c*x) hs]

/-- **展开映射的边界归心**　设 $`q\in Y,\ \kappa>0,\ 0<c<1`，
$`H=\sqrt\kappa(1+c^2)/(2c)`。设 $`G,J,L:\mathbb C\to\mathbb C`，
$`v:\mathbb C\to\mathbb R`。若在 $`Y\setminus\{q\}` 上 $`|G|<1`，
$`\kappa e^v=4|J|^2/(1-|G|^2)^2`，$`G,J` 沿闭盘的复导数分别为 $`J,L`，
且 $`2\operatorname{Re}(z L/J)=2(He^{v/2}-1)-
4\operatorname{Re}(\bar G zJ)/(1-|G|^2)`，
则存在 $`|a|<1` 使 $`|m_a(G)|=c` 于 $`Y\setminus\{q\}`。 -/
theorem center_boundary {q : ℂ} {G J L : ℂ → ℂ} {v : Scalar} {κ H c : ℝ}
    (hq : q ∈ Y) (hk : 0 < κ) (hc : 0 < c) (hc' : c < 1)
    (hH : H = √κ * (1+c^2) / (2*c))
    (hj : ∀ z ∈ Y, z ≠ q → ‖G z‖ < 1 ∧
      κ * exp (v z) = 4 * ‖J z‖^2 / (1-‖G z‖^2)^2 ∧
      HasDerivWithinAt G (J z) X z ∧ HasDerivWithinAt J (L z) X z ∧
      2 * (z * L z / J z).re = 2 * (H * exp (v z/2) - 1) -
        4 * (conj (G z) * z * J z).re / (1-‖G z‖^2)) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ ∀ z ∈ Y, z ≠ q → ‖mob a (G z)‖ = c := by
  obtain ⟨hY,hγ,himg⟩ := puncturedArc_spec hq
  let γ := puncturedArc q
  let u := fun t ↦ γ t * J (γ t)
  let n := fun t ↦ u t / (‖u t‖ : ℂ)
  let x := G ∘ γ
  suffices ha : ∃ a : ℂ, ‖a‖ < 1 ∧ ∀ t ∈ Ioo (-π) π, ‖mob a (x t)‖ = c by
    obtain ⟨a,h₁,h₂⟩ := ha
    refine ⟨a,h₁,fun z hz hn ↦ ?_⟩
    obtain ⟨t,ht,rfl⟩ := himg.symm.subset (show z ∈ Y \ {q} from ⟨hz,hn⟩)
    exact h₂ t ht
  refine arcCenter_constant hc hc' x n ?_
  intro t ht
  let z := γ t
  have hz : z ∈ Y := hY t
  have hn : z ≠ q := (himg.subset (mem_image_of_mem _ ht)).2
  obtain ⟨hm,he,hG,hJ,hb⟩ := hj z hz hn
  have hjn : J z ≠ 0 := by
    intro h
    simp [h,hk.ne'] at he
  have hu : ‖u t‖ = ‖J z‖ := by
    change ‖z * J z‖ = _
    rw [norm_mul,mem_sphere_zero_iff_norm.mp hz,one_mul]
  have hr : ‖u t‖ ≠ 0 := hu.trans_ne (norm_ne_zero_iff.mpr hjn)
  have hN : (‖u t‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let b := z * L z / J z
  refine ⟨hm,?_,‖u t‖, (1+b).re,?_,?_,?_⟩
  · unfold n
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self hr]
  · refine (hG.scomp_hasDerivAt t (hγ t) (fun a ↦ sphere_subset_closedBall (hY a))).congr_deriv ?_
    change I * z * J z = I * (‖u t‖:ℂ) * (u t / (‖u t‖:ℂ))
    rw [mul_assoc I (‖u t‖:ℂ),mul_div_cancel₀ _ hN]
    exact mul_assoc _ _ _
  · apply angle_derivative (norm_ne_zero_iff.mp hr)
    have hJ' := hJ.scomp_hasDerivAt t (hγ t) (fun a ↦ sphere_subset_closedBall (hY a))
    refine ((hγ t).mul hJ').congr_deriv ?_
    change I * z * J z + z * (I * z * L z) = I * (1 + z * L z / J z) * (z * J z)
    field_simp
  · rw [Complex.add_re,Complex.one_re]
    rw [← hu] at he
    rw [mul_assoc (conj (G z))] at hb
    exact turning_law hk hc hc' hH hm (norm_ne_zero_iff.mp hr) he hb

end GeometricAnalysis.NegativeLiouville
end
