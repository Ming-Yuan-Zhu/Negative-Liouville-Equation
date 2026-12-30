module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.InitialSolution
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Criterion

set_option doc.verso true

/-!
# 保势同伦的基准解与一阶平衡条件
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {c a : ℝ} {K G H h : Scalar} {x : ℂ}

/-- **基准解上的一阶平衡量**　对 $`w\in\mathbb C` 置
$`B_s(w)=\int_D (DK-DG)[V_w]e^{u_s}+2\int_Y DH[V_w]e^{u_s/2}`。 -/
@[expose] def initialResidual (K G H : Scalar) (s : Solution) (w : ℂ) : ℝ :=
  (∫ z, (fderiv ℝ K z - fderiv ℝ G z) (kwField w z) * exp (s.u z) ∂area) +
    2 * (∫ z, kwDir H w z * exp (s.u z / 2) ∂ds)

/-- **一阶平衡量的实线性**　若 $`K,G,H` 在闭盘各点附近为 $`C^1`，则对任一原解
$`s` 以及 $`r,l\in\mathbb R,u,v\in\mathbb C`，有 $`B_s(ru+lv)=rB_s(u)+lB_s(v)`。 -/
theorem initialResidual_combine (hK : Test K) (hG : Test G) (hH : Test H)
    (s : Solution) (r l : ℝ) (u v : ℂ) :
    initialResidual K G H s (r • u + l • v) =
      r * initialResidual K G H s u + l * initialResidual K G H s v := by
  let b := fun w z ↦ (fderiv ℝ K z - fderiv ℝ G z) (kwField w z) * exp (s.u z)
  let j := fun w z ↦ kwDir H w z * exp (s.u z / 2)
  have hi (w : ℂ) : Integrable (b w) area :=
    int_area (((kw_deriv_cont hK w).sub (kw_deriv_cont hG w)).mul s.reg.cont.rexp)
  have hj (w : ℂ) : Integrable (j w) ds :=
    int_ds (((kw_deriv_cont hH w).mono sphere_subset_closedBall).mul
      (s.reg.trace.div_const 2).rexp)
  have e₁ : b (r • u + l • v) = fun z ↦ r * b u z + l * b v z := by
    funext z
    unfold b
    rw [kwField_combine,map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    ring
  have e₂ : j (r • u + l • v) = fun z ↦ r * j u z + l * j v z := by
    funext z
    unfold j kwDir
    rw [kwField_combine,map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    ring
  change (∫ z, b (r • u + l • v) z ∂area) + 2 * (∫ z, j (r • u + l • v) z ∂ds) =
    r * ((∫ z, b u z ∂area) + 2 * (∫ z, j u z ∂ds)) +
    l * ((∫ z, b v z ∂area) + 2 * (∫ z, j v z ∂ds))
  rw [e₁,e₂,integral_add ((hi u).const_mul r) ((hi v).const_mul l),
    integral_add ((hj u).const_mul r) ((hj v).const_mul l)]
  simp only [integral_const_mul]
  ring

/-- **一阶矩与原积分的精确换算**　设 $`c<a<2c, |x|<1`，
$`K,G,H` 在闭盘每点附近为 $`C^1`，$`H` 在开盘调和。若原解 $`s` 的边界密度为
$`J_x/(a-c)` 且对每个闭盘连续函数 $`b` 有
$`\int_D b e^{u_s}=\int_D f_{c,a}(b\circ m_{-x})`，则每个 $`w\in\mathbb C` 满足
$`B_s(I_x w)=-(4\pi/a)(1-|x|^2) M_w(x)`。 -/
theorem initialResidual_eq (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) (hx : ‖x‖ < 1) (s : Solution)
    (hB : ∀ z ∈ Y, exp (s.u z / 2) = jac x z / (a-c))
    (hA : ∀ b : Scalar, ContinuousOn b X →
      (∫ z, b z * exp (s.u z) ∂area) =
        ∫ z, initialDensity c a z * b (mob (-x) z) ∂area) (w : ℂ) :
    initialResidual K G H s (initialField x w) =
      -(4*π/a) * (1-‖x‖^2) * initialComponent c a K G H w x := by
  let u := initialField x w
  let b := fun z ↦ (fderiv ℝ K z - fderiv ℝ G z) (kwField u z)
  have hc : ContinuousOn b X := (kw_deriv_cont hK u).sub (kw_deriv_cont hG u)
  have he : (∫ z, kwDir H u z * exp (s.u z / 2) ∂ds) =
      2 * π * (-(1-‖x‖^2) * fderiv ℝ H x w) / (a-c) := by
    calc
      _ = ∫ z, (kwDir H u z * jac x z) / (a-c) ∂ds := by
        refine integral_congr_ae ?_
        filter_upwards [ds_mem] with z hz
        rw [hB z hz]
        ring
      _ = _ := by
        rw [integral_div,kw_harmonic_weight hH hhar u hx,kwDir]
        unfold u
        rw [kwField_initialField,map_smul,smul_eq_mul]
  have hq : 0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  have ha : 0 < a := by linarith
  have hd := sub_pos.mpr hca
  change (∫ z, b z * exp (s.u z) ∂area) + 2 * (∫ z, kwDir H u z * exp (s.u z / 2) ∂ds) = _
  rw [hA b hc,he,initialComponent,initialArea]
  unfold b u
  field_simp
  ring

/-- **绕数非零给出满足全部一阶平衡式的常数据解**　若 $`c<a<2c`，
$`K,G,H` 在闭盘每点附近为 $`C^1`，$`K<0` 于闭盘，$`H` 在开盘调和且
$`H>\sqrt{|K|}` 于圆周，$`G` 在圆周附近等于规定的路径修正，
$`\operatorname{wind}_Y(\nabla\Phi,0)\ne0`，则存在 $`|x|<1` 和原弱解
$`s`，其系数为 $`a^2-2ac,c`，解为 $`U_x`，边界密度为 $`J_x/(a-c)`，
且 $`\int_D (DK-DG)[V_w]e^{u_s}+2\int_Y DH[V_w]e^{u_s/2}=0`
对一切 $`w\in\mathbb C` 成立。 -/
theorem winding_initial_balance (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hk : ∀ p ∈ X, K p < 0) (hh : ∀ p ∈ Y, √|K p| < H p)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1))
    (he : ∀ p ∈ Y, G =ᶠ[𝓝 p] pathCorrection c a K H)
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    ∃ x ∈ ball (0:ℂ) 1, ∃ s : Solution, s.K = (fun _ ↦ a^2-2*a*c) ∧
      s.h = (fun _ ↦ c) ∧ s.u = orbitProfile c a x ∧ (∀ z ∈ Y, exp (s.u z / 2) = jac x z / (a-c)) ∧
      ∀ w, initialResidual K G H s w = 0 := by
  obtain ⟨x,hx,heq⟩ := (initialVector_winding hca hac hK hG hH hk hh he hw).2
  have hx' := mem_ball_zero_iff.mp hx
  obtain ⟨s,hk',hh',hU,hB,hA⟩ := initial_solution hca hac hx'
  have h₁ : initialComponent c a K G H 1 x = 0 := congrArg Complex.re heq
  have h₂ : initialComponent c a K G H Complex.I x = 0 := congrArg Complex.im heq
  have hq := initialResidual_eq hca hac hK hG hH hhar hx' s hB hA
  refine ⟨x,hx,s,hk',hh',hU,hB,?_⟩
  intro w
  obtain ⟨r,l,rfl⟩ := initialField_span hx' w
  rw [initialResidual_combine hK hG hH,hq,hq,h₁,h₂]
  ring

end GeometricAnalysis.NegativeLiouville
end

