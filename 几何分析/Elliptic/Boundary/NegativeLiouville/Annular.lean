module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Jacobi
import «几何分析».Elliptic.Boundary.NegativeLiouville.Truncation

set_option doc.verso true

/-!
# 去点圆盘的环带测试函数
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **闭支集避开中心的环带测试函数**

存在常数 $`C>0`，使得对任意 $`q\in X=\overline D`，$`R>0` 和 $`0<t<R/4`，
存在圆盘测试函数 $`\eta` 满足 $`q\notin\operatorname{supp}\eta`，
$`X\cap\operatorname{supp}\eta\subseteq B_R(q)`（支集指闭支集）。
对每个 $`x\in X` 且 $`t\le |x-q|\le R/4`，有 $`\eta(x)=1`，并且
$`\int_D|\nabla\eta|^2\,dA\le C`。 -/
theorem annular_test :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℂ) (R t : ℝ), q ∈ X → 0 < R → 0 < t → t < R/4 →
      ∃ η : Scalar, Test η ∧ q ∉ tsupport η ∧ X ∩ tsupport η ⊆ ball q R ∧
        (∀ x ∈ X, t ≤ dist x q → dist x q ≤ R/4 → η x = 1) ∧
        (∫ x, ‖∇ η x‖ ^ 2 ∂area) ≤ C := by
  obtain ⟨C,hC,hcut⟩ := capacity_layer
  refine ⟨64*C, by positivity, ?_⟩
  intro q R t hq hR ht htr
  obtain ⟨f,hf,hsf,hef⟩ := hcut q (R/4) (by positivity)
  obtain ⟨g,hg,hsg,heg⟩ := hcut q (t/2) (by positivity)
  obtain ⟨hc,hs⟩ := truncStep_spec
  let v : Scalar := fun x ↦ 2 * (f x - g x) - 1
  let η := truncStep ∘ v
  have hv : Test v := fun x hx ↦
    (contDiffAt_const.mul ((hf x hx).sub (hg x hx))).sub contDiffAt_const
  have hη : Test η := fun x hx ↦ hc.contDiffAt.comp x (hv x hx)
  have hz (x : ℂ) (hx : x ∈ X) (he : f x = g x) : x ∉ tsupport η := by
    have hneg : v x < 0 := by simp [v, he]
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [(hv x hx).continuousAt.eventually_lt continuousAt_const hneg] with z h
    exact ((hs _).2.2.2.2.2.1 h.le).1
  refine ⟨η, hη, hz q hq ?_, ?_, ?_, ?_⟩
  · rw [(hsf q hq).2.2.1 (by rw [dist_self]; positivity),
      (hsg q hq).2.2.1 (by rw [dist_self]; positivity)]
  · intro x hx
    rw [mem_ball]
    by_contra! h
    apply hz _ hx.1 _ hx.2
    rw [(hsf x hx.1).2.2.2 (by linarith), (hsg x hx.1).2.2.2 (by linarith)]
  · intro x hx h₁ h₂
    apply (hs (v x)).2.2.2.2.2.2
    unfold v
    rw [(hsf x hx).2.2.1 h₂, (hsg x hx).2.2.2 (by linarith)]
    norm_num
  have hi : Integrable (fun x ↦ ‖∇ f x‖ ^ 2) area := int_area (hf.grad.norm.pow 2)
  have hj : Integrable (fun x ↦ ‖∇ g x‖ ^ 2) area := int_area (hg.grad.norm.pow 2)
  calc
    _ ≤ ∫ x, 32 * (‖∇ f x‖ ^ 2 + ‖∇ g x‖ ^ 2) ∂area := by
      apply integral_mono_ae (int_area (hη.grad.norm.pow 2)) ((hi.add hj).const_mul _)
      filter_upwards [area_mem] with x hx
      have hd : HasFDerivAt v ((2:ℝ) • (fderiv ℝ f x - fderiv ℝ g x)) x :=
        ((((hf x hx).differentiableAt one_ne_zero).hasFDerivAt.sub
          ((hg x hx).differentiableAt one_ne_zero).hasFDerivAt).const_smul (2:ℝ)).sub_const 1
      have hgrad : ∇ η x = truncSlope (v x) • ((2:ℝ) • (∇ f x - ∇ g x)) := by
        unfold η
        rw [((hs _).2.2.1.comp_hasFDerivAt x hd).hasGradientAt.gradient]
        simp [gradient]
      have hle : ‖∇ η x‖ ≤ 4 * (‖∇ f x‖ + ‖∇ g x‖) := by
        rw [hgrad, norm_smul, norm_smul, Real.norm_of_nonneg (hs _).2.2.2.1,
          Real.norm_of_nonneg zero_le_two, ← mul_assoc]
        exact mul_le_mul (by linarith [(hs (v x)).2.2.2.2.1]) (norm_sub_le _ _)
          (norm_nonneg _) (by norm_num)
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
        (by simp only [Pi.add_apply]; nlinarith only [sq_nonneg (‖∇ f x‖ - ‖∇ g x‖)])
    _ ≤ 64*C := by
      rw [integral_const_mul, integral_add hi hj]
      linarith only [hef,heg]

end GeometricAnalysis.NegativeLiouville
end
