module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.InitialArea

set_option doc.verso true

/-!
# 保势路径起点的一阶矩与原绕数
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {c a : ℝ} {K G H : Scalar} {p : ℂ}

/-- **常系数轨道的一阶曲率矩分量**　取
$`M_w(x)=aDH(x)[w]/(a-c)-aJ(DK-DG,w,x)/(4\pi)`。 -/
@[expose] def initialComponent (c a : ℝ) (K G H : Scalar) (w x : ℂ) : ℝ :=
  a/(a-c) * fderiv ℝ H x w -
    a/(4*π) * initialArea c a (fun z ↦ fderiv ℝ K z - fderiv ℝ G z) w x

/-- **常系数轨道的一阶曲率矩向量**　$`M(x)=M_1(x)+iM_i(x)`。 -/
@[expose] def initialVector (c a : ℝ) (K G H : Scalar) (x : ℂ) : ℂ :=
  ⟨initialComponent c a K G H 1 x,initialComponent c a K G H Complex.I x⟩

/-- **一阶曲率矩的连续性**　若 $`c<a<2c`，$`K,G,H` 在闭盘附近为 $`C^1`，
则 $`M` 在开盘内连续。 -/
theorem initialVector_cont (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H) :
    ContinuousOn (initialVector c a K G H) (ball (0:ℂ) 1) := by
  have hc {f : Scalar} (hf : Test f) : ContinuousOn (fderiv ℝ f) X :=
    fun x hx ↦ ((hf x hx).continuousAt_fderiv (by decide)).continuousWithinAt
  have hw (w : ℂ) : ContinuousOn (initialComponent c a K G H w) (ball (0:ℂ) 1) :=
    (continuousOn_const.mul (((hc hH).mono ball_subset_closedBall).clm_apply
      continuousOn_const)).sub (continuousOn_const.mul
        (initialArea_cont hca hac ((hc hK).sub (hc hG)) w))
  have h := (hw 1).ofReal.add ((hw Complex.I).ofReal.mul
    (continuousOn_const (c := Complex.I)))
  exact h.congr fun x _ ↦ by apply Complex.ext <;> simp [initialVector]

/-- **一阶曲率矩的完整边界值**　设 $`c<a<2c`，$`K,G,H` 在闭盘附近为 $`C^1`，
在 $`p\in Y` 满足 $`K(p)<0,H(p)>\sqrt{|K(p)|}`，且 $`G` 在 $`p` 附近为
规定的路径修正。若 $`|x_n|<1,x_n\to p`，则 $`M(x_n)\to\nabla\Phi(K,H)(p)`。 -/
theorem initialVector_trace (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hp : p ∈ Y) (hk : K p < 0) (hh : √|K p| < H p)
    (he : G =ᶠ[𝓝 p] pathCorrection c a K H)
    (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ < 1) (ht : Tendsto u atTop (𝓝 p)) :
    Tendsto (fun n ↦ initialVector c a K G H (u n)) atTop (𝓝 (∇ (Phi K H) p)) := by
  have hc {f : Scalar} (hf : Test f) : ContinuousOn (fderiv ℝ f) X :=
    fun x hx ↦ ((hf x hx).continuousAt_fderiv (by decide)).continuousWithinAt
  have h (w : ℂ) : Tendsto (fun n ↦ initialComponent c a K G H w (u n)) atTop
      (𝓝 (inner ℝ (∇ (Phi K H) p) w)) := by
    have hj := initialArea_limit hca hac ((hc hK).sub (hc hG)) hu hp ht w
    have hd : Tendsto (fun n ↦ fderiv ℝ H (u n) w) atTop (𝓝 (fderiv ℝ H p w)) := by
      have hc' : ContinuousAt (fun z ↦ fderiv ℝ H z w) p :=
        ((hH p (sphere_subset_closedBall hp)).continuousAt_fderiv (by decide)).clm_apply
          continuousAt_const
      exact hc'.tendsto.comp ht
    have hv := (hd.const_mul (a/(a-c))).sub (hj.const_mul (a/(4*π)))
    convert hv using 2
    · rfl
    symm
    rw [inner_gradient_left]
    have hrel := kw_path_affine_relation hca hac hK hH hG hp hk hh he 0 w
    simp only [pathH,sub_zero,one_mul,zero_mul,add_zero] at hrel
    have ha : 0 < a := by linarith
    have hδ := sub_pos.mpr hca
    change _ - _ * (_ * (fderiv ℝ K p w - fderiv ℝ G p w)) = _
    field_simp
    linarith
  have h₁ := (h 1).ofReal
  have h₂ := (h Complex.I).ofReal.mul_const Complex.I
  convert h₁.add h₂ using 2
  · apply Complex.ext <;> simp [initialVector]
  · apply Complex.ext <;> simp [Complex.inner,-inner_gradient_left]

/-- **起点一阶矩与原势绕数一致并有内点零点**　设 $`c<a<2c`，
$`K,G,H` 在闭盘附近为 $`C^1`，$`K<0` 于闭盘，$`H>\sqrt{|K|}` 于圆周，
$`G` 在圆周附近等于路径修正项。若 $`\nabla\Phi` 的边界绕数非零，
则存在 $`0<r_0<1`，对所有 $`r_0<r<1`，$`M(r\,\cdot)` 在圆周上
无零点且与 $`\nabla\Phi` 的边界绕数相等，并存在 $`|x|<1` 使 $`M(x)=0`。 -/
theorem initialVector_winding (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hk : ∀ p ∈ X, K p < 0) (hh : ∀ p ∈ Y, √|K p| < H p)
    (he : ∀ p ∈ Y, G =ᶠ[𝓝 p] pathCorrection c a K H)
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    (∃ r₀ ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo r₀ 1,
      boundaryWinding (fun z ↦ initialVector c a K G H (r • z)) =
        boundaryWinding (∇ (Phi K H)) ∧ ∀ z ∈ Y, initialVector c a K G H (r • z) ≠ 0) ∧
      ∃ x ∈ ball (0:ℂ) 1, initialVector c a K G H x = 0 := by
  have hc := initialVector_cont hca hac hK hG hH
  have ht := fun p (hp : p ∈ Y) ↦ initialVector_trace hca hac hK hG hH hp
    (hk p (sphere_subset_closedBall hp)) (hh p hp) (he p hp)
  have hv := (boundaryWinding_regular hw).1
  exact ⟨trace_extension_winding hc hv ht hw,trace_extension_zero hc hv ht hw⟩

end GeometricAnalysis.NegativeLiouville
end

