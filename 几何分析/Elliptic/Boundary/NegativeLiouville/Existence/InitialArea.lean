module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.InitialIntegral
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.BaseError
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.BaseExtension

set_option doc.verso true

/-!
# 常系数解族上一阶矩的边界极限
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {c a : ℝ} {x p : ℂ} {K G H : Scalar} {D : ℂ → ℂ →L[ℝ] ℝ}

/-- **变动方向的归一化面积积分**　$`J(D,w,x)=\int_D f_{c,a}(z)
 D(m_{-x}(z))[V_{I_x w}(m_{-x}(z))]\,dA(z)/(1-|x|^2)`，
其中 $`I_x w=(w+x^2\bar w)/(1+|x|^2)`。 -/
@[expose] def initialArea (c a : ℝ) (D : ℂ → ℂ →L[ℝ] ℝ) (w x : ℂ) :=
  (∫ z, initialDensity c a z * D (mob (-x) z)
    (kwField (initialField x w) (mob (-x) z)) ∂area) / (1-‖x‖^2)

/-- **归一化面积积分在开盘上连续**　若 $`c<a<2c` 且 $`D` 为闭盘上的连续
实线性泛函场，则对每个 $`w\in\mathbb C`，$`J(D,w,\cdot)` 在开盘连续。 -/
theorem initialArea_cont (hca : c < a) (hac : a < 2*c) (hd : ContinuousOn D X) (w : ℂ) :
    ContinuousOn (initialArea c a D w) (ball (0:ℂ) 1) := by
  obtain ⟨_,_,_,_,hf⟩ := initial_parameters hca hac
  have hw : Continuous (fun x ↦ initialField x w) := by
    unfold initialField
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun _ ↦ Complex.ofReal_ne_zero.mpr (by positivity))
  refine (continuous_orbit_integral hf hd hw.continuousOn).div (by fun_prop) ?_
  intro z hz
  exact sub_ne_zero.mpr (by nlinarith [mem_ball_zero_iff.mp hz,norm_nonneg z])

/-- **常泛函的归一化面积积分**　若 $`c<a<2c,|x|<1`，则对每个实线性泛函
$`L` 和每个 $`w\in\mathbb C`，$`J(L,w,x)=-2\pi L(w)/(a(a-c))`。 -/
theorem initialArea_const (hca : c < a) (hac : a < 2*c) (hx : ‖x‖ < 1)
    (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    initialArea c a (fun _ ↦ L) w x = -(2*π)/(a*(a-c)) * L w := by
  obtain ⟨hc,ht,hd,hs,_⟩ := initial_parameters hca hac
  have hm : ‖-x‖ < 1 := by rwa [norm_neg]
  obtain ⟨hg,hg'⟩ := kw_weight_harmonic hm (initialField x w) L
  have he := base_weighted ht hc hd hg hg'
  have hmass := base_area ht hc hd
  rw [hs,add_sub_cancel] at hmass
  have h0 : mob (-x) 0 = x := by simp [mob]
  rw [h0,kwField_initialField,map_smul,smul_eq_mul] at he
  have ha := hc.trans hca
  have hd' := sub_pos.mpr hca
  have hr : 0 < 1-‖x‖^2 := by nlinarith [norm_nonneg x]
  unfold initialArea initialDensity
  simp_rw [mul_comm (exp _)]
  rw [he]
  field_simp
  field_simp at hmass
  linear_combination -L w * hmass

/-- **常系数解族上面积矩的边界极限**　若 $`c<a<2c`，$`D` 是闭盘上的连续
实线性泛函场，$`|x_n|<1,x_n\to p\in Y`，则每个 $`w\in\mathbb C` 满足
$`J(D,w,x_n)\to -2\pi D(p)[w]/(a(a-c))`。 -/
theorem initialArea_limit (hca : c < a) (hac : a < 2*c) (hd : ContinuousOn D X)
    {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ < 1) (hp : p ∈ Y) (ht : Tendsto u atTop (𝓝 p))
    (w : ℂ) :
    Tendsto (fun n ↦ initialArea c a D w (u n)) atTop (𝓝 (-(2*π)/(a*(a-c))*D p w)) := by
  obtain ⟨_,_,_,_,hf⟩ := initial_parameters hca hac
  have herr := initial_error hu hp ht hf hd w
  rw [← tendsto_sub_nhds_zero_iff]
  refine herr.congr' (Eventually.of_forall fun n ↦ ?_)
  let m := mob (-u n)
  let V := kwField (initialField (u n) w)
  have ha : ‖-u n‖ < 1 := by rw [norm_neg]; exact hu n
  have hm : ContinuousOn m X := fun _ h ↦
    (mob_reg ha _ h).continuousAt.continuousWithinAt
  have hV : ContinuousOn (fun z ↦ V (m z)) X :=
    (show Continuous V by unfold V kwField; fun_prop).comp_continuousOn hm
  have hd' : ContinuousOn (fun z ↦ D (m z)) X := hd.comp hm (fun _ h ↦ mob_X ha h)
  have hi (A : ℂ → ℂ →L[ℝ] ℝ) (hA : ContinuousOn A X) :
      Integrable (fun z ↦ initialDensity c a z * A z (V (m z)) / (1-‖u n‖^2)) area :=
    int_area ((hf.mul (hA.clm_apply hV)).div_const _)
  rw [← initialArea_const hca hac (hu n) (D p) w,integral_sub (hi _ hd')
    (hi (fun _ ↦ D p) continuousOn_const),integral_div,integral_div]
  rfl

end GeometricAnalysis.NegativeLiouville
end

