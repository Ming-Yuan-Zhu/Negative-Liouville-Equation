module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Winding

set_option doc.verso true

/-!
# 绕数对同伦及一致逼近的稳定性
-/

public noncomputable section

open Filter Metric Set
open scoped Topology unitInterval

namespace GeometricAnalysis.NegativeLiouville

variable {V W : ℂ → ℂ}

/-- **绕数的同伦不变性**　若 $`F:[0,1]\times Y\to\mathbb C` 连续且无零点，
则 $`\operatorname{wind}_Y F(0,\cdot)=\operatorname{wind}_Y F(1,\cdot)`。 -/
theorem boundaryWinding_homotopy {F : ℝ → ℂ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Y))
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Y, F s z ≠ 0) :
    boundaryWinding (F 0) = boundaryWinding (F 1) := by
  have hct {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousOn (F s) Y :=
    hc.comp (f := fun z ↦ (s,z)) (by fun_prop) (fun z hz ↦ ⟨hs,hz⟩)
  have h₀ := left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  have h₁ := right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  let G : C(I × Circle, ℂ) := ⟨fun p ↦ F p.1 p.2,
    hc.comp_continuous (f := fun p : I × Circle ↦ ((p.1 : ℝ),(p.2 : ℂ)))
      (by fun_prop) (fun p ↦ ⟨p.1.property,p.2.property⟩)⟩
  rw [boundaryWinding_eq (hct h₀) (hn 0 h₀),boundaryWinding_eq (hct h₁) (hn 1 h₁)]
  exact Circle.degree_toBasedLoop_eq_of_homotopy_div_norm G
    (fun p ↦ hn p.1 p.1.property p.2 p.2.property)
    (fun ζ ↦ boundaryDirection_apply _ _ ζ) (fun ζ ↦ boundaryDirection_apply _ _ ζ)

/-- **圆周扰动不变性**　若 $`V,W` 在 $`Y` 上连续且
$`|W(z)-V(z)|<|V(z)|` 对一切 $`z\in Y` 成立，则
$`\operatorname{wind}_Y W=\operatorname{wind}_Y V`。 -/
theorem boundaryWinding_of_norm_sub_lt (hv : ContinuousOn V Y) (hw : ContinuousOn W Y)
    (he : ∀ z ∈ Y, ‖W z - V z‖ < ‖V z‖) :
    boundaryWinding W = boundaryWinding V := by
  have hn : ∀ z ∈ Y, V z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (he z hz))
  have hm (z : ℂ) (hz : z ∈ Y) : W z ≠ 0 := by
    intro heq
    simpa [heq] using he z hz
  rw [boundaryWinding_eq hv hn,boundaryWinding_eq hw hm]
  exact Circle.degree_toBasedLoop_eq_of_norm_sub_lt (f := fun ζ ↦ W ζ) (g := fun ζ ↦ V ζ)
    (boundaryDirection_apply hw hm) (boundaryDirection_apply hv hn)
    (fun ζ ↦ he ζ ζ.property)

/-- **非零边界绕数给出扰动后的零点**　设 $`V` 在 $`Y` 上有非零绕数，
$`W` 在闭盘 $`X` 上连续。若 $`|W(z)-V(z)|<|V(z)|` 对一切 $`z\in Y` 成立，
则 $`W` 在开盘 $`D` 中有零点。 -/
theorem exists_zero_of_norm_sub_lt (hd : boundaryWinding V ≠ 0) (hc : ContinuousOn W X)
    (he : ∀ z ∈ Y, ‖W z - V z‖ < ‖V z‖) :
    ∃ z ∈ ball (0 : ℂ) 1, W z = 0 := by
  apply exists_zero_of_winding hc
  rwa [boundaryWinding_of_norm_sub_lt (boundaryWinding_regular hd).1
    (hc.mono sphere_subset_closedBall) he]

/-- **绕数在一致极限附近局部常值**　若 $`V|_Y` 连续且无零点，
沿滤子 $`l`，$`F_i|_Y` 最终连续且一致收敛于 $`V|_Y`，则最终
$`\operatorname{wind}_Y F_i=\operatorname{wind}_Y V`，且 $`F_i` 在 $`Y` 上无零点。 -/
theorem eventually_winding_eq {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    (hv : ContinuousOn V Y) (hn : ∀ z ∈ Y, V z ≠ 0)
    (hc : ∀ᶠ i in l, ContinuousOn (F i) Y) (ht : TendstoUniformlyOn F V l Y) :
    ∀ᶠ i in l, boundaryWinding (F i) = boundaryWinding V ∧ ∀ z ∈ Y, F i z ≠ 0 := by
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn ⟨1,by simp⟩ hv.norm
  filter_upwards [hc,Metric.tendstoUniformlyOn_iff.mp ht _ (norm_pos_iff.mpr (hn w hw))]
    with i hi he
  have h (z : ℂ) (hz : z ∈ Y) : ‖F i z - V z‖ < ‖V z‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact (he z hz).trans_le (hmin hz)
  refine ⟨boundaryWinding_of_norm_sub_lt hv hi h,fun z hz heq ↦ ?_⟩
  simpa [heq] using h z hz

/-- **一致逼近下内点零点的存在**　若 $`\operatorname{wind}_Y V\ne0`，
沿滤子 $`l`，$`F_i|_X` 最终连续且 $`F_i|_Y` 一致收敛于 $`V|_Y`，
则最终存在 $`z_i\in D` 满足 $`F_i(z_i)=0`。 -/
theorem eventually_exists_zero_of_winding {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    (hd : boundaryWinding V ≠ 0) (hc : ∀ᶠ i in l, ContinuousOn (F i) X)
    (ht : TendstoUniformlyOn F V l Y) :
    ∀ᶠ i in l, ∃ z ∈ ball (0 : ℂ) 1, F i z = 0 := by
  obtain ⟨hv,hn⟩ := boundaryWinding_regular hd
  filter_upwards [hc,eventually_winding_eq hv hn
    (hc.mono fun _ h ↦ h.mono sphere_subset_closedBall) ht] with i hi he
  exact exists_zero_of_winding hi (he.1.trans_ne hd)

/-- **边界正重标度下的绕数与零点**　若 $`\operatorname{wind}_Y V\ne0`，
沿滤子 $`l`，$`F_i|_X` 最终连续，$`a_i|_Y` 最终连续且严格为正。
若 $`a_iF_i\to V` 在 $`Y` 上一致成立，则最终
$`\operatorname{wind}_Y F_i=\operatorname{wind}_Y V`，并存在 $`z_i\in D` 满足
$`F_i(z_i)=0`。 -/
theorem eventually_zero_of_scaled_winding {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → ℂ} {b : ι → Scalar} (hd : boundaryWinding V ≠ 0)
    (hc : ∀ᶠ i in l, ContinuousOn (F i) X)
    (hb : ∀ᶠ i in l, ContinuousOn (b i) Y ∧ ∀ z ∈ Y, 0 < b i z)
    (ht : TendstoUniformlyOn (fun i z ↦ b i z • F i z) V l Y) :
    ∀ᶠ i in l, boundaryWinding (F i) = boundaryWinding V ∧
      ∃ z ∈ ball (0 : ℂ) 1, F i z = 0 := by
  obtain ⟨hv,hn⟩ := boundaryWinding_regular hd
  have hw := eventually_winding_eq hv hn
    ((hb.and hc).mono fun _ h ↦ h.1.1.smul (h.2.mono sphere_subset_closedBall)) ht
  filter_upwards [hc,hb,hw] with i hi hj he
  have hf (z : ℂ) (hz : z ∈ Y) : F i z ≠ 0 := fun heq ↦ he.2 z hz (by simp [heq])
  have heq := (boundaryWinding_smul (hi.mono sphere_subset_closedBall) hf hj.1 hj.2).symm.trans he.1
  exact ⟨heq,exists_zero_of_winding hi (heq.trans_ne hd)⟩

/-- **正向单位圆绕数**　$`\operatorname{wind}_Y(z\mapsto z)=1`。 -/
theorem boundaryWinding_id : boundaryWinding (fun z ↦ z) = 1 := by
  have hn (z : ℂ) (hz : z ∈ Y) : z ≠ 0 := norm_pos_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp hz]
    exact zero_lt_one)
  rw [boundaryWinding_eq (V := fun z ↦ z) continuousOn_id hn,← Circle.degree_expLoop]
  apply Circle.degree_congr
  intro t
  rw [ContinuousMap.toBasedLoop_apply,Circle.expLoop_apply]
  apply Circle.ext
  simp only [boundaryDirection_apply,Circle.norm_coe,Complex.ofReal_one,div_one,
    TauCeti.unitToCircle_apply]

/-- **反向单位圆绕数**　$`\operatorname{wind}_Y(z\mapsto\bar z)=-1`。 -/
theorem boundaryWinding_star : boundaryWinding (fun z ↦ star z) = -1 := by
  have hn (z : ℂ) (hz : z ∈ Y) : star z ≠ 0 := norm_pos_iff.mp (by
    rw [norm_star,mem_sphere_zero_iff_norm.mp hz]
    exact zero_lt_one)
  rw [boundaryWinding_eq (V := fun z ↦ star z) continuousOn_id.star hn,
    ← Circle.degree_expLoop,← Circle.degree_inv]
  apply Circle.degree_congr
  intro t
  rw [ContinuousMap.toBasedLoop_apply]
  apply Circle.ext
  change (boundaryDirection _ _ _ _ : ℂ) = ((Circle.expLoop t)⁻¹ : Circle)
  rw [boundaryDirection_apply,Circle.coe_inv_eq_conj]
  simp only [norm_star,Circle.norm_coe,Complex.ofReal_one,div_one,
    TauCeti.unitToCircle_apply,Circle.expLoop_apply]
  rfl

end GeometricAnalysis.NegativeLiouville
end
