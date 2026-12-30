module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import TauCeti.Topology.Circle.Degree.Disc
public import TauCeti.Topology.Circle.Normalize
public import TauCeti.Analysis.Contour.Winding.Number.Degree

set_option doc.verso true

/-!
# 单位圆周上向量场的绕数
-/

public noncomputable section

open Filter Metric Set
open scoped Topology unitInterval

namespace GeometricAnalysis.NegativeLiouville

variable {V W : ℂ → ℂ} {a : Scalar}

/-- **边界方向映射**　当 $`V|_Y` 连续且处处非零时，单位圆周上的归一化映射
$`\zeta\mapsto V(\zeta)/|V(\zeta)|`。 -/
@[expose] def boundaryDirection (V : ℂ → ℂ) (hc : ContinuousOn V Y)
    (hn : ∀ z ∈ Y, V z ≠ 0) : C(Circle, Circle) :=
  let v : C(Circle, ℂ) := ⟨fun ζ ↦ V ζ, hc.comp_continuous continuous_subtypeVal
    (fun ζ ↦ ζ.property)⟩
  v.normalizeToCircle (fun ζ ↦ hn ζ ζ.property)

/-- **边界方向的复坐标**　若 $`V|_Y` 连续且无零点，则每个 $`\zeta\in Y` 的
方向值为 $`V(\zeta)/|V(\zeta)|`。 -/
theorem boundaryDirection_apply (hc : ContinuousOn V Y) (hn : ∀ z ∈ Y, V z ≠ 0)
    (ζ : Circle) : (boundaryDirection V hc hn ζ : ℂ) = V ζ / ‖V ζ‖ :=
  ContinuousMap.coe_normalizeToCircle_apply _ _ _

open Classical in
/-- **边界绕数**　$`V|_Y` 连续并处处非零时，取正向环路
$`t\mapsto V(e^{2\pi it})/|V(e^{2\pi it})|` 的整数度。其余情形约定取零。 -/
@[expose] def boundaryWinding (V : ℂ → ℂ) : ℤ :=
  if h : ContinuousOn V Y ∧ ∀ z ∈ Y, V z ≠ 0 then
    Circle.degree (boundaryDirection V h.1 h.2).toBasedLoop
  else 0

/-- **边界绕数的方向度公式**　当 $`V|_Y` 连续且无零点时，
$`\operatorname{wind}_Y V=\deg(V/|V|)`。 -/
theorem boundaryWinding_eq (hc : ContinuousOn V Y) (hn : ∀ z ∈ Y, V z ≠ 0) :
    boundaryWinding V = Circle.degree (boundaryDirection V hc hn).toBasedLoop :=
  dite_eq_left ⟨hc,hn⟩

/-- **非零绕数的必要条件**　若 $`\operatorname{wind}_Y V\ne0`，
则 $`V|_Y` 连续且无零点。 -/
theorem boundaryWinding_regular (hd : boundaryWinding V ≠ 0) :
    ContinuousOn V Y ∧ ∀ z ∈ Y, V z ≠ 0 := by
  by_contra h
  exact hd (dite_eq_right h)

/-- **相同边界值给出相同绕数**　若 $`V=W` 于 $`Y`，
则 $`\operatorname{wind}_Y V=\operatorname{wind}_Y W`。 -/
theorem boundaryWinding_congr (he : EqOn V W Y) : boundaryWinding V = boundaryWinding W := by
  have h : (ContinuousOn V Y ∧ ∀ z ∈ Y, V z ≠ 0) ↔
      (ContinuousOn W Y ∧ ∀ z ∈ Y, W z ≠ 0) := by
    refine ⟨fun hv ↦ ⟨hv.1.congr he.symm,fun z hz ↦ ?_⟩,
      fun hw ↦ ⟨hw.1.congr he,fun z hz ↦ ?_⟩⟩
    · rw [← he hz]; exact hv.2 z hz
    rw [he hz]; exact hw.2 z hz
  by_cases hv : ContinuousOn V Y ∧ ∀ z ∈ Y, V z ≠ 0
  · have hw := h.mp hv
    have heq : boundaryDirection V hv.1 hv.2 = boundaryDirection W hw.1 hw.2 := by
      ext ζ
      rw [boundaryDirection_apply,boundaryDirection_apply,he ζ.property]
    rw [boundaryWinding_eq hv.1 hv.2,boundaryWinding_eq hw.1 hw.2,heq]
  rw [boundaryWinding,boundaryWinding,dite_eq_right hv,dite_eq_right (mt h.mpr hv)]

/-- **正因子保持绕数**　若 $`V|_Y` 连续且处处不为零，$`a|_Y` 连续且严格为正，
则 $`\operatorname{wind}_Y(a V)=\operatorname{wind}_Y V`。 -/
theorem boundaryWinding_smul (hc : ContinuousOn V Y) (hn : ∀ z ∈ Y, V z ≠ 0)
    (ha : ContinuousOn a Y) (hp : ∀ z ∈ Y, 0 < a z) :
    boundaryWinding (fun z ↦ a z • V z) = boundaryWinding V := by
  have hc' : ContinuousOn (fun z ↦ a z • V z) Y := ha.smul hc
  have hn' : ∀ z ∈ Y, a z • V z ≠ 0 := fun z hz ↦
    smul_ne_zero (hp z hz).ne' (hn z hz)
  have h : boundaryDirection _ hc' hn' = boundaryDirection V hc hn := by
    ext ζ
    rw [boundaryDirection_apply,boundaryDirection_apply,norm_smul,
      Real.norm_eq_abs,abs_of_pos (hp ζ ζ.property),Complex.ofReal_mul,Complex.real_smul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (hp ζ ζ.property).ne')]
  rw [boundaryWinding_eq hc' hn',boundaryWinding_eq hc hn,h]

/-- **正向环路积分与拓扑绕数一致**　若 $`V|_Y` 连续且无零点，且
$`\gamma(\theta)=V(e^{i\theta})` 属于 $`C^1(\mathbb R,\mathbb C)`，则
$`(2\pi i)^{-1}\int_{-\pi}^{\pi}\gamma'(\theta)/\gamma(\theta)\,d\theta
=\operatorname{wind}_Y V`。 -/
theorem contour_eq_boundaryWinding (hc : ContinuousOn V Y) (hn : ∀ z ∈ Y, V z ≠ 0)
    (hs : ContDiff ℝ 1 (V ∘ circleMap 0 1)) :
    TauCeti.Contour.windingNumber (V ∘ circleMap 0 1) (-Real.pi) Real.pi 0 =
      (boundaryWinding V : ℂ) := by
  rw [boundaryWinding_eq hc hn]
  exact TauCeti.Contour.windingNumber_comp_circleMap_eq_degree_toBasedLoop hs _
    (fun ζ ↦ by simp [boundaryDirection_apply])

/-- **非零绕数蕴涵内点零点**　若 $`V:X\to\mathbb C` 连续且
$`\operatorname{wind}_Y V\ne0`，则存在 $`z\in D` 满足 $`V(z)=0`。 -/
theorem exists_zero_of_winding (hc : ContinuousOn V X) (hd : boundaryWinding V ≠ 0) :
    ∃ z ∈ ball (0 : ℂ) 1, V z = 0 := by
  obtain ⟨hc',hn⟩ := boundaryWinding_regular hd
  rw [boundaryWinding_eq hc' hn] at hd
  exact Circle.exists_mem_ball_eq_zero_of_degree_toBasedLoop_ne_zero zero_le_one hc
    (fun ζ ↦ by simp [boundaryDirection_apply]) hd

end GeometricAnalysis.NegativeLiouville
end
