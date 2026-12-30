module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Critical
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.BaseWeighted

set_option doc.verso true

/-!
# 常系数解族上的一阶面积矩
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {D : ℂ → ℂ →L[ℝ] ℝ} {f : Scalar} {w : ℂ → ℂ} {x : ℂ}

/-- **紧支撑上的含参积分连续性**　若 $`F` 在 $`D\times X` 连续，
则 $`a\mapsto\int_D F(a,z)\,dA(z)` 在开盘连续。 -/
theorem continuous_disk_integral {F : ℂ → Scalar}
    (hf : ContinuousOn ↿F (ball (0:ℂ) 1 ×ˢ X)) :
    ContinuousOn (fun a ↦ ∫ z, F a z ∂area) (ball (0:ℂ) 1) := by
  intro a ha
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds ha)
  have he : ContinuousOn ↿F (closedBall a r ×ˢ X) :=
    hf.mono (prod_mono hs Subset.rfl)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    ).exists_bound_of_continuousOn he
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [closedBall_mem_nhds a hr] with y hy
    exact (int_area (f := F y) (he.comp (f := fun z ↦ (y,z))
      (continuousOn_const.prodMk continuousOn_id) (fun _ h ↦ ⟨hy,h⟩))).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds a hr] with y hy
    exact area_mem.mono fun z hz ↦ hC (y,z) ⟨hy,hz⟩
  filter_upwards [area_mem] with z hz
  exact (hf.comp (f := fun y ↦ (y,z)) (continuousOn_id.prodMk continuousOn_const)
    (fun _ h ↦ ⟨h,hz⟩)).continuousAt (isOpen_ball.mem_nhds ha)

/-- **拉回面积矩的连续性**　设 $`f`、实线性泛函场 $`D` 在闭盘连续，
$`w:D_{\rm disk}\to\mathbb C` 连续。则在开盘内
$`x\mapsto\int f(z)D(m_{-x}(z))[V_{w(x)}(m_{-x}(z))]\,dA(z)` 连续。 -/
theorem continuous_orbit_integral (hf : ContinuousOn f X) (hd : ContinuousOn D X)
    (hw : ContinuousOn w (ball (0:ℂ) 1)) :
    ContinuousOn (fun x ↦ ∫ z, f z * D (mob (-x) z) (kwField (w x) (mob (-x) z)) ∂area)
      (ball (0:ℂ) 1) := by
  let U := ball (0:ℂ) 1 ×ˢ X
  let m := fun p : ℂ × ℂ ↦ mob (-p.1) p.2
  have ha (p : ℂ × ℂ) (hp : p ∈ U) : ‖-p.1‖ < 1 := by
    rw [norm_neg]; exact mem_ball_zero_iff.mp hp.1
  have hm : ContinuousOn m U := by
    unfold m mob
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ mob_den (ha p hp) hp.2
  have hw' : ContinuousOn (fun p : ℂ × ℂ ↦ w p.1) U :=
    hw.comp continuousOn_fst (fun _ h ↦ h.1)
  have hh : ContinuousOn (fun p ↦ kwField (w p.1) (m p)) U :=
    (hw'.star.mul (hm.pow 2)).sub hw'
  apply continuous_disk_integral
  have hf' : ContinuousOn (fun p : ℂ × ℂ ↦ f p.2) U :=
    hf.comp continuousOn_snd (fun _ h ↦ h.2)
  exact hf'.mul
    ((hd.comp hm (fun p hp ↦ mob_X (ha p hp) hp.2)).clm_apply hh)

/-- **保势路径起点的面积密度**　$`f_{c,a}=q_{2ac-a^2,c}^{-2}` 于正因子区域。 -/
@[expose] def initialDensity (c a : ℝ) (z : ℂ) := exp (-2 * log (baseFactor (2*a*c-a^2) c z))

variable {c a : ℝ}

/-- **保势路径起点的参数关系和密度**　设 $`c<a<2c`，令 $`t=2ac-a^2`。
则 $`0<c,0<t<c^2,\sqrt{c^2-t}=a-c`，$`f_{c,a}` 在闭盘连续。 -/
theorem initial_parameters (hca : c < a) (hac : a < 2*c) :
    0 < c ∧ 0 < 2*a*c-a^2 ∧ 2*a*c-a^2 < c^2 ∧
    √(c^2-(2*a*c-a^2)) = a-c ∧ ContinuousOn (initialDensity c a) X := by
  have hc : 0 < c := by linarith
  have ht : 0 < 2*a*c-a^2 := by nlinarith [mul_pos (hc.trans hca) (sub_pos.mpr hac)]
  have hd : 2*a*c-a^2 < c^2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hca)]
  refine ⟨hc,ht,hd,?_,?_⟩
  · rw [show c^2-(2*a*c-a^2) = (a-c)^2 by ring,sqrt_sq (sub_pos.mpr hca).le]
  have hq : ContinuousOn (baseFactor (2*a*c-a^2) c) X :=
    fun z _ ↦ (baseFactor_jet _ _ z).1.continuousAt.continuousWithinAt
  exact (continuousOn_const.mul (hq.log fun _ hz ↦
    ((baseFactor_pos ht.le hc hd hz).1.trans_le (baseFactor_pos ht.le hc hd hz).2).ne')).rexp

end GeometricAnalysis.NegativeLiouville
end

