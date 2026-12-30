module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Green
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.WeakDensity
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedRegular

set_option doc.verso true

/-!
# 紧算子不动点给出原标量弱解
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {K H h : Scalar} {k b w : DiskFunction}

/-- **连续函数的不动点给出精确输入的原方程解**　设 $`K,H` 在闭盘每点附近为
$`C^1`，$`h|_Y=H|_Y`。若 $`k,b,w\in C(X)`，$`k=K` 于闭盘，$`b=h` 于圆周，
且 $`\mathcal T(k,b,w)=w`，则存在原标量弱解 $`s`，满足
$`s.K=K,s.h=h` 及 $`s.u|_X=w`。 -/
theorem solution_of_fixed (hK : Test K) (hH : Test H) (hh : EqOn h H Y)
    (hk : EqOn (diskExtension k) K X) (hb : EqOn (diskExtension b) h Y)
    (hw : curvatureOperator k b w = w) :
    ∃ s : Solution, s.K = K ∧ s.h = h ∧ EqOn s.u (diskExtension w) X := by
  obtain ⟨hd,he⟩ := (curvatureOperator_fixed_iff k b w).mp hw
  let d := curvatureSource k b w
  obtain ⟨hf,hg⟩ := curvatureSource_apply k b w
  have ha : d.1 =ᵐ[area] fun x ↦ -2 * (|K x| * exp (diskExtension w x)) := by
    filter_upwards [hf,area_mem] with x hf' hx
    rw [show d.1 x = _ from hf',density,hk hx]
  have hc : d.2 =ᵐ[arc] fun t ↦ 2 * (H (circleMap 0 1 t) *
      exp (diskExtension w (circleMap 0 1 t) / 2) - 1) := by
    filter_upwards [hg] with t hg'
    have hy : circleMap 0 1 t ∈ Y := circleMap_mem_sphere 0 zero_le_one _
    rw [show d.2 t = _ from hg',lineDensity,hb hy,hh hy]
  obtain ⟨u,hu,hue⟩ := fixed_extension (fixed_regular he ha hc hK hH)
  have hr : ContDiffOn ℝ 1 h Y :=
    (show ContDiffOn ℝ 1 H Y from fun x hx ↦
      (hH x (sphere_subset_closedBall hx)).contDiffWithinAt).congr hh
  refine ⟨⟨K,h,u,fun x hx ↦ (hK x hx).contDiffWithinAt,
    hr.comp_contDiff (contDiff_circleMap _ _) (circleMap_mem_sphere _ zero_le_one),hu,
    weak_of_C2 hK.cont hr.continuousOn hu ?_⟩,rfl,rfl,hue⟩
  intro φ hφ
  have hfa : d.1 =ᵐ[area] fun x ↦ -2 * density K u x := by
    filter_upwards [ha,area_mem] with x hx hx'
    rw [hx,density,hue hx']
  have hgb : d.2 =ᵐ[arc] fun t ↦ 2 * (lineDensity h u (circleMap 0 1 t) - 1) := by
    filter_upwards [hc] with t ht
    have hy : circleMap 0 1 t ∈ Y := circleMap_mem_sphere 0 zero_le_one _
    rw [ht,lineDensity,hh hy,hue (sphere_subset_closedBall hy)]
  have ht := green_of_representation (f := fun x ↦ -2 * density K u x)
    (g := fun x ↦ 2 * (lineDensity h u x - 1)) he hd
    (continuousOn_const.mul (hK.cont.abs.mul hu.cont.rexp))
    (continuousOn_const.mul ((hr.continuousOn.mul (hu.trace.div_const 2).rexp).sub
      continuousOn_const)) hfa hgb hu hue hφ
  simpa only [mul_assoc,integral_const_mul] using ht

end GeometricAnalysis.NegativeLiouville
end

