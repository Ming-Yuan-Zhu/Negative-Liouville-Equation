module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Mobius
import «几何分析».DiskAnalysis.DiskGeometry

set_option doc.verso true

/-!
# 圆盘自同构下的弧长换元
-/

public noncomputable section
open Filter Metric Set MeasureTheory
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **圆周连续函数的 Möbius 弧长换元**

取 $`a\in\mathbb C` 满足 $`|a|<1`，令 $`m_a(z)=(z-a)/(1-\bar a z)`，
$`J_a(z)=(1-|a|^2)/|1-\bar a z|^2`。对任意在 $`Y=\partial D` 上连续的
$`f:\mathbb C\to\mathbb R`，有 $`\int_Y J_a(z)f(m_a(z))\,ds_z=\int_Y f\,ds`。 -/
theorem mob_arc_continuous {a : ℂ} (ha : ‖a‖ < 1) {f : Scalar} (hf : ContinuousOn f Y) :
    (∫ x, jac a x * f (mob a x) ∂ds) = ∫ x, f x ∂ds := by
  have hm : MapsTo (mob a) Y Y := fun _ hz => mob_Y ha hz
  have hc : ContinuousOn (mob a) Y :=
    fun x hx => (mob_reg ha x (sphere_subset_closedBall hx)).continuousAt.continuousWithinAt
  have hi : Integrable (fun x => jac a x * f (mob a x)) ds :=
    int_ds ((jac_reg ha).trace.mul (hf.comp hc hm))
  rw [ds, integral_map (continuous_circleMap 0 1).aemeasurable hi.aestronglyMeasurable,
    integral_map (continuous_circleMap 0 1).aemeasurable (int_ds hf).aestronglyMeasurable]
  have hn : ContinuousOn (fun x => f (-x)) Y :=
    hf.comp continuousOn_id.neg (fun x hx => mem_sphere_zero_iff_norm.mpr
      ((norm_neg x).trans (mem_sphere_zero_iff_norm.mp hx)))
  have h1 := DiskGeometry.frame_arc_change ha hn
  have h2 := DiskGeometry.frame_arc_change (a := 0) (by simp) hf
  simp only [DiskGeometry.frame, DiskGeometry.frameFactor, map_zero, zero_mul, zero_sub,
    sub_zero, div_one, norm_zero, norm_one, one_pow, zero_pow (by decide : 2 ≠ 0),
    mul_one] at h2
  refine Eq.trans ?_ (h1.trans h2)
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  have he (z : ℂ) : mob a z = -DiskGeometry.frame a z := by
    rw [mob, DiskGeometry.frame, ← neg_div, neg_sub]
    rfl
  dsimp only
  rw [he, mul_comm]
  rfl

/-- **圆盘测试函数的 Möbius 弧长换元**

对任意 $`a\in\mathbb C` 满足 $`|a|<1` 和圆盘测试函数 $`f`，若
$`m_a(z)=(z-a)/(1-\bar a z)`，$`J_a(z)=(1-|a|^2)/|1-\bar a z|^2`，
则 $`\int_{\partial D} J_a(z)f(m_a(z))\,ds_z=\int_{\partial D} f\,ds`。 -/
theorem mob_arc {a : ℂ} (ha : ‖a‖ < 1) {f : Scalar} (hf : Test f) :
    (∫ x, jac a x * f (mob a x) ∂ds) = ∫ x, f x ∂ds :=
  mob_arc_continuous ha hf.trace

end GeometricAnalysis.NegativeLiouville
end
