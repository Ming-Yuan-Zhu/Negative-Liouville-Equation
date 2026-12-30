module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWGeneralPath
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWWeightedField

set_option doc.verso true

/-!
# 保势路径消参恒等式的共形拉回
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {K H G : Scalar} {c a r : ℝ}

/-- **消参后的 Kazdan–Warner 恒等式在峰坐标中的表达**　设 $`K,H,G` 在闭盘
各点附近为 $`C^1`，$`c,a,r\in\mathbb R` 且 $`r\ne0`。弱解 $`u` 的曲率为
$`K_r\le 0` 和 $`H_r|_Y`。对 $`w\in\mathbb C,|\alpha|<1`，记
$`m=m_\alpha,v=u\circ m+2\log J_\alpha`，则
$`\int_D e^v(DK_{m(z)}-(1-r)DG_{m(z)})[V_w(m(z))]\,dA=
-2\int_Y e^{v/2} DH_{m(z)}[V_w(m(z))]\,ds`。 -/
theorem Solution.kw_path_pull (u : Solution) (hK : Test K) (hH : Test H) (hG : Test G)
    (hr : r ≠ 0) (hk : u.K = pathK c a K G r) (hh : EqOn u.h (pathH c H r) Y)
    (hn : ∀ z ∈ X, u.K z ≤ 0) (w : ℂ) {α : ℂ} (ha : ‖α‖ < 1) :
    (∫ z, exp (pulled u α z) * (fderiv ℝ K (mob α z) - (1-r) • fderiv ℝ G (mob α z))
      (kwField w (mob α z)) ∂area) =
      -2*(∫ z, exp (pulled u α z / 2) * fderiv ℝ H (mob α z) (kwField w (mob α z)) ∂ds) := by
  have hw := u.kw_path hK hH hG hr hk hh hn w
  have ht : ContinuousOn (fun z ↦ (kwDir K w z - (1-r)*kwDir G w z)*exp (u.u z)) X :=
    ((kw_deriv_cont hK w).sub (continuousOn_const.mul (kw_deriv_cont hG w))).mul u.reg.cont.rexp
  have hs : ContinuousOn (fun z ↦ kwDir H w z * exp (u.u z / 2)) Y :=
    ((kw_deriv_cont hH w).mono sphere_subset_closedBall).mul (u.reg.trace.div_const 2).rexp
  rw [← mob_area ha ht,← mob_arc_continuous ha hs] at hw
  refine Eq.trans ?_ (hw.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [area_mem] with z hz
    rw [exp_pulled u ha hz]
    change _ * (kwDir K w (mob α z) - (1-r)*kwDir G w (mob α z)) = _
    ring
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [ds_mem] with z hz
    rw [pulled,add_div,mul_div_cancel_left₀ _ two_ne_zero,exp_add,
      exp_log (jac_pos ha (sphere_subset_closedBall hz)),kwDir]
    ring

end GeometricAnalysis.NegativeLiouville
end
