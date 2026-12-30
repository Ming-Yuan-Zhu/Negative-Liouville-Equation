module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Operator

set_option doc.verso true

/-!
# 不动点从上界到双侧界

记 $`C=C(X,\mathbb R)`，$`N` 为负曲率方程的源项。
-/

public noncomputable section

open MeasureTheory Filter Metric Set Real
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **不动点的边界最大值下界**　设 $`K,h,w\in C` 满足
$`\mathcal T(K,h,w)=w`，且 $`\|h\|\le M`。则存在 $`y\in Y`，使得
$`1\le M e^{w(y)/2}`，且 $`-2M\le w(y)`。 -/
theorem curvatureOperator_boundary_lower {K h w : DiskFunction} {M : ℝ}
    (hh : ‖h‖ ≤ M) (hw : curvatureOperator K h w = w) :
    ∃ y ∈ Y, 1 ≤ M * exp (diskExtension w y / 2) ∧ -2 * M ≤ diskExtension w y := by
  have hM := (norm_nonneg _).trans hh
  have hc := (continuousOn_diskExtension w).mono sphere_subset_closedBall
  obtain ⟨y,hy,hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn ⟨1,by simp⟩ hc
  have hi := int_ds (f := lineDensity (diskExtension h) (diskExtension w))
    (((continuousOn_diskExtension h).mono sphere_subset_closedBall).mul (hc.div_const 2).rexp)
  have hb : (∫ x, lineDensity (diskExtension h) (diskExtension w) x ∂ds) ≤
      (2 * π) * (M * exp (diskExtension w y / 2)) := by
    rw [← ds_length,← smul_eq_mul,← integral_const]
    refine integral_mono_ae hi (integrable_const _) ?_
    filter_upwards [ds_mem] with x hx
    have hu : diskExtension h x ≤ M :=
      (le_abs_self _).trans ((h.norm_coe_le_norm _).trans hh)
    exact mul_le_mul hu (exp_le_exp.mpr (div_le_div_of_nonneg_right (hmax hx) (by norm_num)))
      (exp_pos _).le hM
  have ha : 0 ≤ ∫ x, density (diskExtension K) (diskExtension w) x ∂area :=
    integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (exp_pos _).le
  have hl : 1 ≤ M * exp (diskExtension w y / 2) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * π by positivity)
    rw [mul_one]
    linarith [curvatureOperator_balance hw]
  refine ⟨y,hy,hl,?_⟩
  have he : exp (-(diskExtension w y / 2)) ≤ M := by
    rw [exp_neg,inv_eq_one_div]
    exact (div_le_iff₀ (exp_pos _)).mpr hl
  linarith [Real.add_one_le_exp (-(diskExtension w y / 2))]

/-- **不动点的振幅界**　任给 $`K,h,w\in C` 满足
$`\mathcal T(K,h,w)=w`，对任意 $`x,y\in X`，
$`w(y)-w(x)\le 2\|T_C\|\|N(K,h,w)\|`。 -/
theorem curvatureOperator_oscillation {K h w : DiskFunction}
    (hw : curvatureOperator K h w = w) (x y : DiskPoint) :
    w y - w x ≤ 2 * ‖TC‖ * ‖curvatureSource K h w‖ := by
  let N := curvatureSource K h w
  have hw' (z : DiskPoint) : w z = boundaryMean w + TC N z := by
    have hp := DFunLike.congr_fun ((curvatureOperator_fixed_iff K h w).mp hw).2 z
    change w z = boundaryMean w * 1 + TC N z at hp
    rwa [mul_one] at hp
  have h (z : DiskPoint) : |TC N z| ≤ ‖TC‖ * ‖N‖ :=
    ((TC N).norm_coe_le_norm z).trans (TC.le_opNorm N)
  rw [hw' y,hw' x]
  change _ ≤ 2 * ‖TC‖ * ‖N‖
  linarith [(abs_le.mp (h x)).1,(abs_le.mp (h y)).2]

/-- **由单侧上界推出不动点的双侧界**　任给 $`M,L\in\mathbb R`，
存在 $`C_0>0`，使每个 $`K,h,w\in C` 若满足
$`\|K\|,\|h\|\le M`，$`w\le L` 和 $`\mathcal T(K,h,w)=w`，
则 $`\|w\|<C_0`。 -/
theorem curvatureOperator_norm_of_upper (M L : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ K h w : DiskFunction, ‖K‖ ≤ M → ‖h‖ ≤ M →
      (∀ x : DiskPoint, w x ≤ L) → curvatureOperator K h w = w → ‖w‖ < C₀ := by
  obtain ⟨B,hB⟩ := curvatureSource_bounded_of_upper M L
  let C := max |L| (2 * M + 2 * ‖TC‖ * B)
  have hC : 0 ≤ C := (abs_nonneg L).trans (le_max_left _ _)
  refine ⟨C+1,by positivity,?_⟩
  intro K h w hK hh hu hw
  obtain ⟨y,_,_,hy⟩ := curvatureOperator_boundary_lower hh hw
  refine lt_of_le_of_lt ((ContinuousMap.norm_le w hC).mpr ?_) (lt_add_one C)
  intro x
  rw [Real.norm_eq_abs,abs_le]
  refine ⟨?_,(hu x).trans ((le_abs_self _).trans (le_max_left _ _))⟩
  have hos := (curvatureOperator_oscillation hw x (diskValue y)).trans
    (mul_le_mul_of_nonneg_left (hB K h w hK hh hu) (by positivity))
  change -2 * M ≤ w (diskValue y) at hy
  exact (neg_le_neg (le_max_right _ _)).trans (by linarith)

end GeometricAnalysis.NegativeLiouville
end
