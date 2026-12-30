module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.ExpControl
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Moving
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWWeightedField
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWWeightedMean
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWAreaError

set_option doc.verso true

/-!
# 法向矩的奇异边界积分
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {p : ℂ} {y : ℕ → ℂ} {ρ : ℕ → ℝ} {D : ℂ → ℂ →L[ℝ] ℝ}

/-- **法向放大后的微分权**　$`W(D,y,r,z)=D(m_{-ry}(z))[V_y(m_{-ry}(z))]/(1-r^2)`。 -/
@[expose] def scaledDir (D : ℂ → ℂ →L[ℝ] ℝ) (y : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  D (mob (-(r • y)) z) (kwField y (mob (-(r • y)) z)) / (1-r^2)

/-- **微分权的连续性和界**　若 $`D` 为闭盘上的连续实线性泛函场且
$`\|D\|\le M`，$`y\in Y,1/2\le r<1`，则 $`W` 在圆周连续，
且对 $`z\in Y` 有 $`|W(D,y,r,z)|\le 4M/|z+y|`（在 $`z=-y` 取零）。 -/
theorem scaledDir_bound {w : ℂ} {r M : ℝ} (hc : ContinuousOn D X)
    (hb : ∀ z ∈ X, ‖D z‖ ≤ M) (hw : w ∈ Y) (hr : 1/2 ≤ r ∧ r < 1) :
    ContinuousOn (scaledDir D w r) Y ∧
    ∀ z ∈ Y, |scaledDir D w r z| ≤ M * (4 / dist z (-w)) := by
  have ha : ‖-(r • w)‖ < 1 := by rw [norm_neg]; exact kw_radius hw hr
  have hm : MapsTo (mob (-(r • w))) Y X := fun _ hz ↦ mob_X ha (sphere_subset_closedBall hz)
  have ht : ContinuousOn (mob (-(r • w))) Y :=
    fun z hz ↦ (mob_reg ha z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hv : Continuous (kwField w) := by unfold kwField; fun_prop
  refine ⟨((hc.comp ht hm).clm_apply (hv.comp_continuousOn ht)).div_const _,?_⟩
  intro z hz
  have hδ : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  have hM := (norm_nonneg _).trans (hb _ (hm hz))
  unfold scaledDir
  rw [abs_div,abs_of_pos hδ,← Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right ((D _).le_of_opNorm_le (hb _ (hm hz)) _) hδ.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (kw_normal_bound hw hz hr) hM

/-- **减去移动奇点处的函数值**　设 $`y_n\in Y\to p`，$`\rho_n\to1` 且最终
$`1/2\le\rho_n<1`，$`D` 是闭盘上的连续实线性泛函场。
设 $`F_n\to F` 于闭盘一致，$`F` 连续，$`F_n` 最终连续且在圆周上一致
$`1/2` 阶 Hölder。若 $`W(D,y_n,\rho_n,z)` 对每个 $`z\in Y\setminus\{-p\}`
趋于零，或 $`F` 在圆周上恒定，则
$`\int_Y (F_n(z)-F_n(-y_n))W(D,y_n,\rho_n,z)\,ds\to0`。 -/
theorem scaledDir_error {F : ℕ → Scalar} {f : Scalar} {C : ℝ}
    (hy : ∀ n, y n ∈ Y) (hp : Tendsto y atTop (𝓝 p))
    (hr : ∀ᶠ n in atTop, 1/2 ≤ ρ n ∧ ρ n < 1) (hc : ContinuousOn D X)
    (hF : ∀ᶠ n in atTop, ContinuousOn (F n) X) (hf : ContinuousOn f X)
    (ht : TendstoUniformlyOn F f atTop X)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ X, ∀ z ∈ X, dist (F n x) (F n z) ≤ C*√(dist x z))
    (hz : ∀ z ∈ Y, z ≠ -p →
      Tendsto (fun n ↦ scaledDir D (y n) (ρ n) z) atTop (𝓝 0) ∨ f z = f (-p)) :
    Tendsto (fun n ↦ ∫ z, (F n z - F n (-y n)) * scaledDir D (y n) (ρ n) z ∂ds)
      atTop (𝓝 0) := by
  have hq (n : ℕ) : -y n ∈ X := mem_closedBall_zero_iff.mpr (by
    rw [norm_neg,mem_sphere_zero_iff_norm.mp (hy n)])
  have hq' : -p ∈ X := isClosed_closedBall.mem_of_tendsto hp.neg (.of_forall hq)
  obtain ⟨M,hm⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  have hm' (n : ℕ) (hn : 1/2 ≤ ρ n ∧ ρ n < 1) := scaledDir_bound hc hm (hy n) hn
  refine ds_vanishing_moving (C := C*M*4) hy hp ?_ ?_ ?_
  · filter_upwards [hF,hr] with n hn h
    exact ((hn.mono sphere_subset_closedBall).sub continuousOn_const).mul (hm' n h).1
  · filter_upwards [hb,hr] with n hn h
    intro z hz hne
    have hd := dist_pos.mpr hne
    rw [abs_mul,← Real.dist_eq]
    refine (mul_le_mul (hn z (sphere_subset_closedBall hz) _ (hq n)) ((hm' n h).2 _ hz)
      (abs_nonneg _) ((dist_nonneg).trans (hn z (sphere_subset_closedBall hz) _ (hq n)))).trans ?_
    apply le_of_eq
    field_simp
    rw [sq_sqrt hd.le]
    ring
  intro z hzy hne
  have hv := (ht.tendsto_at (sphere_subset_closedBall hzy)).sub
    (kw_moving_value hf ht hq hq' hp.neg)
  rcases hz z hzy hne with hz'|hz'
  · simpa only [mul_zero] using hv.mul hz'
  rw [hz',sub_self] at hv
  have hdist := (tendsto_const_nhds (x := z)).dist hp.neg
  have hl := (tendsto_const_nhds (x := M)).mul
    ((tendsto_const_nhds (x := (4:ℝ))).div hdist (dist_pos.mpr hne).ne')
  apply squeeze_zero_norm' _ (by simpa using hv.norm.mul (show
    Tendsto (fun n ↦ M*(4/dist z (-y n))) atTop (𝓝 (M*(4/dist z (-p)))) from hl))
  filter_upwards [hr] with n hn
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hm' n hn).2 z hzy) (abs_nonneg _)

end GeometricAnalysis.NegativeLiouville
end

