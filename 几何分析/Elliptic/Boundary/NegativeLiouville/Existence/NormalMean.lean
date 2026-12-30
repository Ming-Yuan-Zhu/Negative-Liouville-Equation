module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.NormalTrace

set_option doc.verso true

/-!
# 带权法向矩的极限
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {p : ℂ} {y : ℕ → ℂ} {ρ : ℕ → ℝ} {D : ℂ → ℂ →L[ℝ] ℝ}

/-- **带权法向矩的边界极限**　设 $`y_n\in Y\to p`，$`r_n\to1` 且最终
$`1/2\le r_n<1`，$`D` 是闭盘上的连续实线性泛函场，满足
$`\int_Y W(D,y_n,r_n,z)\,ds=-2\pi D(r_n y_n)[y_n]`（最终成立）。
若 $`F_n\to F` 于闭盘一致，$`F` 连续，$`F_n` 最终连续且一致
$`1/2` 阶 Hölder，且 $`D(p)[ip]=0` 或 $`F` 在圆周恒定，
则 $`\int_Y F_n(z)W(D,y_n,r_n,z)\,ds\to-2\pi F(-p)D(p)[p]`。 -/
theorem scaledDir_limit {F : ℕ → Scalar} {f : Scalar} {C : ℝ}
    (hy : ∀ n, y n ∈ Y) (hp : Tendsto y atTop (𝓝 p))
    (hr : ∀ᶠ n in atTop, 1/2 ≤ ρ n ∧ ρ n < 1) (hr1 : Tendsto ρ atTop (𝓝 1))
    (hc : ContinuousOn D X)
    (hm : ∀ᶠ n in atTop, (∫ z, scaledDir D (y n) (ρ n) z ∂ds) =
      -(2*π) * D (ρ n • y n) (y n))
    (hF : ∀ᶠ n in atTop, ContinuousOn (F n) X) (hf : ContinuousOn f X)
    (ht : TendstoUniformlyOn F f atTop X)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ X, ∀ z ∈ X, dist (F n x) (F n z) ≤ C*√(dist x z))
    (hz : D p (p*Complex.I) = 0 ∨ ∀ z ∈ Y, f z = f (-p)) :
    Tendsto (fun n ↦ ∫ z, F n z * scaledDir D (y n) (ρ n) z ∂ds)
      atTop (𝓝 (f (-p) * (-(2*π)*D p p))) := by
  have he := scaledDir_error hy hp hr hc hF hf ht hb (fun z hzy hne ↦ hz.imp
    (fun h ↦ kw_normal_apply_tendsto hc h hy hp hr hr1 hzy hne) (fun h ↦ h z hzy))
  have hq (n : ℕ) : -y n ∈ X := mem_closedBall_zero_iff.mpr (by
    rw [norm_neg,mem_sphere_zero_iff_norm.mp (hy n)])
  have hq' : -p ∈ X := isClosed_closedBall.mem_of_tendsto hp.neg (.of_forall hq)
  have ht' := kw_moving_value hf ht hq hq' hp.neg
  have hh : Tendsto (fun n ↦ ρ n • y n) atTop (𝓝[X] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr1.smul hp,?_⟩
    exact hr.mono fun n hn ↦ mem_closedBall_zero_iff.mpr (kw_radius (hy n) hn).le
  have hp' := sphere_subset_closedBall (isClosed_sphere.mem_of_tendsto hp (.of_forall hy))
  have ha : Continuous (fun x : (ℂ →L[ℝ] ℝ) × ℂ ↦ x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  have hu : Tendsto (fun n ↦ D (ρ n • y n) (y n)) atTop (𝓝 (D p p)) :=
    (ha.tendsto _).comp (((hc p hp').tendsto.comp hh).prodMk_nhds hp)
  have hv := he.add (ht'.mul (hu.const_mul (-(2*π))))
  rw [zero_add] at hv
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine hv.congr' ?_
  filter_upwards [hr,hF,hm] with n hn hF' hm'
  have hi := int_ds (scaledDir_bound hc hM (hy n) hn).1
  simp only [sub_mul]
  rw [integral_sub (f := fun z ↦ F n z * scaledDir D (y n) (ρ n) z)
    (g := fun z ↦ F n (-y n) * scaledDir D (y n) (ρ n) z)
    (int_ds (((hF'.mono sphere_subset_closedBall).mul
    (scaledDir_bound hc hM (hy n) hn).1))) (hi.const_mul _),
    integral_const_mul,hm',sub_add_cancel]

/-- **加线性项后微分权的平均值**　若 $`H` 在闭盘附近为 $`C^1`，在开盘调和，
$`D=DH+L`，$`L` 为实线性泛函，$`y\in Y,1/2\le r<1`，则
$`\int_Y W(D,y,r,z)\,ds=-2\pi D(ry)[y]`。 -/
theorem scaledDir_mean {H : Scalar} (hH : Test H) (hh : HarmonicContOnCl H (ball (0:ℂ) 1))
    {w : ℂ} (hw : w ∈ Y) {r : ℝ} (hr : 1/2 ≤ r ∧ r < 1) (L : ℂ →L[ℝ] ℝ) :
    (∫ z, scaledDir (fun x ↦ fderiv ℝ H x + L) w r z ∂ds) =
      -(2*π) * (fderiv ℝ H (r • w) + L) w := by
  have he := kw_normal_mean hH hh hw hr L 1
  simp only [one_smul] at he
  have hδ : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  unfold scaledDir
  rw [integral_div,he,div_eq_iff hδ.ne']
  ring

end GeometricAnalysis.NegativeLiouville
end

