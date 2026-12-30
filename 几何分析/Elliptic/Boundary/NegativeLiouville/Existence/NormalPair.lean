module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.NormalMean
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWAreaTransfer
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWWeightedPull

set_option doc.verso true

/-!
# 面积项与边界项的法向抵消
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {p : ℂ} {y : ℕ → ℂ} {ρ : ℕ → ℝ} {H : Scalar}

/-- **法向矩与切向零点合并**　设 $`y_n\in Y\to p`，$`r_n\to1` 且最终
$`1/2\le r_n<1`。设 $`H` 在闭盘附近为 $`C^1`、在开盘调和，
$`L` 为实线性泛函，$`(DH(p)+L)[ip]=0`。
若 $`A_n\to A` 于闭盘一致，$`A(-p)>0`，$`A` 及充分大的 $`n` 的
$`A_n` 在闭盘连续且一致 $`1/2` 阶 Hölder，对 $`W_n(D)=W(D,y_n,r_n,\cdot)` 有
$`\int_Y(A_n W_n(DH)+A W_n(L))\,ds\to0`，则 $`(DH(p)+L)[p]=0`。 -/
theorem paired_normal {A : ℕ → Scalar} {a : Scalar} {C : ℝ} {L : ℂ →L[ℝ] ℝ}
    (hy : ∀ n, y n ∈ Y) (hp : Tendsto y atTop (𝓝 p))
    (hr : ∀ᶠ n in atTop, 1/2 ≤ ρ n ∧ ρ n < 1) (hr1 : Tendsto ρ atTop (𝓝 1))
    (hH : Test H) (hh : HarmonicContOnCl H (ball (0:ℂ) 1))
    (hd : (fderiv ℝ H p + L) (p*Complex.I) = 0)
    (hA : ∀ᶠ n in atTop, ContinuousOn (A n) X) (ha : ContinuousOn a X)
    (ht : TendstoUniformlyOn A a atTop X) (hpos : 0 < a (-p))
    (hb : ∀ᶠ n in atTop, ∀ x ∈ X, ∀ z ∈ X, dist (A n x) (A n z) ≤ C*√(dist x z))
    (hc : ∀ x ∈ X, ∀ z ∈ X, dist (a x) (a z) ≤ C*√(dist x z))
    (he : Tendsto (fun n ↦ ∫ z, A n z * scaledDir (fderiv ℝ H) (y n) (ρ n) z +
      a z * scaledDir (fun _ ↦ L) (y n) (ρ n) z ∂ds) atTop (𝓝 0)) :
    (fderiv ℝ H p + L) p = 0 := by
  have hD : ContinuousOn (fderiv ℝ H) X := fun x hx ↦
    ((hH x hx).continuousAt_fderiv (by decide)).continuousWithinAt
  let B := fun n x ↦ A n x - a x
  have hB : ∀ᶠ n in atTop, ContinuousOn (B n) X := hA.mono fun _ h ↦ h.sub ha
  have hB' : TendstoUniformlyOn B (fun _ ↦ 0) atTop X := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn
    intro z hz
    simpa [B,Real.dist_eq,abs_sub_comm] using hn z hz
  have hmod : ∀ᶠ n in atTop, ∀ x ∈ X, ∀ z ∈ X,
      dist (B n x) (B n z) ≤ (C+C)*√(dist x z) := by
    filter_upwards [hb] with n hn
    intro x hx z hz
    rw [add_mul]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (hn x hx z hz) (hc x hx z hz))
  have h1 := scaledDir_limit hy hp hr hr1 hD (by
    filter_upwards [hr] with n hn
    simpa using scaledDir_mean hH hh (hy n) hn 0)
    hB continuousOn_const hB' hmod (Or.inr fun _ _ ↦ rfl)
  let E := fun z ↦ fderiv ℝ H z + L
  have hE : ContinuousOn E X := hD.add continuousOn_const
  have h2 := scaledDir_limit (F := fun _ ↦ a) hy hp hr hr1 hE
    (hr.mono fun n hn ↦ scaledDir_mean hH hh (hy n) hn L)
    (.of_forall fun _ ↦ ha) ha (Metric.tendstoUniformlyOn_iff.mpr fun _ h ↦
      .of_forall fun _ _ _ ↦ by simpa using h)
    (.of_forall fun _ ↦ hc) (Or.inl hd)
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hD
  obtain ⟨N,hN⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hE
  have ht' := h1.add h2
  rw [zero_mul,zero_add] at ht'
  suffices a (-p) * (-(2*π)*E p p) = 0 from
    (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hpos.ne')).resolve_left
      (by exact neg_ne_zero.mpr (by positivity))
  refine tendsto_nhds_unique (ht'.congr' ?_) he
  filter_upwards [hr,hB] with n hn h
  rw [← integral_add (f := fun z ↦ B n z * scaledDir (fderiv ℝ H) (y n) (ρ n) z)
    (g := fun z ↦ a z * scaledDir E (y n) (ρ n) z)
    (int_ds ((h.mono sphere_subset_closedBall).mul (scaledDir_bound hD hM (hy n) hn).1))
    (int_ds ((ha.mono sphere_subset_closedBall).mul (scaledDir_bound hE hN (hy n) hn).1))]
  apply integral_congr_ae
  filter_upwards with z
  simp [scaledDir,E,B]
  ring

end GeometricAnalysis.NegativeLiouville
end

