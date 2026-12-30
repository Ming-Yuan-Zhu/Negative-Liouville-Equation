module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.LimitBoundary
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedRegularExtension

import «几何分析».DiskAnalysis.BoundaryRegularity

set_option doc.verso true

/-!
# 非线性 Neumann 势的闭盘一阶正则性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskTools.Neumann

variable {w : DiskFunction} {d : Data} {c : ℝ} {K H : Scalar}
open GeometricAnalysis.DiskPotential in
/-- **圆盘势的闭盘一阶判据**　设 $`w=c+Td`，$`d=(d_1,d_2)\in L^4(D)\times L^4(J)`，
$`J=(-\pi,\pi]`，$`|d_1|\le A` 几乎处处，$`A\ge0`。
若存在闭盘连续函数 $`b`，使 $`d_2(t)=b(e^{it})` 几乎处处且
$`b` 在闭盘每点的相对邻域上满足 $`1/2` 阶 Hölder 估计，则
$`w\in C^1(X)`。 -/
theorem fixed_regular_of_modulus (hw : w = constantDisk c + TC d)
    {A : ℝ} (hA : 0 ≤ A) (hf : ∀ᵐ y ∂area, |d.1 y| ≤ A) {b : Scalar}
    (hg : d.2 =ᵐ[arc] (fun t ↦ b (circleMap 0 1 t))) (hb : ContinuousOn b X)
    (hm : ∀ x ∈ X, ∃ B η : ℝ, 0 ≤ B ∧ 0 < η ∧ ∀ z ∈ X, dist z x < η →
      ∀ y ∈ X, dist y x < η → |b y - b z| ≤ B * √(dist z y)) :
    ContDiffOn ℝ 1 (diskExtension w) X := by
  let u : QData 2 := 0
  have hq : (1 : ℝ) < 2 := by norm_num
  have hw' : w = constantDisk c + TC d + jointPotential hq u := by
    have ha : qDisk area_source hq 0 = 0 := norm_le_zero_iff.mp (by
      simpa using qDisk_bound area_source hq 0)
    have hb : qDisk arc_source hq 0 = 0 := norm_le_zero_iff.mp (by
      simpa using qDisk_bound arc_source hq 0)
    simp [jointPotential,u,ha,hb,hw]
  have hu : (u.1 : Scalar) =ᵐ[area] 0 := Lp.coeFn_zero _ _ _
  have hv : (u.2 : ℝ → ℝ) =ᵐ[arc] 0 := Lp.coeFn_zero _ _ _
  intro x hx
  obtain ⟨B,η,hB,hη,hmod⟩ := hm x hx
  have hbc : ∀ᶠ z in 𝓝[X] x, ContinuousWithinAt b X z :=
    eventually_mem_nhdsWithin.mono fun z hz ↦ hb z hz
  refine mixed_c1_withinAt hq u d hw' (mem_closedBall_zero_iff.mp hx) hbc
    (show (0 : ℝ) < 1/2 by norm_num) (by norm_num) hA hB zero_lt_one (half_pos hη) ?_ ?_
  · refine Eventually.of_forall fun z ↦ ?_
    filter_upwards [hu,hf] with y hy hy'
    simpa only [hy,Pi.zero_apply,add_zero] using fun _ : ‖z-y‖ < 1 ↦ hy'
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds x (half_pos hη))] with z hz hzx
    have hd := mem_ball.mp hzx
    filter_upwards [hv,hg] with t ht ht'
    intro h
    have hy := sphere_subset_closedBall (circleMap_mem_sphere (0:ℂ) zero_le_one t)
    have htx : dist (circleMap 0 1 t) x < η := by
      rw [← dist_eq_norm] at h
      linarith [dist_triangle (circleMap 0 1 t) z x,dist_comm z (circleMap 0 1 t)]
    simpa only [ht,Pi.zero_apply,add_zero,ht',dist_eq_norm,Real.sqrt_eq_rpow] using
      hmod z hz (by linarith) _ hy htx

/-- **非线性边界源的局部半阶 Hölder 界**　若 $`w=c+Td` 且 $`H\in\mathrm{Test}`，
记 $`b=2(He^{w/2}-1)`。则对每个 $`x\in X` 存在 $`B\ge0`、$`\eta>0`，使
$`|b(y)-b(z)|\le B\sqrt{|z-y|}` 对 $`z,y\in X\cap B_\eta(x)` 成立。 -/
theorem fixed_boundary_modulus (hw : w = constantDisk c + TC d) (hH : Test H) (x : ℂ) (hx : x ∈ X) :
    let b := fun z ↦ 2 * (H z * exp (diskExtension w z / 2) - 1)
    ∃ B η : ℝ, 0 ≤ B ∧ 0 < η ∧ ∀ z ∈ X, dist z x < η →
      ∀ y ∈ X, dist y x < η → |b y - b z| ≤ B * √(dist z y) := by
  let E := fun z ↦ exp (diskExtension w z / 2)
  have hE : ContinuousOn E X := ((continuousOn_diskExtension w).div_const 2).rexp
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hH.cont
  obtain ⟨N,hN⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hE
  have hM' := (norm_nonneg _).trans (hM x hx)
  have hN' := (norm_nonneg _).trans (hN x hx)
  have hs (y : ℂ) : diskExtension w y = c + diskExtension (TC d) y := by
    rw [hw]
    change c * 1 + _ = _
    rw [mul_one]
    rfl
  obtain ⟨B,η,hB,hη,hb⟩ := neumann_modulus (d := d) (H := fun _ ↦ c)
    (G := fun u ↦ exp (u / 2)) hx contDiffAt_const (by fun_prop)
  obtain ⟨A,δ,hA,hδ,ha⟩ := neumann_modulus (d := 0) (G := fun a ↦ a)
    hx (hH x hx) contDiffAt_id
  have hz₀ (y : ℂ) : diskExtension (TC 0) y = 0 := by rw [map_zero];rfl
  refine ⟨2 * (M * B + A * N),min η δ,by positivity,lt_min hη hδ,?_⟩
  intro z hz hz' y hy hy'
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz'
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy'
  have h1 : |E y - E z| ≤ B * √(dist z y) := by
    simpa only [E,hs,Pi.add_apply] using hb z hz hz₁ y hy hy₁
  have h2 : |H y - H z| ≤ A * √(dist z y) := by
    simpa only [Pi.add_apply,hz₀,add_zero] using ha z hz hz₂ y hy hy₂
  change |2 * (H y * E y - 1) - 2 * (H z * E z - 1)| ≤ _
  rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos zero_lt_two,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc
    _ = |H y * (E y - E z) + (H y - H z) * E z| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul]
      refine (add_le_add (mul_le_mul (hM y hy) h1 (abs_nonneg _) hM')
        (mul_le_mul h2 (hN z hz) (abs_nonneg _) (by positivity))).trans ?_
      exact le_of_eq (by ring))

/-- **原标量非线性势方程的不动点正则性**　设 $`K,H\in\mathrm{Test}`，
$`w=c+Td`，$`d=(d_1,d_2)\in L^4(D)\times L^4(J)`，$`J=(-\pi,\pi]`。
若 $`d_1=-2|K|e^w` 在 $`D` 上几乎处处成立，且
$`d_2(t)=2(H(e^{it})e^{w(e^{it})/2}-1)` 在 $`J` 上几乎处处成立，
则 $`w` 在闭盘上相对 $`C^1`。 -/
theorem fixed_regular (hw : w = constantDisk c + TC d)
    (hf : d.1 =ᵐ[area] (fun x ↦ -2 * (|K x| * exp (diskExtension w x))))
    (hg : d.2 =ᵐ[arc] (fun t ↦ 2 * (H (circleMap 0 1 t) *
      exp (diskExtension w (circleMap 0 1 t) / 2) - 1)))
    (hK : Test K) (hH : Test H) : ContDiffOn ℝ 1 (diskExtension w) X := by
  have hu := continuousOn_diskExtension w
  have hF : ContinuousOn (fun x ↦ -2 * (|K x| * exp (diskExtension w x))) X :=
    continuousOn_const.mul (hK.cont.abs.mul hu.rexp)
  obtain ⟨A,hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hF
  let b := fun x ↦ 2 * (H x * exp (diskExtension w x / 2) - 1)
  have hb : ContinuousOn b X :=
    continuousOn_const.mul ((hH.cont.mul (hu.div_const 2).rexp).sub continuousOn_const)
  refine fixed_regular_of_modulus hw (abs_nonneg A) ?_ hg hb (fixed_boundary_modulus hw hH)
  filter_upwards [hf,area_mem] with y hy hy'
  rw [hy]
  exact (hA y hy').trans (le_abs_self _)

end GeometricAnalysis.NegativeLiouville
end

