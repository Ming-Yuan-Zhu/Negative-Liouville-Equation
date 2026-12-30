module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedRegular

import «几何分析».DiskAnalysis.Green
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.TangentCone.Basic

set_option doc.verso true

/-!
# 标量不动点在开盘的方程及圆周点态条件
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskTools.Neumann
open scoped Laplacian Distributions
variable {w : DiskFunction} {d : Data} {K H v : Scalar}

/-- **圆盘不动点的内部光滑性与点态方程**　若 $`w=Pw+Td`，
$`d_1=-2|K| e^w` 在开盘几乎处处成立，$`v=w` 于闭盘，
且 $`K\in C^\infty(D)`、$`K\le0` 于 $`D`，则
$`v\in C^\infty(D)` 且 $`-\Delta v=2K e^v` 在盘内逐点成立。 -/
theorem fixed_interior (hw : w = constantDisk (boundaryMean w) + TC d)
    (hf : d.1 =ᵐ[area] (fun x ↦ -2 * (|K x| * exp (diskExtension w x))))
    (he : EqOn v (diskExtension w) X) (hK : ContDiffOn ℝ ∞ K (ball 0 1))
    (hn : ∀ x ∈ ball 0 1, K x ≤ 0) :
    ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ v x ∧ -Δ v x = 2 * K x * exp (v x) := by
  let F : ℂ × ℝ → ℝ := fun t ↦ -2 * K t.1 * exp t.2
  have hF : ContDiffOn ℝ ∞ F (unitOpen ×ˢ univ) :=
    (contDiffOn_const.mul (hK.comp contDiffOn_fst
      (show MapsTo Prod.fst (unitOpen ×ˢ (univ : Set ℝ)) (ball (0:ℂ) 1) from
        fun _ h ↦ h.1))).mul contDiffOn_snd.exp
  have h : d.1 =ᵐ[area] (fun x ↦ -(F (x,diskExtension w x))) := by
    filter_upwards [hf,show ∀ᵐ x ∂area, x ∈ ball (0:ℂ) 1 from
      ae_restrict_mem measurableSet_ball] with x hx hy
    simp only [hx,F,abs_of_nonpos (hn x hy)]
    ring
  have hweak : ∀ φ : 𝓓(unitOpen, ℝ), ∫ x, Δ (φ : Scalar) x * diskExtension w x =
      ∫ x, φ x * F (x,diskExtension w x) := by
    intro φ
    simpa only [neg_neg] using interiorWeak_of_representation hw h φ
  have hc : ContinuousOn (diskExtension w) unitOpen :=
    (continuousOn_diskExtension w).mono ball_subset_closedBall
  have hsm : ContDiffOn ℝ ∞ (diskExtension w) unitOpen := by
    simpa using TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp
      (k := ⊤) hF hc hweak
  have heq := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    (hF.of_le (by simp)) hc hweak
  intro x hx
  have he' : v =ᶠ[𝓝 x] diskExtension w :=
    eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy ↦ he (ball_subset_closedBall hy)
  refine ⟨(hsm.contDiffAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq he',?_⟩
  rw [(laplacian_congr_nhds he').eq_of_nhds,heq hx,he'.eq_of_nhds]
  dsimp [F]
  ring

/-- **圆盘不动点的经典法向条件**　设 $`K\in C(X)`、$`H,v\in\mathrm{Test}`，
$`w=c+Td` 且 $`v=w` 于闭盘。若 $`d` 的总源项为零，
$`d_1=-2|K|e^w` 于开盘几乎处处，
$`d_2(t)=2(H(e^{it})e^{w(e^{it})/2}-1)` 在 $`(-\pi,\pi]` 几乎处处，
则 $`\partial_\nu v+2=2He^{v/2}` 于圆周上逐点成立。 -/
theorem fixed_normal {c : ℝ} (hd : totalSource d = 0) (hw : w = constantDisk c + TC d)
    (hf : d.1 =ᵐ[area] (fun x ↦ -2 * (|K x| * exp (diskExtension w x))))
    (hg : d.2 =ᵐ[arc] (fun t ↦ 2 * (H (circleMap 0 1 t) *
      exp (diskExtension w (circleMap 0 1 t) / 2) - 1)))
    (hK : ContinuousOn K X) (hH : Test H) (hv : Test v) (he : EqOn v (diskExtension w) X) :
    ∀ x ∈ Y, fderiv ℝ v x x + 2 = 2 * H x * exp (v x / 2) := by
  have hu := continuousOn_diskExtension w
  have hF : ContinuousOn (fun x ↦ -2 * (|K x| * exp (diskExtension w x))) X :=
    continuousOn_const.mul (hK.abs.mul hu.rexp)
  obtain ⟨A,hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hF
  let b := fun x ↦ 2 * (H x * exp (diskExtension w x / 2) - 1)
  have hb : ContinuousOn b X :=
    continuousOn_const.mul ((hH.cont.mul (hu.div_const 2).rexp).sub continuousOn_const)
  intro x hx
  have hx' := sphere_subset_closedBall hx
  obtain ⟨B,η,hB,hη,hmod⟩ := fixed_boundary_modulus hw hH x hx'
  have hbc : ∀ᶠ z in 𝓝[X] x, ContinuousWithinAt b X z :=
    eventually_mem_nhdsWithin.mono fun z hz ↦ hb z hz
  have hf' : ∀ᶠ z in 𝓝[X] x, ∀ᵐ y ∂area, ‖z-y‖ < η/2 → |d.1 y| ≤ |A| := by
    refine Eventually.of_forall fun z ↦ ?_
    filter_upwards [hf,area_mem] with y hy hy'
    intro _
    rw [hy]
    exact (hA y hy').trans (le_abs_self _)
  have hg' : ∀ᶠ z in 𝓝[X] x, ∀ᵐ t ∂arc, ‖z-circleMap 0 1 t‖ < η/2 →
      |d.2 t - b z| ≤ B * √‖z-circleMap 0 1 t‖ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds x (half_pos hη))] with z hz hzx
    have hzx' := mem_ball.mp hzx
    filter_upwards [hg] with t ht
    intro h
    have hy := sphere_subset_closedBall (circleMap_mem_sphere (0:ℂ) zero_le_one t)
    have htx : dist (circleMap 0 1 t) x < η := by
      rw [← dist_eq_norm] at h
      linarith [dist_triangle (circleMap 0 1 t) z x,dist_comm z (circleMap 0 1 t)]
    rw [ht,← dist_eq_norm]
    exact hmod z hz (by linarith) _ hy htx
  obtain ⟨hc,hn⟩ := neumann_potential_boundary hd hx (abs_nonneg A) hB (half_pos hη) hbc hf' hg'
  have he' : EqOn v ((fun _ ↦ c) + diskExtension (TC d)) X := by
    intro z hz
    rw [he hz,hw]
    change c * 1 + _ = c + _
    rw [mul_one]
    rfl
  have hxd := TauCeti.uniqueDiffOn_closedBall (0:ℂ) zero_lt_one x hx'
  have hd' := fderivWithin_congr' (𝕜 := ℝ) he' hx'
  rw [((hv x hx').differentiableAt one_ne_zero).fderivWithin hxd,
    fderivWithin_add hxd (differentiableWithinAt_const c) (hc.differentiableWithinAt one_ne_zero),
    (differentiableAt_const c).fderivWithin hxd,fderiv_const_apply,zero_add] at hd'
  rw [hd',hn,he hx']
  unfold b
  ring

end GeometricAnalysis.NegativeLiouville
end

