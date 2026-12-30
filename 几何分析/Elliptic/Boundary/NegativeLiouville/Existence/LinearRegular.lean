module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedRegular
import «几何分析».DiskAnalysis.Green
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.TangentCone.Basic

set_option doc.verso true

/-!
# 圆盘线性化势方程的经典正则性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff Laplacian Distributions
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {w : DiskFunction} {d : Data} {A B v : Scalar}

/-- **线性化边界源的局部半阶 Hölder 估计**　设 $`w=c+Td`，
$`d\in L^4(D)\times L^4((-\pi,\pi])` 且 $`B\in\mathrm{Test}`。
对每个 $`x\in X` 存在 $`M\ge0,\eta>0`，使得
$`|B(y)w(y)-B(z)w(z)|\le M\sqrt{|y-z|}` 对 $`y,z\in X\cap B_\eta(x)` 成立。 -/
theorem linear_boundary_modulus {c : ℝ} (hw : w = constantDisk c + TC d)
    (hB : Test B) (x : ℂ) (hx : x ∈ X) :
    ∃ M η : ℝ, 0 ≤ M ∧ 0 < η ∧ ∀ z ∈ X, dist z x < η → ∀ y ∈ X, dist y x < η →
      |B y * diskExtension w y - B z * diskExtension w z| ≤ M * √(dist z y) := by
  obtain ⟨L,r,hL,hr,hl⟩ := neumann_modulus (d := d) (H := fun y ↦ c+B y)
    (G := fun u ↦ u^2) hx (contDiffAt_const.add (hB x hx)) (by fun_prop)
  obtain ⟨N,s,hN,hs,hn⟩ := neumann_modulus (d := d) (H := fun y ↦ c-B y)
    (G := fun u ↦ u^2) hx (contDiffAt_const.sub (hB x hx)) (by fun_prop)
  have he (y : ℂ) : diskExtension w y = c + diskExtension (TC d) y := by
    rw [hw]
    change c * 1 + _ = _
    rw [mul_one]
    rfl
  refine ⟨(L+N)/4,min r s,by positivity,lt_min hr hs,?_⟩
  intro z hz hz' y hy hy'
  obtain ⟨hzr,hzs⟩ := lt_min_iff.mp hz'
  obtain ⟨hyr,hys⟩ := lt_min_iff.mp hy'
  obtain ⟨hp,hp'⟩ := abs_le.mp (hl z hz hzr y hy hyr)
  obtain ⟨hm,hm'⟩ := abs_le.mp (hn z hz hzs y hy hys)
  simp only [Pi.add_apply] at hp hp' hm hm'
  rw [he y,he z]
  exact abs_le.mpr ⟨by linarith only [hp,hm'],by linarith only [hp',hm]⟩

/-- **线性化势的内部光滑性与方程**　设 $`w=Pw+Td`，其中 $`P` 为边界平均，
$`d\in L^4(D)\times L^4((-\pi,\pi])`，$`d_1=-2Aw` 在开盘几乎处处成立，
$`A\in C^\infty(D)`，且 $`v=w` 于闭盘。则 $`v` 在开盘光滑，且
$`\Delta v=2Av` 在开盘逐点成立。 -/
theorem linear_interior (hI : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ A z)
    (hw : w = constantDisk (boundaryMean w) + TC d)
    (hf : d.1 =ᵐ[area] (fun z ↦ -2 * (A z * diskExtension w z)))
    (he : EqOn v (diskExtension w) X) :
    ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ v z ∧ Δ v z = 2*(A z * v z) := by
  let F : ℂ × ℝ → ℝ := fun t ↦ 2 * (A t.1 * t.2)
  have ha : ContDiffOn ℝ ∞ A unitOpen := fun _ hz ↦ (hI _ hz).contDiffWithinAt
  have hF : ContDiffOn ℝ ∞ F (unitOpen ×ˢ univ) :=
    contDiffOn_const.mul ((ha.comp contDiffOn_fst (show
      MapsTo Prod.fst (unitOpen ×ˢ (univ : Set ℝ)) unitOpen from fun _ h ↦ h.1)).mul
        contDiffOn_snd)
  have h : d.1 =ᵐ[area] (fun x ↦ -(F (x,diskExtension w x))) := by
    filter_upwards [hf] with x hx
    rw [hx,neg_mul]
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
  intro z hz
  have he' : v =ᶠ[𝓝 z] diskExtension w :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hy ↦ he (ball_subset_closedBall hy)
  refine ⟨(hsm.contDiffAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq he',?_⟩
  rw [(laplacian_congr_nhds he').eq_of_nhds,heq hz,he'.eq_of_nhds]

/-- **圆盘线性化不动点的经典正则性**　设 $`A,B\in\mathrm{Test}` 且
$`A\in C^\infty(D)`。取 $`w\in C(X)`、$`d\in L^4(D)\times L^4((-\pi,\pi])`，
假设 $`\int_Dd_1+\int_{(-\pi,\pi]}d_2=0`，$`w=Pw+Td`，其中 $`P` 为边界平均，
且 $`d_1(z)=-2A(z)w(z)` 与 $`d_2(t)=B(e^{it})w(e^{it})` 各自几乎处处成立。
则存在 $`v\in\mathrm{Test}` 在闭盘等于 $`w`，在开盘光滑并满足
$`\Delta v=2Av`，且在圆周逐点满足 $`\partial_\nu v=Bv`。 -/
theorem linear_regular (hA : Test A) (hB : Test B)
    (hI : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ A z)
    (hd : totalSource d = 0) (hw : w = constantDisk (boundaryMean w) + TC d)
    (hf : d.1 =ᵐ[area] (fun z ↦ -2 * (A z * diskExtension w z)))
    (hg : d.2 =ᵐ[arc] (fun t ↦ B (circleMap 0 1 t) * diskExtension w (circleMap 0 1 t))) :
    ∃ v : Scalar, Test v ∧ EqOn v (diskExtension w) X ∧
      (∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ v z ∧ Δ v z = 2*(A z * v z)) ∧
      (∀ z ∈ Y, fderiv ℝ v z z = B z * v z) := by
  have hu := continuousOn_diskExtension w
  have hF : ContinuousOn (fun z ↦ -2 * (A z * diskExtension w z)) X :=
    continuousOn_const.mul (hA.cont.mul hu)
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hF
  have h₁ : ∀ᵐ z ∂area, |d.1 z| ≤ |M| := by
    filter_upwards [hf,area_mem] with z hz hz'
    rw [hz]
    exact (hM z hz').trans (le_abs_self _)
  let b := fun z ↦ B z * diskExtension w z
  have hb : ContinuousOn b X := hB.cont.mul hu
  have hmod := linear_boundary_modulus hw hB
  obtain ⟨v,hv,he⟩ := fixed_extension (fixed_regular_of_modulus hw (abs_nonneg M) h₁ hg hb hmod)
  refine ⟨v,hv,he,linear_interior hI hw hf he,?_⟩
  intro x hx
  have hx' := sphere_subset_closedBall hx
  obtain ⟨L,η,hL,hη,hl⟩ := hmod x hx'
  have hbc : ∀ᶠ z in 𝓝[X] x, ContinuousWithinAt b X z :=
    eventually_mem_nhdsWithin.mono fun z hz ↦ hb z hz
  have hf' : ∀ᶠ z in 𝓝[X] x, ∀ᵐ y ∂area, ‖z-y‖ < η/2 → |d.1 y| ≤ |M| :=
    Eventually.of_forall fun _ ↦ h₁.mono fun _ h _ ↦ h
  have hg' : ∀ᶠ z in 𝓝[X] x, ∀ᵐ t ∂arc, ‖z-circleMap 0 1 t‖ < η/2 →
      |d.2 t - b z| ≤ L * √‖z-circleMap 0 1 t‖ := by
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
    exact hl z hz (by linarith) _ hy htx
  obtain ⟨hc,hn⟩ := neumann_potential_boundary hd hx (abs_nonneg M) hL (half_pos hη) hbc hf' hg'
  let c := boundaryMean w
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

end GeometricAnalysis.NegativeLiouville
end
