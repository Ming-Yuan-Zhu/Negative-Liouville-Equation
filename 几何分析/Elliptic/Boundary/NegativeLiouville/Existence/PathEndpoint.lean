module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathFlat
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.Calculus.Gradient
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import TauCeti.Analysis.PDE.PoissonIntegral.Ball

set_option doc.verso true

/-!
# 常曲率路径的零端点和全程质量估计
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskTools.Neumann TauCeti TopologicalSpace
open scoped Laplacian Distributions

/-- **零曲率端点的内部调和性**　设 $`v=(K,h,u)` 是圆盘原弱解且 $`K\equiv0`。
则 $`u` 在 $`D` 内调和。 -/
theorem Solution.harmonic_zero (v : Solution) (hk : v.K = fun _ ↦ 0) :
    HarmonicOnNhd v.u (ball 0 1) := by
  let D : Opens ℂ := ⟨ball 0 1,isOpen_ball⟩
  have hu : ContinuousOn v.u D := v.reg.cont.mono ball_subset_closedBall
  refine (harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) hu).mpr
    (weaklyHarmonicOn_iff.mpr ⟨hu.locallyIntegrableOn D.isOpen.measurableSet,fun φ ↦ ?_⟩)
  have ht {x : ℂ} (hx : x ∉ D) : x ∉ tsupport (φ : Scalar) :=
    fun he ↦ hx (φ.tsupport_subset he)
  have hy {x : ℂ} (hx : x ∈ Y) : x ∉ tsupport (φ : Scalar) :=
    ht fun h ↦ (mem_sphere_zero_iff_norm.mp hx).not_lt (mem_ball_zero_iff.mp h)
  have hw := v.weak φ (fun _ _ ↦ (φ.contDiff.of_le (by simp)).contDiffAt)
  rw [disk_transpose v.reg (fun _ _ ↦ (φ.contDiff.of_le (by simp)).contDiffAt)] at hw
  have hν : (∫ x, v.u x * inner ℝ (∇ (φ : Scalar) x) x ∂ds) = 0 := by
    refine integral_eq_zero_of_ae (ds_mem.mono fun x hx ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [TauCeti.gradient_of_notMem_tsupport (hy hx),inner_zero_left,mul_zero]
  have hb : (∫ x, (lineDensity v.h v.u x - 1) * φ x ∂ds) = 0 := by
    refine integral_eq_zero_of_ae (ds_mem.mono fun x hx ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [image_eq_zero_of_notMem_tsupport (hy hx),mul_zero]
  rw [hν,hb,area,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport (f := Δ (φ : Scalar))
      (fun he ↦ ht hx (TauCeti.tsupport_laplacian_subset _ he)),mul_zero])] at hw
  simp only [density,hk,abs_zero,zero_mul,mul_zero,integral_zero,add_zero,
    zero_sub,neg_eq_zero] at hw
  exact (integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (Δ (φ : Scalar) x)
    (v.u x))).trans hw

/-- **次调和共形因子的全局面积控制**　若 $`w` 在闭盘连续，在开盘次调和，
则 $`2\int_D e^w\le(\int_Y e^{w/2}\,ds)^2`。 -/
theorem subharmonic_area {w : Scalar} (hw : SubharmonicOn w (ball 0 1)) (hc : ContinuousOn w X) :
    2 * (∫ x, exp (w x) ∂area) ≤ (∫ x, exp (w x / 2) ∂ds) ^ 2 := by
  obtain ⟨u,hu,huc,he⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (hc.mono sphere_subset_closedBall)
  have h := hw.le_of_le_sphere hc hu huc fun _ hx ↦ (he hx).symm.le
  have hA : (∫ x, exp (w x) ∂area) ≤ ∫ x, exp (u x) ∂area :=
    integral_mono_ae (int_area hc.rexp) (int_area huc.rexp)
      (area_mem.mono fun x hx ↦ exp_le_exp.mpr (h x hx))
  have hB : (∫ x, exp (u x / 2) ∂ds) = ∫ x, exp (w x / 2) ∂ds :=
    integral_congr_ae (ds_mem.mono fun _ hx ↦ congrArg (fun a ↦ exp (a / 2)) (he hx))
  rw [← hB]
  exact (mul_le_mul_of_nonneg_left hA zero_le_two).trans (harmonic_area hu huc)

/-- **常曲率路径的面积和边界质量显式上界**　若 $`0\le t\le1`、$`K\equiv-t`
且 $`h\ge b>1` 于圆周，则原弱解满足
$`2\int_D e^u\le (2\pi/(b-1))^2` 和
$`0\le\int_Y h e^{u/2}-2\pi\le t(2\pi/(b-1))^2/2`。 -/
theorem Solution.const_path_mass (v : Solution) {t b : ℝ} (ht : t ∈ Icc 0 1)
    (hK : v.K = fun _ ↦ -t) (hb : 1 < b) (hh : ∀ x ∈ Y, b ≤ v.h x) :
    2 * v.volumeOn X ≤ (2 * π / (b - 1)) ^ 2 ∧
      v.B X - 2 * π ∈ Icc 0 (t * (2 * π / (b - 1)) ^ 2 / 2) := by
  have hu : SubharmonicOn v.u (ball 0 1) := by
    rcases ht.1.eq_or_lt with h | h
    · exact (v.harmonic_zero (by simpa [← h] using hK)).subharmonicOn
    have hi := v.interior fun x _ ↦ by simp [hK,h.ne']
    refine ContDiffOn.subharmonicOn_of_laplacian_nonneg
      (fun x hx ↦ (hi x hx).1.contDiffWithinAt) isOpen_ball ?_
    intro x hx
    rw [(hi x hx).2]
    positivity
  have hl := (v.const_path_length ht hK hb hh).1
  have ha : 2 * v.volumeOn X ≤ (2 * π / (b - 1)) ^ 2 := by
    rw [volumeOn,Measure.restrict_eq_self_of_ae_mem area_mem]
    exact (subharmonic_area hu v.reg.cont).trans
      (pow_le_pow_left₀ (integral_nonneg fun x ↦ (exp_pos _).le) hl 2)
  have hk := v.compare_A (c := t) (M := t) (fun x _ ↦ by simp [hK,abs_of_nonneg ht.1]) X
  have hp : 0 ≤ v.volumeOn X := integral_nonneg fun x ↦ (exp_pos _).le
  rw [show v.B X - 2 * π = t * v.volumeOn X by linarith [v.balance]]
  exact ⟨ha,mul_nonneg ht.1 hp,by linarith [mul_le_mul_of_nonneg_left ha ht.1]⟩

/-- **零曲率极限的质量连续性**　设 $`h` 在圆周连续且 $`h>1`。
给定 $`t_n\in[0,1]` 且 $`t_n\to0`，若弱解列满足
$`K_n\equiv-t_n`、$`h_n=h` 于圆周，则
$`\sup_n\int_D e^{u_n}<\infty`，$`A_n(X)\to0` 且 $`B_n(X)\to 2\pi`。 -/
theorem zero_limit_mass {s : ℕ → Solution} {h : Scalar} {t : ℕ → ℝ}
    (hc : ContinuousOn h Y) (hh : ∀ z ∈ Y, 1 < h z) (ht : ∀ n, t n ∈ Icc 0 1)
    (hl : Tendsto t atTop (𝓝 0)) (hK : ∀ n, (s n).K = fun _ ↦ -t n)
    (he : ∀ n, EqOn (s n).h h Y) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧
      Tendsto (fun n ↦ (s n).A X) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (s n).B X) atTop (𝓝 (2 * π)) := by
  obtain ⟨q,hq,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn
    (show Y.Nonempty from ⟨1,by simp [Y]⟩) hc
  have hu (n : ℕ) := (s n).const_path_mass (ht n) (hK n) (hh q hq)
    (fun x hx ↦ (hmin hx).trans_eq (he n hx).symm)
  have ha : Tendsto (fun n ↦ (s n).B X - 2 * π) atTop (𝓝 0) := by
    have hu' : Tendsto (fun n ↦ t n * (2 * π / (h q - 1)) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using (hl.mul_const ((2 * π / (h q - 1)) ^ 2)).div_const 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu'
      (fun n ↦ (hu n).2.1) (fun n ↦ (hu n).2.2)
  refine ⟨⟨(2 * π / (h q - 1)) ^ 2 / 2,?_⟩,ha.congr ?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (le_div_iff₀ zero_lt_two).mpr (by rw [mul_comm];exact (hu n).1)
  · exact fun n ↦ by linarith [(s n).balance]
  · simpa using ha.add_const (2 * π)

end GeometricAnalysis.NegativeLiouville
end

