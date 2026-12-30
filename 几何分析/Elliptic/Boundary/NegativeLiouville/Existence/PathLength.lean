module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.WithoutIndex
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option doc.verso true

/-!
# 负常曲率路径至零曲率端点的弧长控制
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskTools.Neumann
open scoped Laplacian

variable {t b : ℝ} {v : Solution}

/-- **圆盘负常曲率的全局线性等周界**　若 $`a>0`，$`|K|\ge a^2` 于闭盘，
则每个对应弱解满足 $`a\int_D e^u\le\int_Y e^{u/2}`。 -/
theorem Solution.linear_area {a : ℝ} (v : Solution) (ha : 0 < a)
    (hk : ∀ x ∈ X, a^2 ≤ |v.K x|) :
    a * v.volumeOn X ≤ ∫ x, exp (v.u x / 2) ∂ds := by
  obtain ⟨w,hw,he,hl⟩ := solve_disk_metric _ v.reg ha
  have hkn (x : ℂ) (hx : x ∈ X) : v.K x ≠ 0 := abs_pos.mp ((sq_pos_of_pos ha).trans_le (hk x hx))
  have hc := v.compare_metric (φ := fun _ ↦ 0) hkn ha continuousOn_const
    (fun _ _ ↦ ⟨contDiffAt_const,by simp⟩)
    (fun x hx ↦ by simpa using hk x hx) hw (fun x hx ↦ by simp only [Pi.add_apply, he hx, add_zero])
    (fun z hz ↦ ⟨(hl z hz).1.of_le (by simp),(hl z hz).2⟩)
  obtain ⟨F,_,hF,hmet⟩ := disk_development (sq_pos_of_pos ha) hl
  have hA : v.volumeOn X ≤ ∫ x, exp (w x) ∂area := by
    rw [volumeOn,Measure.restrict_eq_self_of_ae_mem area_mem]
    refine integral_mono_ae (int_area v.reg.cont.rexp) (int_area hw.rexp) ?_
    filter_upwards [area_mem] with x hx
    exact exp_le_exp.mpr (by simpa using hc x hx)
  have hL : (∫ x, exp (w x/2) ∂ds) = ∫ x, exp (v.u x/2) ∂ds := by
    refine integral_congr_ae (ds_mem.mono fun x hx ↦ ?_)
    exact congrArg (fun a ↦ exp (a / 2)) (he hx)
  rw [← hL]
  refine (mul_le_mul_of_nonneg_left hA ha.le).trans ?_
  have hlim : Tendsto (fun ε : ℝ ↦ (a - ε) * ∫ x, exp (w x) ∂area) (𝓝[>] 0)
      (𝓝 (a * ∫ x, exp (w x) ∂area)) := by
    simpa using ((tendsto_const_nhds (x := a)).sub
      (show Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const
        (∫ x, exp (w x) ∂area)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h := constant_iso_explicit (χ := Function.const ℂ 1) (show 0 < ε from hε) ha
    (fun _ _ ↦ contDiffAt_const) hw hF hmet
  simp only [gradient_const, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, integral_zero, add_zero] at h
  simpa using h

/-- **至零曲率端点的一致周长界**　设 $`0\le t\le1,\ K\equiv-t,\ h\ge b>1` 于圆周。
则任一弱解满足 $`L=\int_Y e^{u/2}\le 2\pi/(b-1)` 及
$`\int_Y h e^{u/2}\le 2\pi/(b-1)+2\pi`。 -/
theorem Solution.const_path_length (v : Solution) (ht : t ∈ Icc 0 1)
    (hK : v.K = fun _ ↦ -t) (hb : 1 < b) (hh : ∀ x ∈ Y, b ≤ v.h x) :
    (∫ x, exp (v.u x / 2) ∂ds) ≤ 2 * π / (b - 1) ∧ v.B X ≤ 2 * π / (b - 1) + 2 * π := by
  let L := ∫ x, exp (v.u x / 2) ∂ds
  have hk (x : ℂ) : |v.K x| = t := by simp [hK,abs_of_nonneg ht.1]
  have ha : v.A X ≤ L := by
    refine (v.compare_A (c := t) (M := t) (fun x _ ↦ by simp [hk x]) X).2.trans ?_
    rcases ht.1.eq_or_lt with ht0 | ht0
    · rw [← ht0,zero_mul]
      exact integral_nonneg fun x ↦ (exp_pos _).le
    have hsq : t ≤ √t := by nlinarith [sqrt_nonneg t,sq_sqrt ht.1,ht.2]
    refine (mul_le_mul_of_nonneg_right hsq (show 0 ≤ v.volumeOn X from
      integral_nonneg fun x ↦ (exp_pos _).le)).trans ?_
    exact v.linear_area (sqrt_pos.mpr ht0) (fun x _ ↦ by rw [sq_sqrt ht.1,hk x])
  have hc : b * L ≤ v.B X := by
    unfold L
    rw [Solution.B,Measure.restrict_eq_self_of_ae_mem
      (ds_mem.mono fun _ h ↦ sphere_subset_closedBall h),← integral_const_mul]
    refine integral_mono_ae ((int_ds (v.reg.trace.div_const 2).rexp).const_mul _)
      (int_ds v.contB) ?_
    filter_upwards [ds_mem] with x hx
    exact mul_le_mul_of_nonneg_right (hh x hx) (exp_pos _).le
  have hl : L ≤ 2 * π / (b - 1) := (le_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith [v.balance])
  exact ⟨hl,by linarith [v.balance]⟩

end GeometricAnalysis.NegativeLiouville
end

