module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedRegularExtension
import «几何分析».DiskAnalysis.HarmonicExtension
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# 闭盘和圆周上的曲率数据

闭盘外的取值不影响弱方程或系数收敛。只在需要环境导数时选取延拓。
-/

public noncomputable section
open Complex Filter Metric Set
open scoped Topology Real ContDiff

namespace GeometricAnalysis.NegativeLiouville

/-- 圆周迹按角度为一阶光滑时，可作径向延拓，并在原点附近截断为零。 -/
theorem extend_circle_c1 {h : Scalar} (hh : ContDiff ℝ 1 (h ∘ circleMap 0 1)) :
    ∃ H : Scalar, Test H ∧ EqOn h H Y := by
  let f := h ∘ circleMap 0 1
  have ha {z : ℂ} (hz : z ∈ slitPlane) : ContDiffAt ℝ 1 arg z := by
    have hlog : ContDiffAt ℝ 1 Complex.log z := (contDiffAt_log hz).restrict_scalars ℝ
    simpa only [Function.comp_def, imCLM_apply, log_im] using
      (imCLM.contDiff.contDiffAt.comp z hlog)
  have hf {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ 1 (fun w : ℂ ↦ f w.arg) z := by
    by_cases he : z ∈ slitPlane
    · exact hh.contDiffAt.comp z (ha he)
    have hn : -z ∈ slitPlane := by
      rw [mem_slitPlane_iff, not_or, not_lt, not_not] at he
      refine Or.inl (show 0 < (-z).re from ?_)
      rw [neg_re, neg_pos]
      exact lt_of_le_of_ne he.1 (fun e ↦ hz (Complex.ext e he.2))
    have hd : ContDiffAt ℝ 1 (fun w : ℂ ↦ (-w).arg + π) z :=
      ((ha hn).comp z contDiffAt_id.neg).add contDiffAt_const
    refine (hh.contDiffAt.comp z hd).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz] with w hw
    change h (circleMap 0 1 w.arg) = h (circleMap 0 1 ((-w).arg + π))
    apply congrArg h
    apply mul_left_cancel₀ (show (‖w‖ : ℂ) ≠ 0 from ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
    simp only [circleMap_zero, ofReal_one, one_mul, ofReal_add, add_mul, exp_add_pi_mul_I,
      norm_mul_exp_arg_mul_I, mul_neg]
    simpa only [norm_neg, neg_neg] using (congrArg Neg.neg (norm_mul_exp_arg_mul_I (-w))).symm
  let χ (z : ℂ) := Real.smoothTransition (2 * ‖z‖ - 1)
  refine ⟨fun z ↦ χ z * f z.arg, ?_, ?_⟩
  · intro z _
    by_cases hz : z = 0
    · subst z
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < (1/2 : ℝ) by norm_num)] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      have he : χ w = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      exact (congrArg (· * f w.arg) he).trans (zero_mul _)
    have hc : ContDiffAt ℝ 1 χ z :=
      Real.smoothTransition.contDiff.contDiffAt.comp z
        ((contDiffAt_const.mul (contDiffAt_id.norm ℝ hz)).sub contDiffAt_const)
    exact hc.mul (hf hz)
  · intro z hz
    have he := mem_sphere_zero_iff_norm.mp hz
    have hc : χ z = 1 := Real.smoothTransition.one_of_one_le (by rw [he]; norm_num)
    have hz' : circleMap 0 1 z.arg = z := by simpa only [he] using circleMap_zero_norm_arg z
    simp only [f, Function.comp_apply, hc, hz', one_mul]

/-- 闭盘上相对光滑的实值系数有全平面光滑的代表。 -/
theorem extend_disk_smooth {K : Scalar} (hK : ContDiffOn ℝ ∞ K X) :
    ∃ F : Scalar, ContDiff ℝ ∞ F ∧ EqOn F K X := by
  have hc : ContDiffOn ℝ ∞ (Complex.ofRealCLM ∘ K) X :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hK
  obtain ⟨G,hG,he⟩ := HarmonicExtension.closed_extension hc
  refine ⟨Complex.reCLM ∘ G, Complex.reCLM.contDiff.comp hG, ?_⟩
  intro z hz
  exact congrArg Complex.re (he hz)

/-- 改变闭盘外的高斯曲率，保持解函数和边界数据不变。 -/
@[expose] def Solution.withK (s : Solution) {F : Scalar} (e : EqOn F s.K X) : Solution where
  K := F
  h := s.h
  u := s.u
  regK := s.regK.congr (fun _ hx ↦ e hx)
  regh := s.regh
  reg := s.reg
  weak := by
    intro φ hφ
    rw [s.weak φ hφ]
    have ha : (fun x ↦ density F s.u x * φ x) =ᵐ[DiskTools.Neumann.area]
        (fun x ↦ density s.K s.u x * φ x) := by
      filter_upwards [area_mem] with x hx
      simp only [density, e hx]
    rw [MeasureTheory.integral_congr_ae ha]

/-- 闭盘相对导数只依赖闭盘上的值，因而替换延拓保持一阶一致收敛。 -/
theorem Converges.withK {s : ℕ → Solution} {K h F : Scalar} {G : ℕ → Scalar}
    (cv : Converges s K h) (e : EqOn F K X) (en : ∀ n, EqOn (G n) (s n).K X) :
    Converges (fun n ↦ (s n).withK (en n)) F h where
  regK := cv.regK.congr (fun _ hx ↦ e hx)
  regh := cv.regh
  neg := fun x hx ↦ (e hx).trans_lt (cv.neg x hx)
  pos := cv.pos
  K0 := (cv.K0.congr_right e.symm).congr (.of_forall fun n ↦ (en n).symm)
  K1 := by
    apply TendstoUniformlyOn.congr (cv.K1.congr_right
      (fun _ hx ↦ fderivWithin_congr' e.symm hx))
    exact .of_forall fun n _ hx ↦ fderivWithin_congr' (en n).symm hx
  h0 := cv.h0
  h1 := cv.h1

end GeometricAnalysis.NegativeLiouville
end
