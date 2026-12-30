module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Direction
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option doc.verso true

/-!
# 余弦型边界数据的调和延拓与法向导数
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a d : ℝ} {H : Scalar}

/-- **去掉二阶调和项的边界函数**　$`F(x)=(\cos(ax)+d)/a+x\sin(ax)-a(2x^2-1)/8`。 -/
@[expose] def stripTrace (a d x : ℝ) :=
  (cos (a*x)+d)/a+x*sin (a*x)-a/8*(2*x^2-1)

/-- **去掉二阶调和项后仍单调**　若 $`0<a\le1/2`，$`d,x,y\in\mathbb R`，
$`|x|\le|y|\le1`，则 $`F(x)\le F(y)`。 -/
theorem stripTrace_mono (ha : 0 < a) (ha' : a ≤ 1/2) (d : ℝ) {x y : ℝ}
    (hxy : |x| ≤ |y|) (hy : |y| ≤ 1) : stripTrace a d x ≤ stripTrace a d y := by
  have hd (t : ℝ) : HasDerivAt (stripTrace a d) (a*t*(cos (a*t)-1/2)) t := by
    have h := (hasDerivAt_id' t).const_mul a
    convert (((h.cos.add_const d).div_const a).add
      ((hasDerivAt_id' t).mul h.sin)).sub
      (((((hasDerivAt_id' t).pow 2).const_mul 2).sub_const 1).const_mul (a/8)) using 1
    · rfl
    norm_num
    field_simp
    ring
  have hm : MonotoneOn (stripTrace a d) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := interior_subset ht
    have h0 := mul_nonneg ha.le ht'.1
    have h1 : a*t ≤ 1/2 := by nlinarith [ht'.2]
    rw [(hd t).deriv]
    exact mul_nonneg h0 (by nlinarith [one_sub_sq_div_two_le_cos (x := a*t)])
  have he (t : ℝ) : stripTrace a d |t| = stripTrace a d t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    simp [stripTrace,abs_of_nonpos h]
  simpa only [he] using hm ⟨abs_nonneg x,hxy.trans hy⟩ ⟨abs_nonneg y,hy⟩ hxy

/-- **调和函数在圆周极值处的法向导数**　设 $`f` 在开盘调和，在闭盘连续，
在 $`p\in Y` 可微。若 $`p` 是 $`f|_Y` 的最大点，则 $`Df(p)[p]\ge0`；
若是最小点，则 $`Df(p)[p]\le0`。 -/
theorem harmonic_normal_extrema {f : Scalar} {p : ℂ} (hp : p ∈ Y)
    (hf : HarmonicOnNhd f (ball 0 1)) (hc : ContinuousOn f X) (hd : DifferentiableAt ℝ f p) :
    (IsMaxOn f Y p → 0 ≤ fderiv ℝ f p p) ∧ (IsMinOn f Y p → fderiv ℝ f p p ≤ 0) := by
  have hk : HarmonicOnNhd (fun _ : ℂ ↦ f p) (ball 0 1) := harmonicOnNhd_const _
  have hx := sphere_subset_closedBall hp
  have ht : -p ∈ posTangentConeAt X p := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel]
    exact (convex_closedBall _ _).segment_subset hx (mem_closedBall_self zero_le_one)
  constructor
  · intro h
    have hm : IsMaxOn f X p := fun x hx ↦ hf.subharmonicOn.le_of_le_sphere hc hk
      continuousOn_const (fun _ hy ↦ h hy) x hx
    simpa using hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt ht
  · intro h
    have hm : IsMinOn f X p := fun x hx ↦ hk.subharmonicOn.le_of_le_sphere continuousOn_const
      hf hc (fun _ hy ↦ h hy) x hx
    simpa using hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt ht

/-- **余弦型数据调和延拓的轴上法向导数**　若 $`0<a\le1/2`，$`d` 为实数，
$`H` 在开盘调和、在闭盘附近为 $`C^1`，且在圆周上等于余弦型数据，
则对圆周上的 $`p=x+iy` 有
$`y=0\Rightarrow DH(p)[p]>0` 和 $`x=0\Rightarrow DH(p)[p]<0`。 -/
theorem strip_normal (ha : 0 < a) (ha' : a ≤ 1/2) (hH : Test H)
    (hh : HarmonicContOnCl H (ball (0:ℂ) 1)) (he : EqOn (stripH a d) H Y)
    {p : ℂ} (hp : p ∈ Y) :
    (p.im = 0 → 0 < fderiv ℝ H p p) ∧ (p.re = 0 → fderiv ℝ H p p < 0) := by
  let P : Scalar := fun z ↦ a/8 * (z^2).re
  have hP : HarmonicOnNhd P (ball 0 1) := by
    have h0 : HarmonicOnNhd (fun z : ℂ ↦ (z^2).re) (ball 0 1) := fun z _ ↦
      (show AnalyticAt ℂ (fun z : ℂ ↦ z^2) z from analyticAt_id.pow 2).harmonicAt_re
    exact h0.const_smul (c := a/8)
  have hm := (Complex.reCLM.hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).mul
    (hasFDerivAt_id p))).const_mul (a/8)
  have eq : P = fun z ↦ a/8 * (z*z).re := by simp [P,sq]
  change HasFDerivAt (fun z : ℂ ↦ a/8 * (z*z).re) _ p at hm
  rw [← eq] at hm
  have hder : fderiv ℝ P p p = a/4 * (p.re^2-p.im^2) := by
    rw [hm.fderiv]
    simp [Complex.mul_re]
    ring
  have hpc : Continuous P := by unfold P; fun_prop
  have hds := (hH _ (sphere_subset_closedBall hp)).differentiableAt one_ne_zero
  have h := harmonic_normal_extrema hp (hh.harmonicOnNhd.sub hP) (hH.cont.sub hpc.continuousOn)
    (hds.sub hm.differentiableAt)
  have hs (z : ℂ) (hz : z ∈ Y) : z.re^2+z.im^2=1 := by
    have h0 : ‖z‖^2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hz,one_pow]
    rw [Complex.sq_norm,Complex.normSq_apply] at h0
    simpa [sq] using h0
  have hv (z : ℂ) (hz : z ∈ Y) : (H-P) z = stripTrace a d z.re := by
    rw [Pi.sub_apply,← he hz]
    have ht : (z^2).re = 2*z.re^2-1 := by
      rw [sq,Complex.mul_re]
      nlinarith [hs z hz]
    simp only [P,stripTrace,stripH,stripFactor,ht]
  have hf : fderiv ℝ (H-P) p p = fderiv ℝ H p p - a/4 * (p.re^2-p.im^2) := by
    rw [fderiv_sub hds hm.differentiableAt,← hder]
    rfl
  have hb (z : ℂ) (hz : z ∈ Y) : |z.re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (mem_sphere_zero_iff_norm.mp hz)
  constructor
  · intro hy
    have hx : |p.re| = 1 := by nlinarith [sq_abs p.re,hs p hp,abs_nonneg p.re]
    have hmax : IsMaxOn (H-P) Y p := by
      intro z hz
      change (H-P) z ≤ (H-P) p
      rw [hv _ hp,hv _ hz]
      exact stripTrace_mono ha ha' d ((hb z hz).trans_eq hx.symm) hx.le
    have hn := h.1 hmax
    rw [hf,show p.re^2-p.im^2=1 by nlinarith [hs p hp]] at hn
    linarith
  · intro hx
    have hmin : IsMinOn (H-P) Y p := by
      intro z hz
      change (H-P) p ≤ (H-P) z
      rw [hv _ hp,hv _ hz]
      exact stripTrace_mono ha ha' d (by rw [hx,abs_zero];exact abs_nonneg _) (hb z hz)
    have hn := h.2 hmin
    rw [hf,show p.re^2-p.im^2= -1 by nlinarith [hs p hp]] at hn
    linarith

end GeometricAnalysis.NegativeLiouville
end

