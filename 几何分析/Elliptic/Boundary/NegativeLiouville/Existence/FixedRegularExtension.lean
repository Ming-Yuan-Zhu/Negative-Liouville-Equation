module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import «几何分析».DiskAnalysis.HarmonicExtension

set_option doc.verso true

/-!
# 闭圆盘上一阶相对光滑函数的延拓
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open Complex DiskTools ConformalCalculus
open TauCeti.HalfSpaceExtension
variable {u : Scalar}

/-- **去点圆盘的一阶延拓**　若 $`u:\mathbb C\to\mathbb R` 在闭盘上相对 $`C^1`，
则存在 $`g:\mathbb C\to\mathbb R` 在 $`\mathbb C\setminus\{1\}` 上 $`C^1`，
且在 $`X\setminus\{1\}` 上与 $`u` 相同。 -/
theorem fixed_extension_chart (hu : ContDiffOn ℝ 1 u X) :
    ∃ g : Scalar, (∀ z, z ≠ 1 → ContDiffAt ℝ 1 g z) ∧ EqOn g u (X \ {1}) := by
  have hm : MapsTo cayley Hbar cayleyDisk := TauCeti.bijOn_sub_I_div_add_I_im_nonneg.mapsTo
  have hv : ContDiffOn ℝ 1 (u ∘ cayley) Hbar :=
    hu.comp (fun _ hz ↦ (((cayley_smooth hz).restrict_scalars ℝ).of_le
      (by simp)).contDiffWithinAt) (fun _ hz ↦ (hm hz).1)
  have hs : ContDiff ℝ 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  let L := equivRealProdCLM.symm ∘ Prod.swap
  have h : ContDiffOn ℝ (1 : ℕ) ((u ∘ cayley) ∘ L) (upperHalfSpace ℝ) := by
    rw [Nat.cast_one]
    exact hv.comp (equivRealProdCLM.symm.contDiff.comp hs).contDiffOn fun _ hx ↦
      mem_upperHalfSpace.mp hx
  obtain ⟨g,hg,he⟩ := exists_contDiff_extension_halfSpace 1 _ h
  rw [Nat.cast_one] at hg
  let w := g ∘ Prod.swap ∘ equivRealProdCLM
  have hw : ContDiff ℝ 1 w := hg.comp (hs.comp equivRealProdCLM.contDiff)
  have ew : EqOn w (u ∘ cayley) Hbar := by
    intro z hz
    have hz' : Prod.swap (equivRealProdCLM z) ∈ upperHalfSpace ℝ := mem_upperHalfSpace.mpr hz
    exact (he hz').trans (congrArg (u ∘ cayley) (equivRealProdCLM.symm_apply_apply z))
  refine ⟨w ∘ fromDisk,fun z hz ↦ hw.contDiffAt.comp z
    ((fromDisk_smooth hz).of_le (by simp)),?_⟩
  intro z hz
  have hz' : fromDisk z ∈ Hbar := TauCeti.bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo hz
  exact (ew hz').trans (congrArg u (TauCeti.sub_I_div_add_I_I_mul_one_add_div_one_sub
    (show z ≠ 1 from hz.2)))

/-- **闭圆盘的一阶全局延拓**　若 $`u` 在闭盘上相对 $`C^1`，则存在
$`v\in C^1(\mathbb C,\mathbb R)` 与 $`u` 在闭盘上一致。 -/
theorem fixed_extension_global (hu : ContDiffOn ℝ 1 u X) :
    ∃ v : Scalar, ContDiff ℝ 1 v ∧ EqOn v u X := by
  have hm : MapsTo (fun z : ℂ ↦ -z) X X := by
    intro z hz
    simpa [X] using hz
  obtain ⟨g,hg,eg⟩ := fixed_extension_chart hu
  obtain ⟨r,hr,er⟩ := fixed_extension_chart (hu.comp contDiffOn_id.neg hm)
  let a (z : ℂ) := Real.smoothTransition (z.re + 1/2)
  have ha : ContDiff ℝ 1 a :=
    Real.smoothTransition.contDiff.comp (reCLM.contDiff.add contDiff_const)
  have hp : ∀ᶠ z : ℂ in 𝓝 1, a z = 1 := by
    filter_upwards [((continuous_re.continuousAt.add continuousAt_const).eventually
      (lt_mem_nhds (show (1:ℝ) < (1:ℂ).re + 1/2 by norm_num)))] with z hz
    exact Real.smoothTransition.one_of_one_le hz.le
  have hn : ∀ᶠ z : ℂ in 𝓝 (-1), a z = 0 := by
    filter_upwards [((continuous_re.continuousAt.add continuousAt_const).eventually
      (gt_mem_nhds (show (-1:ℂ).re + 1/2 < (0:ℝ) by norm_num)))] with z hz
    exact Real.smoothTransition.zero_of_nonpos hz.le
  refine ⟨fun z ↦ (1-a z) * g z + a z * r (-z),contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro z
    apply ContDiffAt.add
    · by_cases e : z = 1
      · subst z
        exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq <|
          hp.mono fun w hw ↦ by simp [hw]
      exact (contDiffAt_const.sub ha.contDiffAt).mul (hg z e)
    · by_cases e : z = -1
      · subst z
        exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq <|
          hn.mono fun w hw ↦ by simp [hw]
      exact ha.contDiffAt.mul ((hr _ (fun hx ↦ e (neg_eq_iff_eq_neg.mp hx) :
        -z ≠ 1)).comp z contDiffAt_id.neg)
  · intro z hz
    have e₁ : (1-a z) * g z = (1-a z) * u z := by
      by_cases e : z = 1
      · subst z
        simp [hp.self_of_nhds]
      rw [eg (show z ∈ X \ {1} from ⟨hz,e⟩)]
    have e₂ : a z * r (-z) = a z * u z := by
      by_cases e : z = -1
      · subst z
        simp [hn.self_of_nhds]
      rw [er (show -z ∈ X \ {1} from ⟨hm hz,show -z ≠ 1 from
        fun hx ↦ e (neg_eq_iff_eq_neg.mp hx)⟩)]
      simp
    dsimp only
    rw [e₁,e₂]
    ring

/-- **相对一阶解的原测试空间代表元**　任一闭盘相对 $`C^1` 的实函数
$`u` 都有 $`v\in\mathrm{Test}` 与 $`u` 在闭盘相等。 -/
theorem fixed_extension (hu : ContDiffOn ℝ 1 u X) :
    ∃ v, Test v ∧ EqOn v u X := by
  obtain ⟨v,hv,he⟩ := fixed_extension_global hu
  exact ⟨v,fun _ _ ↦ hv.contDiffAt,he⟩

end GeometricAnalysis.NegativeLiouville
end

