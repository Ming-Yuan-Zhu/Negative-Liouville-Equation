module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitOscillation
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitStress

import Mathlib.Analysis.Complex.HasPrimitives

set_option doc.verso true

/-!
# 常系数圆盘解的零应力定理
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.ComplexDerivatives
variable {q v : Scalar} {F S : ℂ → ℂ} {c : ℝ}

/-- **原函数实部为常数时的消去**　若 $`S` 在开盘连续，$`F'(z)=zS(z)` 于开盘，
且 $`\Re F` 在开盘为常数，则 $`S=0` 于开盘。 -/
theorem orbit_primitive_vanish (hs : ContinuousOn S (ball (0:ℂ) 1))
    (hd : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt F (z*S z) z)
    (he : ∀ z ∈ ball (0:ℂ) 1, (F z).re = (F 0).re) :
    ∀ z ∈ ball (0:ℂ) 1, S z = 0 := by
  have h₀ (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) (hn : z ≠ 0) : S z = 0 := by
    have hv : Complex.reCLM ∘ F =ᶠ[𝓝 z] fun _ ↦ (F 0).re :=
      (isOpen_ball.eventually_mem hz).mono fun w hw ↦ he w hw
    have ha := Complex.reCLM.hasFDerivAt.comp z ((hd z hz).hasFDerivAt.restrictScalars ℝ)
    have hb := (ha.congr_of_eventuallyEq hv.symm).unique (hasFDerivAt_const (F 0).re z)
    have hc : z*S z = 0 := by
      have h₁ := DFunLike.congr_fun hb 1
      have h₂ := DFunLike.congr_fun hb Complex.I
      apply Complex.ext
      · simpa using h₁
      · simp at h₂ ⊢; linarith
    exact (mul_eq_zero.mp hc).resolve_left hn
  intro z hz
  by_cases hn : z = 0
  · subst z
    have ht : Tendsto S (𝓝[≠] 0) (𝓝 (S 0)) :=
      (hs.continuousAt (isOpen_ball.mem_nhds hz)).continuousWithinAt
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds hz)] with w hw h
    exact (h₀ w h hw).symm
  exact h₀ z hz hn

/-- **原函数的角向导数公式**　设 $`z=re^{it}`，实函数 $`v` 在 $`z` 处光滑，$`q` 在 $`z` 处可微、
$`q(z)>0` 且 $`F'(z)=zv_{zz}(z)/q(z)`。任意常数 $`c`，记
$`b(w)=Dv(w)[w]-v(w)`，则
$`\partial_t(\Re F-(b+c)/(2q))(z)=(b(z)+c)Dq(z)[zi]/(2q(z)^2)`。 -/
theorem orbit_primitive_angular (c r t : ℝ)
    (hv : ContDiffAt ℝ ∞ v (circleMap 0 r t))
    (hq : DifferentiableAt ℝ q (circleMap 0 r t)) (hp : 0 < q (circleMap 0 r t))
    (hd : HasDerivAt F (circleMap 0 r t *
      (dz (dz (liftReal v)) (circleMap 0 r t) / (q (circleMap 0 r t) : ℂ)))
      (circleMap 0 r t)) :
    let b := fun w ↦ fderiv ℝ v w w - v w
    let z := circleMap 0 r t
    HasDerivAt (fun θ ↦ (F (circleMap 0 r θ)).re -
        (b (circleMap 0 r θ) + c) / (2*q (circleMap 0 r θ)))
      ((b z + c) * fderiv ℝ q z (z * Complex.I) / (2*(q z)^2)) t := by
  intro b z
  have hv' := hv.differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b z :=
    (((hv.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).clm_apply
      differentiableAt_id).sub hv'
  have hc := hasDerivAt_circleMap 0 r t
  have hf := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd.comp t hc)
  have he : (z * (dz (dz (liftReal v)) z / (q z : ℂ)) * (z * Complex.I)).re =
      fderiv ℝ b z (z * Complex.I) / (2*q z) := by
    rw [show z * (dz (dz (liftReal v)) z / (q z : ℂ)) * (z * Complex.I) =
      (z^2 * (dz (dz (liftReal v)) z / (q z : ℂ))) * Complex.I by ring,Complex.mul_I_re,
      orbit_weighted_stress_im (q z) hv]
    unfold b
    ring
  change HasDerivAt (fun θ ↦ (F (circleMap 0 r θ)).re)
    ((z * (dz (dz (liftReal v)) z / (q z : ℂ)) * (z * Complex.I)).re) t at hf
  rw [he] at hf
  have hk := (hb.hasFDerivAt.comp_hasDerivAt t hc).add_const c
  have hu := (hq.hasFDerivAt.comp_hasDerivAt t hc).const_mul 2
  change 0 < q z at hp
  convert hf.sub (hk.div hu (by exact (mul_pos zero_lt_two hp).ne')) using 1
  · rfl
  simp only [Function.comp_apply]
  unfold z at *
  field_simp
  ring

/-- **带权全纯应力的消失**　设实函数 $`q>0,v` 在闭盘各点附近为 $`C^1`，$`v`
在开盘光滑，$`v-Dv[z]=c` 于圆周，$`v_{zz}/q` 在开盘全纯。
则 $`v_{zz}/q=0` 于开盘。 -/
theorem orbit_weighted_stress_zero (hv : Test v) (hq : Test q) (hp : ∀ z ∈ X, 0 < q z)
    (hi : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ v z)
    (hb : ∀ z ∈ Y, v z - fderiv ℝ v z z = c)
    (hs : DifferentiableOn ℂ (fun z ↦ dz (dz (liftReal v)) z / (q z : ℂ)) (ball (0:ℂ) 1)) :
    ∀ z ∈ ball (0:ℂ) 1, dz (dz (liftReal v)) z / (q z : ℂ) = 0 := by
  let S := fun z ↦ dz (dz (liftReal v)) z / (q z : ℂ)
  have hS : DifferentiableOn ℂ (fun z ↦ z * S z) (ball (0:ℂ) 1) :=
    differentiableOn_id.mul hs
  obtain ⟨F,hF⟩ := hS.isExactOn_ball
  refine orbit_primitive_vanish hs.continuousOn hF ?_
  let b := fun z ↦ fderiv ℝ v z z - v z + c
  let P := fun z ↦ b z / (2*q z)
  let Q := fun z ↦ b z * fderiv ℝ q z (z * Complex.I) / (2*(q z)^2)
  have hg : ContinuousOn (fderiv ℝ q) X :=
    fun z hz ↦ ((hq z hz).continuousAt_fderiv (by decide)).continuousWithinAt
  have hu : ContinuousOn (fderiv ℝ v) X :=
    fun z hz ↦ ((hv z hz).continuousAt_fderiv (by decide)).continuousWithinAt
  have hc : ContinuousOn b X :=
    ((hu.clm_apply continuousOn_id).sub hv.cont).add continuousOn_const
  have hP : ContinuousOn P X := hc.div (continuousOn_const.mul hq.cont)
    (fun z hz ↦ (mul_pos zero_lt_two (hp z hz)).ne')
  have hQ : ContinuousOn Q X := (hc.mul (hg.clm_apply
    (continuousOn_id.mul continuousOn_const))).div (continuousOn_const.mul (hq.cont.pow 2))
    (fun z hz ↦ (mul_pos zero_lt_two (sq_pos_of_pos (hp z hz))).ne')
  have he : ∀ z ∈ Y, b z = 0 := by
    intro z hz
    unfold b
    linarith only [hb z hz]
  have hf : DifferentiableOn ℂ F (ball (0:ℂ) 1) :=
    fun z hz ↦ (hF z hz).differentiableAt.differentiableWithinAt
  have hh : HarmonicOnNhd (fun z ↦ (F z).re) (ball (0:ℂ) 1) :=
    fun z hz ↦ (hf.analyticAt (isOpen_ball.mem_nhds hz)).harmonicAt_re
  refine orbit_harmonic_constant hh hP hQ (fun z hz ↦ by simp [P,he z hz])
    (fun z hz ↦ by simp [Q,he z hz]) ?_
  intro r hr t
  have hz : circleMap 0 r t ∈ ball (0:ℂ) 1 :=
    closedBall_subset_ball hr.2 (sphere_subset_closedBall (circleMap_mem_sphere _ hr.1.le _))
  exact orbit_primitive_angular c r t (hi _ hz)
    ((hq _ (ball_subset_closedBall hz)).differentiableAt one_ne_zero)
    (hp _ (ball_subset_closedBall hz)) (hF _ hz)

/-- **常边界曲率与全纯应力推出零应力**　设 $`q>0` 在闭盘各点附近为 $`C^1`，
在开盘光滑，$`q-Dq[z]=c` 于圆周，$`q_{zz}/q` 在开盘全纯。
则 $`q_{zz}/q=0` 于开盘。 -/
theorem orbit_stress_zero (hq : Test q) (hp : ∀ z ∈ X, 0 < q z)
    (hi : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ q z)
    (hb : ∀ z ∈ Y, q z - fderiv ℝ q z z = c)
    (hs : DifferentiableOn ℂ (stressCoeff (liftReal q)) (ball (0:ℂ) 1)) :
    ∀ z ∈ ball (0:ℂ) 1, stressCoeff (liftReal q) z = 0 := by
  exact orbit_weighted_stress_zero hq hq hp hi hb hs

end GeometricAnalysis.NegativeLiouville
end

