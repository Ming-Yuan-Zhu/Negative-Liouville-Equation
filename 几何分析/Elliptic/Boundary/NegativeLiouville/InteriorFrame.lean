module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.InteriorStress
public import «几何分析».DiskAnalysis.ComplexDerivatives
import Mathlib.Analysis.Calculus.MeanValue

set_option doc.verso true

/-!
# 负曲率方程的开盘全纯标架

记 $`D=B_1(0)\subset\mathbb C`。对 $`w,g:\mathbb C\to\mathbb C` 令
$`A=g'w-gw_z,\ R=\overline A`。
-/

public noncomputable section
open Filter Metric Set TauCeti
open scoped Topology ComplexConjugate ContDiff
open GeometricAnalysis.ComplexDerivatives
namespace GeometricAnalysis.NegativeLiouville

@[expose] def frameA (w g : ℂ → ℂ) (z : ℂ) := deriv g z * w z - g z * dz w z
@[expose] def frameR (w g : ℂ → ℂ) (z : ℂ) := conj (frameA w g z)

variable {g w : ℂ → ℂ} {z : ℂ} {κ : ℝ}

/-- **全纯标架的导数公式**　设 $`\kappa\in\mathbb R`，
$`w:\mathbb C\to\mathbb R\subset\mathbb C` 在 $`z\in\mathbb C` 光滑，
$`w(z)\ne0`，$`g` 在 $`z` 附近全纯。若在 $`z` 有
$`g''=(w_{zz}/w)g,\ w w_{z\bar z}=w_z\overline{w_z}-\kappa/4`，则
$`A_z=0`，$`R` 在 $`z` 复可微且
$`R'=(w_z/w)R+\kappa\bar g/(4w)`。 -/
theorem frameR_deriv (hw : ContDiffAt ℝ ∞ w z) (hn : w z ≠ 0) (hr : ∀ x, conj (w x) = w x)
    (hg : AnalyticAt ℂ g z) (ho : deriv (deriv g) z = dz (dz w) z / w z * g z)
    (hm : w z * dbar (dz w) z = dz w z * conj (dz w z) - (κ:ℂ)/4) :
    dz (frameA w g) z = 0 ∧ HasDerivAt (frameR w g)
      (dz w z / w z * frameR w g z + (κ:ℂ)*conj (g z)/(4*w z)) z := by
  have hd := hw.differentiableAt (by simp)
  have hd' := (dz_smooth hw).differentiableAt (by simp)
  have hf := hg.differentiableAt
  have hf' := hg.deriv.differentiableAt
  have h₁ := hf.restrictScalars ℝ
  have h₂ := hf'.restrictScalars ℝ
  have ha : DifferentiableAt ℝ (frameA w g) z :=
    (h₂.mul hd).sub (h₁.mul hd')
  have hA : dz (frameA w g) z = 0 := by
    unfold frameA
    rw [dz_sub (h₂.fun_mul hd) (h₁.fun_mul hd'),dz_mul h₂ hd,dz_mul h₁ hd',
      show dz g z = deriv g z by rw [dz,hf.wirtingerDeriv_eq_fderiv]; rfl,
      show dz (deriv g) z = deriv (deriv g) z by rw [dz,hf'.wirtingerDeriv_eq_fderiv]; rfl,ho]
    field_simp
    ring
  have hB : dbar (frameA w g) z =
      conj (dz w z) / w z * frameA w g z + (κ:ℂ)*g z/(4*w z) := by
    have hc : dbar w z = conj (dz w z) := by
      rw [dbar,dz,← conjWirtingerDeriv_conj_comp_apply,funext hr]
    unfold frameA
    rw [dbar_sub (h₂.fun_mul hd) (h₁.fun_mul hd'),dbar_mul h₂ hd,dbar_mul h₁ hd',
      show dbar g z = 0 by rw [dbar,hf.conjWirtingerDeriv_eq_zero]; rfl,
      show dbar (deriv g) z = 0 by rw [dbar,hf'.conjWirtingerDeriv_eq_zero]; rfl,hc]
    rw [show dbar (dz w) z = _ from (eq_div_iff hn).mpr ((mul_comm _ _).trans hm)]
    field_simp
    ring
  have hR : DifferentiableAt ℂ (frameR w g) z := by
    refine holomorphicAt_of_dbar (Complex.conjCLE.differentiableAt.comp _ ha) ?_
    change dbar (fun x ↦ conj (frameA w g x)) z = 0
    rw [dbar,conjWirtingerDeriv_conj_comp_apply,← dz,hA,map_zero]
  refine ⟨hA,hR.hasDerivAt.congr_deriv ?_⟩
  rw [← show dz (frameR w g) z = deriv (frameR w g) z by
    rw [dz,hR.wirtingerDeriv_eq_fderiv]; rfl]
  unfold frameR
  rw [dz,wirtingerDeriv_conj_comp_apply,← dbar,hB]
  simp [hr,map_ofNat]

/-- **全纯标架的守恒量导数**　取 $`\kappa>0`，设
$`w:\mathbb C\to\mathbb R\subset\mathbb C` 在 $`z\in\mathbb C` 实可微，
$`w(z)\ne0`，$`g` 在 $`z` 复可微。若 $`R` 在 $`z` 复可微且有
$`R'=(w_z/w)R+\kappa\bar g/(4w)`，则
$`Q=(|g|^2-4|R|^2/\kappa)/w` 在 $`z` 复可微且导数为零。 -/
theorem frameQ_deriv (hk : 0 < κ) (hw : DifferentiableAt ℝ w z)
    (hn : w z ≠ 0) (hr : ∀ x, conj (w x) = w x) (hg : DifferentiableAt ℂ g z)
    (hR : HasDerivAt (frameR w g)
      (dz w z / w z * frameR w g z + (κ:ℂ)*conj (g z)/(4*w z)) z) :
    HasDerivAt (fun x ↦ (g x * conj (g x) -
      4/(κ:ℂ) * (frameR w g x * conj (frameR w g x))) / w x) 0 z := by
  let R := frameR w g
  let a := 4/(κ:ℂ)
  let N := fun x ↦ g x * conj (g x) - a * (R x * conj (R x))
  let Q := fun x ↦ N x / w x
  have hR' : DifferentiableAt ℂ R z := hR.differentiableAt
  have hg' := hg.restrictScalars ℝ
  have hRr := hR'.restrictScalars ℝ
  have hgc : DifferentiableAt ℝ (fun x ↦ conj (g x)) z :=
    Complex.conjCLE.differentiableAt.comp _ hg'
  have hRc : DifferentiableAt ℝ (fun x ↦ conj (R x)) z :=
    Complex.conjCLE.differentiableAt.comp _ hRr
  have hQ : DifferentiableAt ℝ Q z := by
    simp only [Q,div_eq_mul_inv]
    exact ((hg'.mul hgc).sub ((hRr.mul hRc).const_mul a)).mul (hw.inv hn)
  have hdz : dz Q z = 0 := by
    have he : (fun x ↦ Q x * w x) =ᶠ[𝓝 z] N := by
      filter_upwards [hw.continuousAt.eventually_ne hn] with x hx using div_mul_cancel₀ _ hx
    have hd := dz_congr he
    rw [dz_mul hQ hw] at hd
    have hdg {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f z) :
        dz (fun x ↦ conj (f x)) z = 0 := by
      simp [dz,wirtingerDeriv_conj_comp_apply,hf.conjWirtingerDeriv_eq_zero]
    have hdR : dz R z = dz w z / w z * R z + (κ:ℂ)*conj (g z)/(4*w z) := by
      rw [dz,hR'.wirtingerDeriv_eq_fderiv,← deriv]
      exact hR.deriv
    have hRc' : conj (R z) = deriv g z * w z - g z * dz w z := by simp [R,frameR,frameA]
    unfold N at hd
    rw [dz_sub (hg'.fun_mul hgc) ((hRr.fun_mul hRc).const_mul a),
      dz_mul hg' hgc,dz_mul (differentiableAt_const a) (hRr.fun_mul hRc),
      dz_mul hRr hRc, hdg hg, hdg hR', dz_const, hdR,
      show dz g z = deriv g z by rw [dz,hg.wirtingerDeriv_eq_fderiv]; rfl] at hd
    apply mul_right_cancel₀ hn
    rw [zero_mul,eq_sub_iff_add_eq.mpr hd]
    unfold Q N a
    rw [hRc']
    have hk' : (κ:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
    ring
  have hreal : (fun x ↦ conj (Q x)) = Q := by
    ext1 x
    simp [Q,N,a,hr,map_ofNat,mul_comm]
  have hbar : dbar Q z = 0 := by
    rw [dbar,← hreal,conjWirtingerDeriv_conj_comp_apply,← dz,hdz,map_zero]
  have h := holomorphicAt_of_dbar hQ hbar
  rw [dz,h.wirtingerDeriv_eq_fderiv,← deriv] at hdz
  exact h.hasDerivAt.congr_deriv hdz

/-- **开盘上全纯标架的导数和守恒量**　设 $`\kappa>0`，
$`v:\mathbb C\to\mathbb R` 在 $`D` 内光滑，$`g:\mathbb C\to\mathbb C`
在 $`D` 全纯，令 $`w=e^{-v/2}`。若在 $`D` 上有
$`g''=(w_{zz}/w)g,\ w w_{z\bar z}=w_z\overline{w_z}-\kappa/4`，
则 $`R=\overline{g'w-gw_z}` 在 $`D` 上全纯，
且每个 $`z\in D` 均满足
$`R'(z)=(w_z(z)/w(z))R(z)+\kappa\overline{g(z)}/(4w(z))`
以及 $`(|g(z)|^2-4|R(z)|^2/\kappa)/w(z)=(|g(0)|^2-4|R(0)|^2/\kappa)/w(0)`。 -/
theorem interior_frame {v : Scalar} (hk : 0 < κ)
    (hv : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ v z)
    (hg : ∀ z ∈ ball (0:ℂ) 1, AnalyticAt ℂ g z)
    (ho : ∀ z ∈ ball (0:ℂ) 1, deriv (deriv g) z = stressCoeff (liftReal (invFactor v)) z * g z)
    (hm : ∀ z ∈ ball (0:ℂ) 1,
      let w := liftReal (invFactor v)
      w z * dbar (dz w) z = dz w z * conj (dz w z) - (κ:ℂ)/4) :
    let w := liftReal (invFactor v)
    let R := frameR w g
    ∀ z ∈ ball (0:ℂ) 1,
      HasDerivAt R (dz w z / w z * R z + (κ:ℂ)*conj (g z)/(4*w z)) z ∧
      (‖g z‖^2 - 4/κ * ‖R z‖^2)/invFactor v z = (‖g 0‖^2 - 4/κ * ‖R 0‖^2)/invFactor v 0 := by
  intro w R
  let Q := fun x ↦ (g x * conj (g x) - 4/(κ:ℂ) * (R x * conj (R x))) / w x
  have hn (x : ℂ) : w x ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hr (x : ℂ) : conj (w x) = w x := Complex.conj_ofReal _
  have hw (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) : ContDiffAt ℝ ∞ w x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ((hv x hx).neg.div_const 2).exp
  have hR (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) :
      HasDerivAt R (dz w x / w x * R x + (κ:ℂ)*conj (g x)/(4*w x)) x :=
    (frameR_deriv (hw x hx) (hn x) hr (hg x hx) (ho x hx) (hm x hx)).2
  have hQ (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) : HasDerivAt Q 0 x :=
    frameQ_deriv hk ((hw x hx).differentiableAt (by simp)) (hn x) hr
      (hg x hx).differentiableAt (hR x hx)
  have he (x : ℂ) : Q x = ((‖g x‖^2 - 4/κ * ‖R x‖^2)/invFactor v x : ℝ) := by
    unfold Q
    rw [Complex.mul_conj',Complex.mul_conj']
    push_cast
    rfl
  intro z hz
  refine ⟨hR z hz,Complex.ofReal_injective ?_⟩
  rw [← he,← he]
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun x hx ↦ (hQ x hx).differentiableAt.differentiableWithinAt)
    (fun _ hx ↦ (hQ _ hx).deriv) hz (mem_ball_self one_pos)

end GeometricAnalysis.NegativeLiouville
end
