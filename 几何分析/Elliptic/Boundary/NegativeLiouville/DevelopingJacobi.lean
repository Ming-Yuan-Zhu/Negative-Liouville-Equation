module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import TauCeti.Analysis.Complex.Conformal.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option doc.verso true

/-!
# 负曲率展开映射给出的正 Jacobi 函数

记 $`P(s)=(1+s)/(1-s)`，$`g_F(z)=P(|F(z)|^2)`。
-/

public noncomputable section
open Real Filter Metric Set InnerProductSpace
open scoped Topology Laplacian
namespace GeometricAnalysis.NegativeLiouville

@[expose] def devProfile (s : ℝ) := (1+s)/(1-s)
@[expose] def devG (F : ℂ → ℂ) (z : ℂ) := (1+‖F z‖^2)/(1-‖F z‖^2)

/-- **双曲径向函数的前两阶导数**　对任意 $`s<1`，$`P` 在 $`s` 附近为 $`C^2`，
且 $`P'(s)=2/(1-s)^2,\ P''(s)=4/(1-s)^3`。 -/
theorem devProfile_jet {s : ℝ} (hs : s < 1) :
    ContDiffAt ℝ 2 devProfile s ∧ HasDerivAt devProfile (2/(1-s)^2) s ∧
      HasDerivAt (deriv devProfile) (4/(1-s)^3) s := by
  have hd {a : ℝ} (ha : a < 1) : HasDerivAt devProfile (2/(1-a)^2) a := by
    have h := hasDerivAt_id' a
    convert! (h.const_add 1).fun_div (h.const_sub 1) (sub_pos.mpr ha).ne' using 1
    ring
  refine ⟨?_,hd hs,?_⟩
  · unfold devProfile
    fun_prop (disch := exact (sub_pos.mpr hs).ne')
  have he : deriv devProfile =ᶠ[𝓝 s] fun a ↦ 2/(1-a)^2 := by
    filter_upwards [gt_mem_nhds hs] with a ha using (hd ha).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  convert! (hasDerivAt_const s (2 : ℝ)).fun_div
    (((hasDerivAt_id' s).const_sub 1).fun_pow 2)
    (pow_ne_zero _ (sub_pos.mpr hs).ne') using 1
  norm_num
  have h := sub_pos.mpr hs
  field_simp
  ring

/-- **展开映射的径向复合函数的拉普拉斯**　设 $`F:\mathbb C\to\mathbb C` 在
$`z` 附近全纯，$`|F(z)|<1`。则 $`g_F` 在 $`z` 附近为 $`C^2`，且
$`\Delta g_F(z)=8|F'(z)|^2g_F(z)/(1-|F(z)|^2)^2`。 -/
theorem devG_laplacian {F : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ F z) (hb : ‖F z‖ < 1) :
    ContDiffAt ℝ 2 (devG F) z ∧
      Δ (devG F) z = 8 * ‖deriv F z‖^2 * devG F z / (1-‖F z‖^2)^2 := by
  have hs : ‖F z‖^2 < 1 := by nlinarith [norm_nonneg (F z)]
  obtain ⟨h,h₁,h₂⟩ := devProfile_jet hs
  let f := fun w : ℂ ↦ devProfile (‖w‖^2)
  have hf : ContDiffAt ℝ 2 f (F z) := by
    refine ContDiffAt.comp (f := fun w : ℂ ↦ ‖w‖^2) (F z) h ?_
    exact (contDiff_norm_sq ℝ).contDiffAt
  have hc : ContDiffAt ℂ 2 F z := ha.contDiffAt
  refine ⟨hf.comp z (hc.restrict_scalars ℝ),?_⟩
  change Δ (f ∘ F) z = _
  rw [TauCeti.laplacian_comp_eq_norm_deriv_sq_smul hf hc,smul_eq_mul]
  unfold f devG
  rw [h.laplacian_comp_norm_sq,h₁.deriv,h₂.deriv,Complex.finrank_real_complex]
  push_cast
  have hpos := sub_pos.mpr hs
  field_simp
  ring

/-- **展开映射的径向复合函数的法向导数**　若 $`F:\mathbb C\to\mathbb C`
在 $`z\in\mathbb C` 复可微、$`|F(z)|<1`，且 $`F'(z)z=tF(z)`、
$`t\in\mathbb R`，则 $`Dg_F(z)[z]=4t|F(z)|^2/(1-|F(z)|^2)^2`。 -/
theorem devG_radial {F : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (ha : DifferentiableAt ℂ F z) (hb : ‖F z‖ < 1) (ht : deriv F z * z = (t : ℂ)*F z) :
    fderiv ℝ (devG F) z z = 4*t*‖F z‖^2/(1-‖F z‖^2)^2 := by
  have hs : ‖F z‖^2 < 1 := by nlinarith [norm_nonneg (F z)]
  have hf : fderiv ℝ F z z = t • F z := by
    change _ = (t : ℂ) * F z
    rw [ha.fderiv_restrictScalars_eq_smul_deriv ℝ, smul_eq_mul, mul_comm z,ht]
  have h := (devProfile_jet hs).2.1.comp_hasFDerivAt z
    (ha.restrictScalars ℝ).hasFDerivAt.norm_sq
  change fderiv ℝ (devProfile ∘ (fun w ↦ ‖F w‖^2)) z z = _
  rw [h.fderiv]
  change 2/(1-‖F z‖^2)^2 * ((2:ℕ) • inner ℝ (F z) (fderiv ℝ F z z)) = _
  rw [hf,real_inner_smul_right,real_inner_self_eq_norm_sq,nsmul_eq_mul,Nat.cast_ofNat]
  ring

/-- **负曲率展开映射的正 Jacobi 函数**　取 $`q\in\mathbb C,\kappa>0,0<c<1`，
$`H=\sqrt\kappa(1+c^2)/(2c)`，$`v:\mathbb C\to\mathbb R` 和
$`F:\mathbb C\to\mathbb C`。设 $`F` 在 $`X\setminus\{q\}` 各点附近全纯，
且在该集合上 $`|F|\le c,\ \kappa e^v=4|F'|^2/(1-|F|^2)^2`。
对每个 $`z\in Y\setminus\{q\}`，设 $`|F(z)|=c` 且存在实数 $`t\ge0`
使 $`F'(z)z=tF(z)`。则 $`g_F` 在 $`X\setminus\{q\}` 各点附近属于 $`C^2`，
在该集合上有 $`1\le g_F\le(1+c^2)/(1-c^2),\ \Delta g_F=2\kappa e^v g_F`，
且在 $`Y\setminus\{q\}` 上有 $`\partial_\nu g_F=(\kappa/H)e^{v/2}g_F`。 -/
theorem devG_spec {F : ℂ → ℂ} {q : ℂ} {κ H c : ℝ} {v : Scalar} (hk : 0 < κ)
    (hc : 0 < c) (hc' : c < 1) (hH : H = √κ * (1+c^2) / (2*c))
    (ha : ∀ z ∈ X, z ≠ q → AnalyticAt ℂ F z)
    (hb : ∀ z ∈ X, z ≠ q → ‖F z‖ ≤ c)
    (hm : ∀ z ∈ X, z ≠ q → κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2)
    (hy : ∀ z ∈ Y, z ≠ q → ‖F z‖ = c ∧ ∃ t : ℝ, 0 ≤ t ∧ deriv F z * z = (t : ℂ)*F z) :
    (∀ z ∈ X, z ≠ q → ContDiffAt ℝ 2 (devG F) z) ∧
    (∀ z ∈ X, z ≠ q → 1 ≤ devG F z ∧ devG F z ≤ (1+c^2)/(1-c^2)) ∧
    (∀ z ∈ X, z ≠ q → Δ (devG F) z = 2*κ*exp (v z)*devG F z) ∧
    (∀ z ∈ Y, z ≠ q → fderiv ℝ (devG F) z z = (κ/H)*exp (v z/2)*devG F z) := by
  have hd : 0 < 1-c^2 := by nlinarith
  have h (z : ℂ) (hz : z ∈ X) (hne : z ≠ q) :=
    devG_laplacian (ha z hz hne) ((hb z hz hne).trans_lt hc')
  refine ⟨fun z hz hne ↦ (h z hz hne).1,?_,?_,?_⟩
  · intro z hz hne
    have hle := pow_le_pow_left₀ (norm_nonneg _) (hb z hz hne) 2
    have hp : 0 < 1-‖F z‖^2 := by linarith
    rw [devG]
    refine ⟨(le_div_iff₀ hp).mpr ?_,(div_le_div_iff₀ hp hd).mpr ?_⟩
    · nlinarith
    linarith only [hle]
  · intro z hz hne
    rw [(h z hz hne).2, mul_assoc 2 κ, hm z hz hne]
    ring
  intro z hz hne
  obtain ⟨he,t,ht,ht'⟩ := hy z hz hne
  have ha' := (ha z (sphere_subset_closedBall hz) hne).differentiableAt
  have hnorm : ‖deriv F z‖ = t*c := by
    have hnorm' := congrArg norm ht'
    rwa [norm_mul,mem_sphere_zero_iff_norm.mp hz,mul_one,norm_mul,he,Complex.norm_real,
      Real.norm_of_nonneg ht] at hnorm'
  have hs : √κ * exp (v z/2) = 2 * (t*c)/(1-c^2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt hk.le,sq (exp _),← exp_add,add_halves,
      hm z (sphere_subset_closedBall hz) hne,hnorm,he,div_pow,mul_pow 2]
    norm_num
  rw [devG_radial ha' (he.trans_lt hc') ht',devG,he,hH]
  have hk' := sqrt_pos.mpr hk
  calc
    _ = 2*c*(√κ * exp (v z/2))/(1-c^2) := by rw [hs]; field_simp; ring
    _ = _ := by
      field_simp
      rw [sq_sqrt hk.le]

end GeometricAnalysis.NegativeLiouville
end
