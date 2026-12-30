module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitStress
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.InitialIntegral
import «几何分析».DiskAnalysis.ComplexDerivatives

set_option doc.verso true

/-!
# 基准解线性化的全纯应力
-/

public noncomputable section
open Metric Filter Real Set InnerProductSpace
open scoped Topology ContDiff Laplacian Gradient ComplexConjugate
open GeometricAnalysis.ComplexDerivatives
namespace GeometricAnalysis.NegativeLiouville

variable {q w : Scalar} {z : ℂ}

/-- **线性化方程的混合导数形式**　若实函数 $`q,w` 在 $`z` 处为 $`C^2`，
且 $`w\Delta q+q\Delta w-2\langle\nabla q,\nabla w\rangle=0` 在该点成立，
则 $`wq_{z\bar z}+qw_{z\bar z}=q_z w_{\bar z}+w_z q_{\bar z}` 在该点成立。 -/
theorem orbit_linear_mixed (hq : ContDiffAt ℝ 2 q z) (hw : ContDiffAt ℝ 2 w z)
    (he : w z * Δ q z + q z * Δ w z - 2 * inner ℝ (∇ q z) (∇ w z) = 0) :
    let Q := liftReal q
    let W := liftReal w
    W z * dbar (dz Q) z + Q z * dbar (dz W) z =
      dz Q z * dbar W z + dz W z * dbar Q z := by
  have hq' : dbar (dz (liftReal q)) z = (↑(Δ q z) : ℂ) / 4 := dbar_dz_real hq
  have hw' : dbar (dz (liftReal w)) z = (↑(Δ w z) : ℂ) / 4 := dbar_dz_real hw
  have hI : 2 * (↑(inner ℝ (∇ q z) (∇ w z)) : ℂ) =
      conj (∇ q z) * ∇ w z + conj (∇ w z) * ∇ q z := by
    apply Complex.ext <;>
      simp [real_inner_eq_re_inner ℂ,RCLike.inner_apply] <;> ring
  dsimp only
  rw [hq',hw',ConformalCalculus.dbar_liftReal,ConformalCalculus.dbar_liftReal,
    dz_liftReal (hq.differentiableAt (by simp)),dz_liftReal (hw.differentiableAt (by simp)),
    map_div₀,map_div₀,map_ofNat,starRingEnd_self_apply,starRingEnd_self_apply]
  have hc := congrArg Complex.ofReal he
  push_cast at hc
  rw [hI] at hc
  change (w z:ℂ) * _ + (q z:ℂ) * _ = _
  linear_combination hc / 4

/-- **基准因子的纯复二阶导数**　任取 $`t,c\in\mathbb R, z\in\mathbb C`，
径向因子 $`q=q_{t,c}` 满足 $`q_{zz}(z)=0`。 -/
theorem baseFactor_dz_dz (t c : ℝ) (z : ℂ) :
    dz (dz (liftReal (baseFactor t c))) z = 0 := by
  have hp : dz (liftReal (baseFactor t c)) =
      fun u ↦ (((√(c^2-t)-c)/2:ℝ):ℂ) * conj u := by
    funext u
    rw [dz_liftReal ((baseFactor_jet t c u).1.differentiableAt (by simp)),
      (baseFactor_jet t c u).2.1,Complex.real_smul,map_mul,Complex.conj_ofReal]
    push_cast
    ring
  have hd : DifferentiableAt ℝ (fun u : ℂ ↦ conj u) z := by fun_prop
  have hz : dz (fun u : ℂ ↦ conj u) z = 0 := by
    have hx : DifferentiableAt ℂ (fun u : ℂ ↦ u) z := differentiableAt_id
    rw [dz,TauCeti.wirtingerDeriv_conj_comp_apply (fun u : ℂ ↦ u),hx.conjWirtingerDeriv_eq_zero]
    simp
  rw [hp,dz_mul (differentiableAt_const _) hd,dz_const,hz,zero_mul,mul_zero,add_zero]

/-- **无纯二阶项时的线性应力全纯性**　设 $`\Omega\subset\mathbb C` 开，
$`q,w` 为其上光滑的实函数，$`q\ne0,q_{zz}=0` 且
$`w\Delta q+q\Delta w-2\langle\nabla q,\nabla w\rangle=0` 于 $`\Omega`。
则 $`w_{zz}/q` 在 $`\Omega` 全纯。 -/
theorem linear_stress_holomorphic {Ω : Set ℂ} (ho : IsOpen Ω)
    (hq : ∀ z ∈ Ω, ContDiffAt ℝ ∞ q z) (hw : ∀ z ∈ Ω, ContDiffAt ℝ ∞ w z)
    (hn : ∀ z ∈ Ω, q z ≠ 0) (hzz : ∀ z ∈ Ω, dz (dz (liftReal q)) z = 0)
    (he : ∀ z ∈ Ω, w z * Δ q z + q z * Δ w z - 2 * inner ℝ (∇ q z) (∇ w z) = 0) :
    DifferentiableOn ℂ (fun z ↦ dz (dz (liftReal w)) z / (q z:ℂ)) Ω := by
  intro z hz
  let Q := liftReal q
  let W := liftReal w
  let S := fun u ↦ dz (dz W) u / Q u
  have hQ : ContDiffAt ℝ ∞ Q z := ConformalCalculus.liftReal_smooth (hq z hz)
  have hW : ContDiffAt ℝ ∞ W z := ConformalCalculus.liftReal_smooth (hw z hz)
  have hQ₁ := hQ.differentiableAt (by simp)
  have hW₁ := hW.differentiableAt (by simp)
  have hQz := (dz_smooth hQ).differentiableAt (by simp)
  have hWz := (dz_smooth hW).differentiableAt (by simp)
  have hQb := (dbar_smooth hQ).differentiableAt (by simp)
  have hWb := (dbar_smooth hW).differentiableAt (by simp)
  have hQm := (dbar_smooth (dz_smooth hQ)).differentiableAt (by simp)
  have hWm := (dbar_smooth (dz_smooth hW)).differentiableAt (by simp)
  have hN (u : ℂ) (hu : u ∈ Ω) : Q u ≠ 0 := Complex.ofReal_ne_zero.mpr (hn u hu)
  have hS : DifferentiableAt ℝ S z := by
    unfold S
    simp only [div_eq_mul_inv]
    exact ((dz_smooth (dz_smooth hW)).differentiableAt (by simp)).mul (hQ₁.inv (hN z hz))
  apply DifferentiableAt.differentiableWithinAt
  apply holomorphicAt_of_dbar hS
  have hm : (fun u ↦ W u * dbar (dz Q) u + Q u * dbar (dz W) u) =ᶠ[𝓝 z]
      (fun u ↦ dz Q u * dbar W u + dz W u * dbar Q u) :=
    (ho.eventually_mem hz).mono fun u hu ↦
      orbit_linear_mixed ((hq u hu).of_le (by simp)) ((hw u hu).of_le (by simp)) (he u hu)
  have h0 : dz (dz Q) =ᶠ[𝓝 z] fun _ ↦ 0 := (ho.eventually_mem hz).mono hzz
  have h0' := dbar_congr h0
  rw [dbar_const] at h0'
  have hm' := dz_congr hm
  rw [dz_add (hW₁.fun_mul hQm) (hQ₁.fun_mul hWm),dz_add (hQz.fun_mul hWb) (hWz.fun_mul hQb),
    dz_mul hW₁ hQm,dz_mul hQ₁ hWm,dz_mul hQz hWb,dz_mul hWz hQb,
    ← dbar_dz (hW.of_le (by simp)),← dbar_dz (hQ.of_le (by simp)),
    ← dbar_dz ((dz_smooth hW).of_le (by simp)),← dbar_dz ((dz_smooth hQ).of_le (by simp)),
    h0',h0.eq_of_nhds] at hm'
  have hp (u : ℂ) (hu : u ∈ Ω) : S u * Q u = dz (dz W) u := div_mul_cancel₀ _ (hN u hu)
  have hp' : (fun u ↦ S u * Q u) =ᶠ[𝓝 z] dz (dz W) := (ho.eventually_mem hz).mono hp
  have hh := dbar_congr hp'
  rw [dbar_mul hS hQ₁] at hh
  apply mul_right_cancel₀ (hN z hz)
  apply mul_right_cancel₀ (hN z hz)
  linear_combination hm' + Q z * hh - dbar Q z * hp z hz

/-- **常数据径向解的线性应力**　给定 $`c<a<2c`，令 $`q=q_{2ac-a^2,c}`。
若实函数 $`w` 在开盘光滑且满足
$`w\Delta q+q\Delta w-2\langle\nabla q,\nabla w\rangle=0`，
则 $`w_{zz}/q` 在开盘全纯。 -/
theorem orbit_linear_stress {c a : ℝ} (hca : c < a) (hac : a < 2*c)
    (hw : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ w z)
    (he : ∀ z ∈ ball (0:ℂ) 1, let q := baseFactor (2*a*c-a^2) c;
      w z * Δ q z + q z * Δ w z - 2 * inner ℝ (∇ q z) (∇ w z) = 0) :
    DifferentiableOn ℂ (fun z ↦ dz (dz (liftReal w)) z / (baseFactor (2*a*c-a^2) c z:ℂ))
      (ball (0:ℂ) 1) := by
  obtain ⟨hc,ht,hd,_⟩ := initial_parameters hca hac
  refine linear_stress_holomorphic isOpen_ball (fun z _ ↦ (baseFactor_jet _ _ z).1)
    hw ?_ (fun z _ ↦ baseFactor_dz_dz _ _ z) he
  intro z hz
  obtain ⟨hp,hle⟩ := baseFactor_pos ht.le hc hd (ball_subset_closedBall hz)
  exact (hp.trans_le hle).ne'

end GeometricAnalysis.NegativeLiouville
end

