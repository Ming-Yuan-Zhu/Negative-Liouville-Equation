module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Comparison
public import «几何分析».Elliptic.Boundary.NegativeLiouville.SupercriticalCut
public import «几何分析».Elliptic.Boundary.NegativeLiouville.LocalFlux
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 调和函数修正与曲率下界的局部化
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped Laplacian

/-- **在指定边界点保持取值的调和修正**　若 $`p\in Y`，$`R,a,c>0`，
则存在光滑仿射函数 $`\phi`，满足 $`\Delta\phi=0,\ \phi(p)=0`，
且 $`\phi\le0` 于闭盘，$`a^2e^\phi\le c` 于 $`X\setminus B_R(p)`。 -/
theorem harmonic_tilt {p : ℂ} {R a c : ℝ} (hp : p ∈ Y) (hr : 0 < R)
    (ha : 0 < a) (hc : 0 < c) :
    ∃ φ : Scalar, ContDiff ℝ 2 φ ∧ (∀ z, Δ φ z = 0) ∧ φ p = 0 ∧
      (∀ x ∈ X, φ x ≤ 0) ∧ ∀ x ∈ X, R ≤ dist x p → a^2 * exp (φ x) ≤ c := by
  let t := |log (c/a^2)| / (R^2/2)
  let L : ℂ →L[ℝ] ℝ := t • innerSL ℝ p
  let φ := (L : Scalar) - Function.const ℂ t
  have hnorm := mem_sphere_zero_iff_norm.mp hp
  have ht : 0 ≤ t := by unfold t; positivity
  have hl (x : ℂ) : φ x = t * (inner ℝ p x - 1) := by
    simp [φ,L,mul_sub]
  refine ⟨φ,L.contDiff.sub contDiff_const,?_,?_,?_,?_⟩
  · intro z
    have hd : ContDiffAt ℝ 2 (L : Scalar) z := L.contDiff.contDiffAt
    rw [show φ = (L : Scalar) - Function.const ℂ t from rfl,hd.laplacian_sub
      (show ContDiffAt ℝ 2 (Function.const ℂ t) z from contDiffAt_const),
      L.laplacian]
    change (0:ℝ) - Δ (fun _ : ℂ ↦ t) z = 0
    rw [laplacian_const,Pi.zero_apply,sub_zero]
  · rw [hl,real_inner_self_eq_norm_sq,hnorm]
    ring
  · intro x hx
    have h := real_inner_le_norm p x
    rw [hnorm,one_mul] at h
    rw [hl]
    exact mul_nonpos_of_nonneg_of_nonpos ht
      (sub_nonpos.mpr (h.trans (mem_closedBall_zero_iff.mp hx)))
  intro x hx hd
  have h₁ : inner ℝ p x - 1 ≤ -(R^2/2) := by
    rw [dist_comm,dist_eq_norm] at hd
    have h₂ := pow_le_pow_left₀ hr.le hd 2
    rw [norm_sub_sq_real,hnorm] at h₂
    nlinarith [mem_closedBall_zero_iff.mp hx,norm_nonneg x]
  have h₂ : φ x ≤ log (c/a^2) := by
    rw [hl]
    refine (mul_le_mul_of_nonneg_left h₁ ht).trans ?_
    rw [mul_neg, show t * (R^2/2) = _ from div_mul_cancel₀ _ (by positivity : R^2/2 ≠ 0)]
    exact neg_abs_le _
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < a^2)]
  exact (exp_le_exp.mpr h₂).trans_eq (exp_log (by positivity))

/-- **超临界点的常曲率比较参数**　设 $`K_n\to K<0,h_n\to h>0` 分别在闭盘、
圆周 $`C^1` 收敛，$`p\in S_1`。存在 $`a,B,H,t,r,\varepsilon>0`，$`B<tH`，
$`t<a-\varepsilon`，实数 $`C` 和 $`C^2` 函数 $`\phi,\chi,\eta`，满足
$`\Delta\phi=0,\phi|_X\le0,\eta=\chi^2`，$`\eta|_{X\cap B_r(p)}=1`，
$`t\le(a-\varepsilon)e^\phi` 于 $`X\cap\{\eta\ne0\}`。对充分大 $`n`，闭盘上
$`a^2 e^\phi\le|K_n|` 且 $`H\int_Y\eta e^{u_n/2}\le B\int_D\eta e^{u_n}+C`。 -/
theorem comparison_parameters {s : ℕ → Solution} {K h : Scalar} {p : ℂ}
    (cv : Converges s K h) (hp : p ∈ S₁ s K h) :
    ∃ (a B H t r ε C : ℝ) (φ χ η : Scalar),
      0 < a ∧ 0 < B ∧ 0 < H ∧ 0 < t ∧ 0 < r ∧ 0 < ε ∧ B < t*H ∧ t < a-ε ∧
      ContDiff ℝ 2 φ ∧ ContDiff ℝ 2 χ ∧ ContDiff ℝ 2 η ∧
      (∀ z, Δ φ z = 0) ∧ (∀ x ∈ X, φ x ≤ 0) ∧ η = (fun x ↦ χ x ^ 2) ∧
      (∀ x ∈ X, dist x p < r → η x = 1) ∧
      (∀ x ∈ X, η x ≠ 0 → t ≤ (a-ε)*exp (φ x)) ∧
      ∀ᶠ n in atTop, (∀ x ∈ X, a^2 * exp (φ x) ≤ |(s n).K x|) ∧
        H * weightedLength η (s n).u ≤ B * weightedArea η (s n).u + C := by
  obtain ⟨a,B,H,R,_,η₀,ha,hB,hH,hgap,hR,_,_,_,_,_,h1,_,hco⟩ := cv.supercritical_cut hp
  obtain ⟨c,_,hc,_,hglob⟩ := cv.bounds
  obtain ⟨φ,hφ,hΔ,hp0,hneg,hsmall⟩ := harmonic_tilt hp.2.1 (by positivity : 0 < 4*R) ha hc
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_iff₀ hH).mpr hgap)
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr ht')
  have hc' : Continuous (fun x ↦ (a-ε)*exp (φ x)) :=
    continuous_const.mul hφ.continuous.rexp
  have hnear : ∀ᶠ x in 𝓝 p, t < (a-ε)*exp (φ x) := by
    apply hc'.continuousAt.eventually_const_lt
    change t < (a-ε)*exp (φ p)
    rw [hp0,exp_zero,mul_one]
    linarith
  obtain ⟨d,hd,hclose⟩ := Metric.mem_nhds_iff.mp hnear
  have hd' := lt_min hd hR
  obtain ⟨χ,η,hχ,he,heq,hb,hn,_,hz,hone⟩ := neumann_cut hp.2.1 hd'
  have hcap (x : ℂ) (hx : x ∈ X) (h : η x ≠ 0) : dist x p < d ∧ dist x p < R :=
    lt_min_iff.mp (lt_of_not_ge (fun hl ↦ h (hz x hx hl)))
  have hb' (x : ℂ) (hx : x ∈ X) : 0 ≤ η x ∧ η x ≤ 1 := by
    rw [heq]
    exact ⟨sq_nonneg _,pow_le_one₀ (hb x hx).1 (hb x hx).2⟩
  obtain ⟨C,hC⟩ := cv.weighted_flux hB.le he hb' hn (H := H) (by
    filter_upwards [hco] with n h
    refine ⟨fun x hx hne ↦ (h.1 x hx (by linarith [(hcap x hx hne).2])).2,?_⟩
    intro x hx hne
    have hx' := sphere_subset_closedBall hx
    exact h.2 x hx (by rw [h1 x hx' (hcap x hx' hne).2.le]; exact one_ne_zero))
  refine ⟨a,B,H,t,min d R/4,ε,C,φ,χ,η,ha,hB,hH,(div_pos hB hH).trans ht,by positivity,
    hε,(div_lt_iff₀ hH).mp ht,by linarith,hφ,hχ,he,hΔ,hneg,heq,
    fun x hx hl ↦ hone x hx hl.le,?_,?_⟩
  · intro x hx hn
    exact le_of_lt (hclose (mem_ball.mpr (hcap x hx hn).1))
  filter_upwards [hco,hglob,hC] with n hh hg hf
  refine ⟨fun x hx ↦ ?_,hf⟩
  rcases lt_or_ge (dist x p) (4*R) with h | h
  · exact (mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr (hneg x hx))).trans
      (hh.1 x hx h).1
  exact (hsmall x hx h).trans (hg.1 x hx).1

end GeometricAnalysis.NegativeLiouville
end
