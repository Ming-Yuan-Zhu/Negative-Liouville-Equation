module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevelopingBound
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Mobius
import TauCeti.Analysis.Complex.Conformal.Moebius
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Schwarz

set_option doc.verso true

/-!
# 展开映射的边界 Julia 不等式

记 $`D=B_1(0)\subset\mathbb C`，$`X=\overline D`，$`Y=\partial D`，
$`m_a(z)=(z-a)/(1-\bar a z)`，$`J_a=|m'_a|`。
-/

public noncomputable section
open Filter Metric Set InnerProductSpace
open scoped Topology ComplexConjugate
namespace GeometricAnalysis.NegativeLiouville

/-- **单位圆周上逆自同构的伸缩因子**

若 $`w\in D,z\in Y`，则 $`J_{-w}(m_w(z))(1-|w|^2)=|z-w|^2`。 -/
theorem jac_inverse_boundary {w z : ℂ} (hw : ‖w‖ < 1) (hz : z ∈ Y) :
    jac (-w) (mob w z) * (1 - ‖w‖ ^ 2) = dist z w ^ 2 := by
  have hd := mob_den hw (sphere_subset_closedBall hz)
  have hn : ‖-w‖ < 1 := by rwa [norm_neg]
  have he := mob_den hn (sphere_subset_closedBall (mob_Y hw hz))
  have h₁ : ‖z-w‖ = ‖1 - star w * z‖ := by
    have h := mem_sphere_zero_iff_norm.mp (mob_Y hw hz)
    rwa [mob, norm_div, div_eq_iff (norm_ne_zero_iff.mpr hd), one_mul] at h
  have h₂ : ‖1 - star (-w) * mob w z‖ * ‖1 - star w * z‖ = 1 - ‖w‖ ^ 2 := by
    rw [← norm_mul, sub_mul, one_mul, mul_assoc, mob, div_mul_cancel₀ _ hd,
      star_neg, neg_mul, sub_neg_eq_add]
    rw [show 1 - star w * z + star w * (z - w) = 1 - star w * w by ring]
    exact TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hw.le
  rw [dist_eq_norm, h₁, jac, norm_neg, ← h₂]
  have : ‖1 - star (-w) * mob w z‖ ≠ 0 := norm_ne_zero_iff.mpr he
  field_simp

/-- **Schwarz 引理在可微边界点的导数下界**

若 $`G:\mathbb C\to\mathbb C` 在 $`D` 上全纯，$`G(D)\subseteq X`，$`G(0)=0`，
$`z\in Y`，$`G(z)\in Y`，且 $`G` 在 $`z` 处复可微，则 $`1\le |G'(z)|`。 -/
theorem boundary_schwarz {G : ℂ → ℂ} {z d : ℂ}
    (hg : DifferentiableOn ℂ G (ball 0 1)) (hm : MapsTo G (ball 0 1) X)
    (h₀ : G 0 = 0) (hz : z ∈ Y) (hy : G z ∈ Y) (hd : HasDerivAt G d z) : 1 ≤ ‖d‖ := by
  have hz' := mem_sphere_zero_iff_norm.mp hz
  have hy' := mem_sphere_zero_iff_norm.mp hy
  let U := insert z (ball (0:ℂ) 1)
  have hmax : IsMaxOn (fun x ↦ ‖G x‖^2 - ‖x‖^2) U z := by
    intro x hx
    rcases hx with h | h
    · exact h.symm ▸ le_rfl
    have hle := Complex.norm_le_norm_of_mapsTo_ball hg hm h₀ (mem_ball_zero_iff.mp h)
    change ‖G x‖^2 - ‖x‖^2 ≤ ‖G z‖^2 - ‖z‖^2
    rw [hz', hy', sub_self]
    exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hle 2)
  have htan : 0 - z ∈ posTangentConeAt U z := by
    apply sub_mem_posTangentConeAt_of_openSegment_subset
    rintro x ⟨a,b,ha,hb,hab,rfl⟩
    right
    rw [mem_ball_zero_iff, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg ha.le, hz']
    linarith
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (((hd.hasFDerivAt.restrictScalars ℝ).norm_sq.sub
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt).hasFDerivWithinAt) htan
  change (2:ℕ) • inner ℝ (G z) ((0-z)*d) - (2:ℕ) • inner ℝ z (0-z) ≤ 0 at h
  rw [zero_sub, neg_mul, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
    hz', two_smul, two_smul] at h
  have hu := real_inner_le_norm (G z) (z*d)
  rw [hy', norm_mul, hz'] at hu
  linarith only [h,hu]

variable {q : ℂ} {F : ℂ → ℂ} {c : ℝ}
    (hq : q ∈ Y) (hc : 0 < c) (hc' : c < 1)
    (hf : ∀ z ∈ X, z ≠ q → AnalyticAt ℂ F z)
    (hb : ∀ z ∈ X, z ≠ q → ‖F z‖ < 1)
    (hy : ∀ z ∈ Y, z ≠ q → ‖F z‖ = c)
    {w : ℂ} (hw : ‖w‖ < 1)

include hq hc hc' hf hb hy hw

/-- **展开映射的边界 Julia 不等式**

设 $`q\in Y`，$`0<c<1`，$`F:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}`
各点附近复解析，$`|F|<1` 于 $`X\setminus\{q\}`，
$`|F|=c` 于 $`Y\setminus\{q\}`。若 $`w\in D`，$`|F(w)|<c`，
则对所有 $`z\in Y\setminus\{q\}` 有
$`1-|w|^2\le J_{F(w)/c}(F(z)/c)\cdot |F'(z)|\,|z-w|^2/c`。 -/
theorem developing_julia (hw' : ‖F w‖ < c) :
    ∀ z ∈ Y, z ≠ q →
      1 - ‖w‖^2 ≤ jac (F w / (c:ℂ)) (F z / (c:ℂ)) * (‖deriv F z‖/c) * dist z w^2 := by
  intro z hz hne
  let A := fun x ↦ F x / (c:ℂ)
  let G := mob (A w) ∘ A ∘ mob (-w)
  have hc₀ : ‖(c:ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hw₀ : ‖-w‖ < 1 := by rwa [norm_neg]
  have ha : ‖A w‖ < 1 := by
    unfold A
    rw [norm_div, hc₀, div_lt_one hc]
    exact hw'
  have hak : A z ∈ Y := by
    unfold A
    rw [mem_sphere_zero_iff_norm, norm_div, hc₀, hy z hz hne, div_self hc.ne']
  have hA (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) : DifferentiableAt ℂ A x ∧ A x ∈ X := by
    have he : x ≠ q := by
      rintro rfl
      exact (mem_ball.mp hx).ne (mem_sphere.mp hq)
    refine ⟨(hf x (ball_subset_closedBall hx) he).differentiableAt.div_const _, ?_⟩
    unfold A
    rw [mem_closedBall_zero_iff, norm_div, hc₀, div_le_one hc]
    exact developing_bound hq hc hc' hf hb hy _ (ball_subset_closedBall hx) he
  have hG : DifferentiableOn ℂ G (ball 0 1) := by
    intro x hx
    obtain ⟨hd,hX⟩ := hA _ (mob_D hw₀ hx)
    obtain ⟨_,h₁,_⟩ := mob_deriv hw₀ (ball_subset_closedBall hx)
    obtain ⟨_,h₂,_⟩ := mob_deriv ha hX
    exact (h₂.differentiableAt.comp x (hd.comp x h₁.differentiableAt)).differentiableWithinAt
  have hm : MapsTo G (ball 0 1) X :=
    fun _ hx ↦ mob_X ha (hA _ (mob_D hw₀ hx)).2
  have h₀ : G 0 = 0 := by simp [G,mob]
  have h₁ := mob_Y hw hz
  have h₂ := mob_inv hw (sphere_subset_closedBall hz)
  have h₃ : G (mob w z) ∈ Y := by
    simp only [G, Function.comp_apply, h₂]
    exact mob_Y ha hak
  obtain ⟨d,hd,hjd⟩ := mob_deriv hw₀ (sphere_subset_closedBall h₁)
  obtain ⟨e,he,hje⟩ := mob_deriv ha (sphere_subset_closedBall hak)
  have h₄ : HasDerivAt A (deriv F z / (c:ℂ)) (mob (-w) (mob w z)) := by
    rw [h₂]
    exact (hf z (sphere_subset_closedBall hz) hne).differentiableAt.hasDerivAt.div_const _
  have h₅ : HasDerivAt (mob (A w)) e ((A ∘ mob (-w)) (mob w z)) := by
    rwa [Function.comp_apply, h₂]
  have h := boundary_schwarz hG hm h₀ h₁ h₃ (h₅.comp _ (h₄.comp _ hd))
  rw [norm_mul, norm_mul, norm_div, hjd, hje, hc₀, ← mul_assoc] at h
  have hw'': 0 ≤ 1 - ‖w‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw.le)
  have h' := mul_le_mul_of_nonneg_right h hw''
  rwa [one_mul, mul_assoc _ (jac (-w) (mob w z)), jac_inverse_boundary hw hz] at h'

/-- **展开映射在圆周上的导数非零**

设 $`q\in Y`，$`0<c<1`，$`F:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}`
各点附近复解析，$`|F|<1` 于 $`X\setminus\{q\}`，$`|F|=c` 于 $`Y\setminus\{q\}`。
若 $`w\in D` 且 $`|F(w)|<c`，则对所有 $`z\in Y\setminus\{q\}` 有 $`F'(z)\ne0`。 -/
theorem developing_deriv_ne (hw' : ‖F w‖ < c) : ∀ z ∈ Y, z ≠ q → deriv F z ≠ 0 := by
  intro z hz hne he
  have h := developing_julia hq hc hc' hf hb hy hw hw' z hz hne
  rw [he, norm_zero, zero_div, mul_zero, zero_mul] at h
  exact (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw).not_ge h

/-- **展开映射在圆周上的定量导数下界**

设 $`q\in Y`，$`0<c<1`，$`F:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}`
各点附近复解析，$`|F|<1` 于 $`X\setminus\{q\}`，$`|F|=c` 于 $`Y\setminus\{q\}`。
若 $`w\in D` 且 $`|F(w)|\le c/2`，则对所有 $`z\in Y\setminus\{q\}` 有
$`(1-|w|)/8\le |z-w|^2\,|F'(z)|/c`。 -/
theorem developing_pick (hw' : ‖F w‖ ≤ c/2) :
    ∀ z ∈ Y, z ≠ q → (1-‖w‖)/8 ≤ dist z w ^ 2 * (‖deriv F z‖/c) := by
  intro z hz hne
  have h := developing_julia hq hc hc' hf hb hy hw (hw'.trans_lt (half_lt_self hc)) z hz hne
  let a := F w / (c:ℂ)
  let b := F z / (c:ℂ)
  have hc₀ : ‖(c:ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  have ha : ‖a‖ ≤ 1/2 := by
    rw [show a = F w / (c:ℂ) from rfl, norm_div, hc₀, div_le_iff₀ hc]
    linarith only [hw']
  have hb' : ‖b‖ = 1 := by
    unfold b
    rw [norm_div, hc₀, hy z hz hne, div_self hc.ne']
  have hd : 1/2 ≤ ‖1 - star a * b‖ := by
    have h₁ := norm_sub_norm_le (1:ℂ) (star a * b)
    rw [norm_one, norm_mul, norm_star, hb', mul_one] at h₁
    linarith only [ha,h₁]
  have hj : jac a b ≤ 4 := by
    rw [jac, div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hd))]
    nlinarith only [sq_nonneg ‖a‖,pow_le_pow_left₀ (by norm_num) hd 2]
  have hh := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hj (div_nonneg (norm_nonneg _) hc.le)) (sq_nonneg _))
  have h₁ : ‖w‖ ^ 2 ≤ ‖w‖ := pow_le_of_le_one (norm_nonneg _) hw.le (by decide)
  linarith only [hh,h₁,hw]

end GeometricAnalysis.NegativeLiouville
end
