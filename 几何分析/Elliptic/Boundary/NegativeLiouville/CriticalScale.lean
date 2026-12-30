module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Selection
public import «几何分析».Elliptic.Boundary.NegativeLiouville.CutoffEnergy
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Coefficients

set_option doc.verso true

/-!
# 临界点附近的尺度选择
-/

public noncomputable section
open Metric Filter MeasureTheory Set Real
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **临界边界点附近的曲率比较**

若圆盘解列的系数分别在闭盘及圆周上 $`C^1` 收敛到 $`K<0,h>0`，
$`p\in S_0`，$`t>0`，则存在 $`a\ge0` 及 $`0<\delta\le1/2`，使对充分大的
$`n`，在 $`X\cap B_\delta(p)` 上有 $`a^2-t^2\le|K_n|`，在
$`Y\cap B_\delta(p)` 上有 $`h_n\le a`。 -/
theorem critical_coefficients {s : ℕ → Solution} {K h : Scalar} {p : ℂ}
    (cv : Converges s K h) (hp : p ∈ S₀ s K h) {t : ℝ} (ht : 0 < t) :
    ∃ a δ : ℝ, 0 ≤ a ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ᶠ n in atTop,
      (∀ x ∈ X, dist x p < δ → a ^ 2 - t ^ 2 ≤ |(s n).K x|) ∧
      (∀ x ∈ Y, dist x p < δ → (s n).h x ≤ a) := by
  have hY := hp.2.1
  have hX := sphere_subset_closedBall hY
  have hK := cv.neg p hX
  have he : h p = √|K p| :=
    (div_eq_one_iff_eq (sqrt_pos.mpr (abs_pos.mpr hK.ne)).ne').mp hp.2.2
  let a := √(|K p| + t ^ 2 / 2)
  have ha : h p < a := he.trans_lt (sqrt_lt_sqrt (abs_nonneg _)
    (lt_add_of_pos_right _ (by positivity)))
  have ha' : a ^ 2 = |K p| + t ^ 2 / 2 := sq_sqrt (by positivity)
  have hε : 0 < (a - h p) / 2 := half_pos (sub_pos.mpr ha)
  obtain ⟨r,hr,hkr⟩ := Metric.continuousWithinAt_iff.mp (cv.regK.continuousOn p hX)
    (t ^ 2 / 4) (by positivity)
  obtain ⟨d,hd,hhd⟩ := Metric.continuousWithinAt_iff.mp (cv.conth p hY) _ hε
  refine ⟨a, min (1 / 2) (min r d), sqrt_nonneg _, by positivity, min_le_left _ _, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp cv.K0 (t ^ 2 / 4) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp cv.h0 _ hε] with n hKn hhn
  constructor
  · intro x hx hx'
    have h1 := hkr hx (lt_min_iff.mp (lt_min_iff.mp hx').2).1
    have h2 := hKn x hx
    rw [Real.dist_eq, abs_lt] at h1 h2
    rw [abs_of_neg hK] at ha'
    exact le_trans (by linarith) (neg_le_abs ((s n).K x))
  · intro x hx hx'
    have h1 := hhd hx (lt_min_iff.mp (lt_min_iff.mp hx').2).2
    have h2 := hhn x hx
    rw [Real.dist_eq, abs_lt] at h1 h2
    linarith

/-- **临界点的峰值尺度与小误差截断**

设圆盘弱解列的系数分别在闭盘及圆周上 $`C^1` 收敛到 $`K<0,h>0`，
$`p\in S_0`。任给 $`t>0`，对所有充分大的 $`n`，存在 $`y\in X`，
$`0<\ell=e^{-u_n(y)/2}<1/4`，实数 $`a\ge0,G` 及测试函数 $`\eta`，
满足 $`\ell(a+1),\ell G\le t^2`，在 $`X\cap\overline B_\ell(y)` 上有
$`u_n\le u_n(y)+2`。在 $`X` 上有 $`0\le\eta\le1,\ |\nabla\eta|\le G`，
且 $`\eta=1` 于 $`X\cap B_\ell(y)`。在 $`X\cap\{\eta\ne0\}` 上有
$`|x-p|\le1/2,\ e^{u_n/2}\le e/\ell,\ |K_n|\ge a^2-t^2`，
在 $`Y\cap\{\eta\ne0\}` 上有 $`h_n\le a`，并且
$`\ell\int_D e^{u_n/2}|\nabla\eta|^2\le t^2(\int_D e^{u_n}+1)`。 -/
theorem critical_scale {s : ℕ → Solution} {K h : Scalar} {p : ℂ}
    (cv : Converges s K h) (hp : p ∈ S₀ s K h) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, ∃ (y : ℂ) (l a G : ℝ) (η : Scalar),
      y ∈ X ∧ l = exp (-(s n).u y / 2) ∧ 0 < l ∧ l < 1/4 ∧ 0 ≤ a ∧
      l * (a+1) ≤ t^2 ∧ l * G ≤ t^2 ∧
      (∀ x ∈ X, dist x y ≤ l → (s n).u x ≤ (s n).u y + 2) ∧ Test η ∧
      (∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1 ∧ (dist x y < l → η x = 1) ∧ ‖∇ η x‖ ≤ G) ∧
      (∀ x ∈ X, η x ≠ 0 → dist x p ≤ 1/2 ∧ exp ((s n).u x / 2) ≤ exp 1 / l ∧
        a ^ 2 - t^2 ≤ |(s n).K x|) ∧
      (∀ x ∈ Y, η x ≠ 0 → (s n).h x ≤ a) ∧
      l * (∫ x, exp ((s n).u x / 2) * ‖∇ η x‖ ^ 2 ∂area) ≤ t^2 * ((s n).volumeOn X + 1) := by
  obtain ⟨a,δ,ha,hδ,hsmall,hcoeff⟩ := critical_coefficients cv hp ht
  obtain ⟨C,hC,hcut⟩ := cutoff_energy
  obtain ⟨y,r,hy,hyp,_,hl,hr,_,hpeak⟩ := select_peak hp.1
  let R := max 1 (C / t ^ 2)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hRC : C / R ≤ t ^ 2 :=
    (div_le_iff₀ hR).mpr ((div_le_iff₀ (sq_pos_of_pos ht)).mp
      (show C / t ^ 2 ≤ R from le_max_right _ _) |>.trans_eq (mul_comm _ _))
  have hnear := (hl.const_mul (2 * R)).add (tendsto_iff_dist_tendsto_zero.mp hyp)
  filter_upwards [hcoeff,hpeak,hr.eventually (eventually_ge_atTop (2 * R)),
    hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4)),
    (hl.mul_const (a + 1)).eventually_le_const (by simpa using sq_pos_of_pos ht :
      0 * (a+1) < t^2),
    hnear.eventually (gt_mem_nhds (by simpa using hδ : 2 * R * 0 + 0 < δ))]
    with n hn hmax hrn hsize hla hdist
  let l := exp (-(s n).u (y n) / 2)
  have hpos : 0 < l := exp_pos _
  have hle : l ≤ R * l := le_mul_of_one_le_left hpos.le hR1
  have hd : 0 < R * l := mul_pos hR hpos
  have hg : l * (C / (R * l)) ≤ t ^ 2 := by
    rw [show l * (C / (R * l)) = C / R by field_simp]
    exact hRC
  obtain ⟨η,hη,hval,henergy⟩ := hcut (s n) (y n) (R * l) hd
  have hupper (x : ℂ) (hx : x ∈ X) (hxy : dist x (y n) ≤ 2 * (R * l)) :
      (s n).u x ≤ (s n).u (y n) + 2 := by
    rw [← mul_assoc] at hxy
    exact hmax x hx (hxy.trans (mul_le_mul_of_nonneg_right hrn hpos.le))
  have hloc (x : ℂ) (hx : x ∈ X) (hz : η x ≠ 0) :
      dist x (y n) < 2 * (R * l) ∧ dist x p < δ := by
    have hb := lt_of_not_ge (fun h ↦ hz ((hval x hx).2.2.2.1 h))
    refine ⟨hb, (dist_triangle x (y n) p).trans_lt ?_⟩
    rw [← mul_assoc] at hb
    exact (add_lt_add_left hb _).trans hdist
  refine ⟨y n,l,a,C / (R * l),η,hy n,rfl,hpos,hsize,ha,hla,hg,?_,hη,?_,?_,?_,?_⟩
  · exact fun x hx hxy ↦ hupper x hx (hxy.trans (hle.trans (by linarith)))
  · intro x hx
    obtain ⟨h0,h1,h2,_,h3⟩ := hval x hx
    exact ⟨h0,h1,fun h ↦ h2 (h.le.trans hle),h3⟩
  · intro x hx hz
    obtain ⟨hxy,hxp⟩ := hloc x hx hz
    refine ⟨hxp.le.trans hsmall,?_,hn.1 x hx hxp⟩
    rw [le_div_iff₀ hpos]
    unfold l
    rw [← exp_add, exp_le_exp]
    linarith only [hupper x hx hxy.le]
  · exact fun x hx hz ↦ hn.2 x hx (hloc x (sphere_subset_closedBall hx) hz).2
  · refine (mul_le_mul_of_nonneg_left henergy hpos.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg (add_nonneg
      (integral_nonneg fun _ ↦ (exp_pos _).le) zero_le_one)

end GeometricAnalysis.NegativeLiouville
end
