module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Diagonal
public import «几何分析».Elliptic.Boundary.NegativeLiouville.LocalRegularityReflection
public import TauCeti.Analysis.PDE.Harnack.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option doc.verso true

/-!
# 利用反演偶延拓与 Harnack 不等式控制放大序列
-/

public noncomputable section
open Filter InnerProductSpace Metric Real Set EuclideanGeometry
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

/-- **非负调和函数的局部振幅**　
设 $`U\subset\mathbb C`，$`G:\mathbb C\to\mathbb R` 在 $`U` 各点附近调和，
且在 $`U` 非负。若 $`x,z\in\mathbb C`，$`0<R`，$`B_{2R}(x)\subset U`，
$`d=|z-x|<R`，则 $`|G(z)-G(x)|\le ((R/(R-d))^2-1)G(x)`。 -/
theorem harnack_oscillation {U : Set ℂ} {G : Scalar} {x z : ℂ} {R : ℝ}
    (hg : HarmonicOnNhd G U) (h₀ : ∀ w ∈ U, 0 ≤ G w)
    (hR : 0 < R) (hU : ball x (2 * R) ⊆ U) (hd : dist z x < R) :
    dist (G z) (G x) ≤ ((R / (R - dist z x))^2 - 1) * G x := by
  have hx : closedBall x R ⊆ U :=
    (closedBall_subset_ball (show R < 2 * R by linarith)).trans hU
  have hz : closedBall z R ⊆ U :=
    (closedBall_subset_ball' (show R + dist z x < 2 * R by linarith)).trans hU
  have h₁ := (hg.mono hx).le_div_pow_mul_of_nonneg
    (fun w hw ↦ h₀ w (hx (ball_subset_closedBall hw))) (sub_pos.mpr hd)
    (show R - dist z x + dist z x ≤ R by linarith)
  have h₂ := (hg.mono hz).le_div_pow_mul_of_nonneg
    (fun w hw ↦ h₀ w (hz (ball_subset_closedBall hw))) (sub_pos.mpr hd)
    (show R - dist z x + dist x z ≤ R by rw [dist_comm x z]; linarith)
  rw [Complex.finrank_real_complex] at h₁ h₂
  have hq : 0 ≤ (R / (R - dist z x))^2 - 1 :=
    sub_nonneg.mpr (one_le_pow₀ ((one_le_div (sub_pos.mpr hd)).mpr
      (sub_le_self _ dist_nonneg)))
  rw [Real.dist_eq, abs_le]
  refine ⟨?_,by linarith only [h₁]⟩
  rcases le_total (G z) (G x) with h|h
  · linarith only [h₂,mul_le_mul_of_nonneg_left h hq]
  linarith only [h,mul_nonneg hq (h₀ x (hx (mem_closedBall_self hR.le)))]

/-- **反演后的去点距离下界**　
设 $`q\in Y`，$`r>0`，$`|z|<2`，$`2r<|z-q|`。令
$`\iota(z)=z`（$`|z|\le1`）或 $`1/\bar z`（$`|z|>1`）。
则 $`\iota(z)\in X` 且 $`r<|\iota(z)-q|`。 -/
theorem reflected_distance {q z : ℂ} {r : ℝ} (hq : q ∈ Y) (hr : 0 < r)
    (hz : ‖z‖ < 2) (hd : 2*r < dist z q) :
    foldDisk z ∈ X ∧ r < dist (foldDisk z) q := by
  refine ⟨foldDisk_spec.2.1 _,?_⟩
  rw [foldDisk]
  split_ifs with h
  · linarith
  have hz' : z ≠ 0 := dist_pos.mp (by linarith : 0 < dist z 0)
  have hq' : q ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hq).trans_ne one_ne_zero)
  have he := dist_inversion_mul_dist_center_eq (R := 1) hz' hq'
  rw [inversion_of_mem_sphere hq,mem_sphere.mp hq,dist_zero_right,mul_one] at he
  by_contra! hle
  linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg z),mul_lt_mul_of_pos_left hz hr]

/-- **去点闭盘中两点的凸邻域**　
若 $`p\in Y`，$`x\in X\setminus\{-p\}`，则存在 $`0<r<1` 及同时包含
$`p,x` 的开凸集 $`U\subset\{z\in\mathbb C:|z|<2,\ |z+p|>2r\}`。 -/
theorem peak_neighborhood {p x : ℂ} (hp : p ∈ Y) (hx : x ∈ X) (hne : x ≠ -p) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ U : Set ℂ, IsOpen U ∧ Convex ℝ U ∧ p ∈ U ∧ x ∈ U ∧
      ∀ z ∈ U, ‖z‖ < 2 ∧ 2*r < dist z (-p) := by
  have hp' := mem_sphere_zero_iff_norm.mp hp
  have hx' := mem_closedBall_zero_iff.mp hx
  have hd : dist x p < 2 := by
    rw [dist_eq_norm]
    have h₁ := sq_pos_of_pos (dist_pos.mpr hne)
    rw [dist_eq_norm,sub_neg_eq_add] at h₁
    nlinarith only [h₁, parallelogram_law_with_norm ℝ x p,
      pow_le_pow_left₀ (norm_nonneg _) hx' 2,congrArg (fun a : ℝ ↦ a^2) hp']
  have hpq : dist p (-p) = 2 := by
    rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ p,norm_smul,hp']
    norm_num
  let r := (2 - dist x p) / 4
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith [dist_nonneg (x := x) (y := p)]
  refine ⟨r,hr,hr',ball 0 2 ∩ ball p (2-2*r),isOpen_ball.inter isOpen_ball,
    (convex_ball _ _).inter (convex_ball _ _),?_,?_,?_⟩
  · exact ⟨mem_ball_zero_iff.mpr (by linarith),mem_ball_self (by linarith)⟩
  · exact ⟨mem_ball_zero_iff.mpr (by linarith),mem_ball.mpr (by unfold r; linarith)⟩
  · intro z hz
    exact ⟨mem_ball_zero_iff.mp hz.1, by
      linarith [mem_ball.mp hz.2,dist_triangle_left p (-p) z,dist_comm z p]⟩

/-- **去点区域上带调和反演余项的势分解**　
设 $`u_n:\mathbb C\to\mathbb R`，$`q\in\mathbb C`。对每个 $`0<r<1`，存在
$`C>0`，使充分大的 $`n` 均有实函数 $`P_n:\mathbb C\to\mathbb R` 满足
$`|P_n(x)|\le C` 及 $`|P_n(x)-P_n(y)|\le C\sqrt{|x-y|}`（$`x,y\in X`）。
令 $`\iota(z)=z`（$`|z|\le1`）或 $`1/\bar z`（$`|z|>1`），则
$`(u_n-P_n)\circ\iota` 在 $`\{|z|<2,\ |z-q|>2r\}` 上调和。 -/
@[expose] def ReflectedPotential (u : ℕ → Scalar) (q : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    ∃ P : Scalar, (∀ x ∈ X, |P x| ≤ C) ∧
      (∀ x ∈ X, ∀ y ∈ X, dist (P x) (P y) ≤ C * √(dist x y)) ∧
      HarmonicOnNhd ((u n - P) ∘ foldDisk)
        {z : ℂ | ‖z‖ < 2 ∧ 2*r < dist z q}

/-- **反演与峰值下界给出去点区域的渐近等度连续性**　
设 $`p\in\mathbb C`，$`u_n:\mathbb C\to\mathbb R` 在去掉 $`-p` 的区域上有上述
带调和反演余项的势分解。若每个 $`r>0` 均有常数 $`M_r\in\mathbb R` 使充分大的
$`n` 在 $`X\setminus B_r(-p)` 上满足 $`u_n\le M_r`，且有 $`y_n\in Y`，
$`y_n\to p` 及 $`A\in\mathbb R` 使充分大的 $`n` 满足 $`u_n(y_n)\ge-A`，
则 $`u_n` 在 $`X\setminus\{-p\}` 上渐近等度连续。 -/
theorem ReflectedPotential.equicontinuousOff {u : ℕ → Scalar} {p : ℂ} {y : ℕ → ℂ}
    (hu : ReflectedPotential u (-p))
    (hb : ∀ r : ℝ, 0 < r → ∃ M : ℝ, ∀ᶠ n in atTop, ∀ z ∈ X,
      r ≤ dist z (-p) → u n z ≤ M)
    (hy : ∀ n, y n ∈ Y) (ht : Tendsto y atTop (𝓝 p))
    (hl : ∃ A : ℝ, ∀ᶠ n in atTop, -A ≤ u n (y n)) : EquicontinuousOff u (-p) := by
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto ht (Eventually.of_forall hy)
  have hq : -p ∈ Y := mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp hp))
  intro x hx hne ε hε
  obtain ⟨r,hr,hr',U,hU,hconv,hpU,hxU,hs⟩ := peak_neighborhood hp hx hne
  obtain ⟨A,hA⟩ := hl
  obtain ⟨M,hM⟩ := hb r hr
  obtain ⟨C,hC,hP⟩ := hu r hr hr'
  obtain ⟨d,hd,hdU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hpU)
  let K := insert x (closedBall p d)
  have hK : IsCompact K := (isCompact_closedBall _ _).insert _
  have hKU : K ⊆ U := insert_subset hxU hdU
  obtain ⟨D,hD,hhar⟩ := hK.harnack_inequality hU hconv.isPreconnected hKU
  let B := D * (M + C + A + C)
  obtain ⟨ρ,hρ,hρU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let R := ρ / 2
  have hR : 0 < R := half_pos hρ
  have hRU : ball x (2*R) ⊆ U := by rwa [show 2*R = ρ by unfold R; ring]
  let ω (t : ℝ) := C * √t + ((R / (R-t))^2 - 1) * B
  have hω : ContinuousAt ω 0 := by
    unfold ω
    fun_prop (disch := linarith)
  have hω₀ : ω 0 = 0 := by simp [ω,div_self hR.ne']
  obtain ⟨δ,hδ,hωδ⟩ := Metric.eventually_nhds_iff.mp
    (hω.tendsto.eventually_lt_const (hω₀.trans_lt hε))
  refine ⟨min δ R,lt_min hδ hR,?_⟩
  filter_upwards [hA,hM,hP,Metric.tendsto_nhds.mp ht d hd] with n hn hm h₁ hyn
  obtain ⟨P,hp₀,hp₁,hH⟩ := h₁
  let G (z : ℂ) := M + C - (u n - P) (foldDisk z)
  have hG : HarmonicOnNhd G U := (harmonicOnNhd_const (M+C)).sub
    (hH.mono (fun z hz ↦ hs z hz))
  have hG₀ : ∀ z ∈ U, 0 ≤ G z := by
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := hs z hz
    obtain ⟨hw,hw'⟩ := reflected_distance hq hr hz₁ hz₂
    unfold G
    rw [Pi.sub_apply]
    linarith only [hm _ hw hw'.le,(abs_le.mp (hp₀ _ hw)).1]
  have he (z : ℂ) (hz : z ∈ X) : G z = M + C - (u n z - P z) := by
    simp only [G,(foldDisk_spec.2.2 z hz).1,Pi.sub_apply]
  have hbG : G x ≤ B := by
    have hy' := sphere_subset_closedBall (hy n)
    apply (hhar G hG hG₀ x (mem_insert _ _) (y n)
      (mem_insert_of_mem x (mem_closedBall.mpr hyn.le))).trans
    apply mul_le_mul_of_nonneg_left _ hD
    rw [he _ hy']
    linarith only [hn,(abs_le.mp (hp₀ _ hy')).2]
  intro z hz hzx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hzx
  have hdist := harnack_oscillation hG hG₀ hR hRU h₂
  have hh : 0 ≤ (R / (R - dist z x))^2 - 1 :=
    sub_nonneg.mpr (one_le_pow₀ ((one_le_div (sub_pos.mpr h₂)).mpr
      (sub_le_self _ dist_nonneg)))
  have hg := hdist.trans (mul_le_mul_of_nonneg_left hbG hh)
  have hmod : ω (dist z x) < ε := hωδ (by simpa using h₁)
  refine lt_of_le_of_lt ?_ hmod
  unfold ω
  refine le_trans ?_ (add_le_add (hp₁ z hz x hx) hg)
  rw [he z hz,he x hx,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  have h := abs_sub (P z - P x) ((M+C-(u n z - P z))-(M+C-(u n x-P x)))
  convert h using 2
  ring

/-- **边界峰放大后的渐近等度连续性**　
设 $`y_n` 是圆盘解列 $`s_n` 趋于 $`p` 的边界近似极大点，令
$`a_n=-(1-\ell_n)y_n`，$`\ell_n=e^{-u_n(y_n)/2}`。若 $`u_n^{a_n}` 在去掉
$`-p` 的区域上有上述带调和反演余项的势分解，则 $`u_n^{a_n}` 在
$`X\setminus\{-p\}` 上渐近等度连续。 -/
theorem BoundaryPeak.equicontinuousOff_of_potential {s : ℕ → Solution} {p : ℂ} {y : ℕ → ℂ}
    (hy : BoundaryPeak s p y)
    (hu : ReflectedPotential (fun n ↦ pulled (s n) (peakParam s y n)) (-p)) :
    EquicontinuousOff (fun n ↦ pulled (s n) (peakParam s y n)) (-p) := by
  refine hu.equicontinuousOff ?_ hy.1 hy.2.1 ?_
  · intro r hr
    exact ⟨_,(hy.map_bound hr).mono fun n hn z hz hd ↦ (hn.2 z hz hd).2⟩
  · exact ⟨2 * log 2 + 1,hy.pulled_at_peak.eventually_const_le (by linarith)⟩

end GeometricAnalysis.NegativeLiouville
end
