module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakRegularity

set_option doc.verso true

/-!
# 去点闭盘紧集上的统一双侧界和 Hölder 界
-/

public noncomputable section
open Real Filter Metric Set InnerProductSpace
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

/-- **单点有界传播到去点紧集**　设 $`q\in Y`，实函数列 $`u_n` 在
$`X\setminus\{q\}` 上渐近等度连续。若在某个 $`p\in X\setminus\{q\}` 有
$`|u_n(p)|\le B` 对充分大的 $`n` 成立，则对任意紧集
$`K\subseteq X\setminus\{q\}`，存在 $`M>0` 使充分大的 $`n`
在 $`K` 上满足 $`|u_n|\le M`。 -/
theorem EquicontinuousOff.bounded_compact {u : ℕ → Scalar} {p q : ℂ}
    (he : EquicontinuousOff u q) (hq : q ∈ Y) (hp : p ∈ X) (hpq : p ≠ q)
    (hb : ∃ B : ℝ, ∀ᶠ n in atTop, |u n p| ≤ B)
    {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ X \ {q}) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ x ∈ K, |u n x| ≤ M := by
  refine hK.induction_on (p := fun W ↦ ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in atTop, ∀ x ∈ W, |u n x| ≤ M) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ hx ↦ hx.elim⟩
  · rintro A B h ⟨M,hM,hu⟩
    exact ⟨M,hM,hu.mono fun _ hn x hx ↦ hn x (h hx)⟩
  · rintro A B ⟨M,hM,h₁⟩ ⟨N,hN,h₂⟩
    refine ⟨max M N,lt_max_of_lt_left hM,?_⟩
    filter_upwards [h₁,h₂] with n hm hn
    exact fun x hx ↦ hx.elim (fun h ↦ (hm x h).trans (le_max_left _ _))
      (fun h ↦ (hn x h).trans (le_max_right _ _))
  intro x hx
  have hx' := hs hx
  obtain ⟨B,hB⟩ := he.bounded_of_anchor hq hp hpq hb x hx'.1 hx'.2
  obtain ⟨δ,hδ,h⟩ := he x hx'.1 hx'.2 1 one_pos
  refine ⟨K ∩ ball x δ,inter_mem_nhdsWithin K (ball_mem_nhds _ hδ),1+|B|,by positivity,?_⟩
  filter_upwards [h,hB] with n hn hb'
  intro z hz
  have hd := hn z (hs hz.1).1 (mem_ball.mp hz.2)
  simpa only [Real.dist_eq,sub_zero] using
    (dist_triangle (u n z) (u n x) 0).trans
      (add_le_add hd.le (show dist (u n x) 0 ≤ |B| by simpa using hb'.trans (le_abs_self _)))

/-- **近距离的 Harnack 比值**　若 $`r>0,0\le t<r/2`，
则 $`(r/(r-t))^2-1\le(8/r)t`。 -/
theorem harnack_ratio_upper {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ht' : t < r/2) :
    (r/(r-t))^2-1 ≤ (8/r)*t := by
  have h : 0 < r-t := by linarith
  have h₁ : (r/(r-t))^2-1 = ((2*r - t) * t)/(r-t)^2 := by field_simp; ring
  rw [h₁,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*r)*t := mul_le_mul_of_nonneg_right (by linarith) ht
    _ = 8/r*t * (r/2)^2 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)

/-- **边界峰拉回解的局部一致双侧界和二分之一阶 Hölder 估计**

设圆盘弱解列 $`s_n` 的系数分别在闭盘和圆周 $`C^1` 收敛到 $`K<0,h>0`，
$`y_n` 是趋于 $`p` 的边界近似极大点。令 $`a_n=-(1-e^{-u_n(y_n)/2})y_n`，
$`v_n=u_n^{a_n}`。则对每个 $`d>0`，存在 $`L>0` 使充分大的 $`n` 满足
$`|v_n(x)|\le L,\ |v_n(z)-v_n(x)|\le L\sqrt{|z-x|}`，
其中 $`x,z\in X\setminus B_d(-p)` 任意。 -/
theorem BoundaryPeak.local_holder {s : ℕ → Solution} {p : ℂ} {y : ℕ → ℂ} {K h : Scalar}
    (hy : BoundaryPeak s p y) (cv : Converges s K h) {d : ℝ} (hd : 0 < d) :
    let u := fun n ↦ pulled (s n) (peakParam s y n)
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop,
      (∀ x ∈ X \ ball (-p) d, |u n x| ≤ L) ∧
      ∀ x ∈ X \ ball (-p) d, ∀ z ∈ X \ ball (-p) d, dist (u n z) (u n x) ≤ L * √(dist z x) := by
  intro u
  let q := -p
  have hu := hy.reflectedPotential cv
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hy.2.1 (Eventually.of_forall hy.1)
  have hpq : p ≠ q := CharZero.eq_neg_self_iff.not.mpr
    (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hp).trans_ne one_ne_zero))
  have hq : q ∈ Y := mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp hp))
  have he := hy.equicontinuousOff_of_potential hu
  have hb : ∃ B : ℝ, ∀ᶠ n in atTop, |u n p| ≤ B :=
    ⟨_,(hy.pulled_at_center he).abs.eventually_le_const (lt_add_one _)⟩
  let r := min (d/4) (1/4)
  have hr : 0 < r := by unfold r; positivity
  have hdr : r ≤ d/4 := min_le_left _ _
  have hr' : r ≤ 1/4 := min_le_right _ _
  obtain ⟨M,hM,habs⟩ := he.bounded_compact hq (sphere_subset_closedBall hp) hpq hb
    (K := X \ ball q r) ((isCompact_closedBall _ _).diff isOpen_ball)
    (sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_ball_self hr)))
  obtain ⟨C,hC,hpot⟩ := hu r hr (by linarith)
  let A := C + 8/r * (2*(M+C))
  let B := (M+M) / √(r/2)
  let L := max M (max A B)
  have hA : A ≤ L := le_max_of_le_right (le_max_left _ _)
  have hB : B ≤ L := le_max_of_le_right (le_max_right _ _)
  have hML : M ≤ L := le_max_left _ _
  have hsub : X \ ball q d ⊆ X \ ball q r :=
    sdiff_subset_sdiff_right (ball_subset_ball (by linarith))
  refine ⟨L,hM.trans_le hML,?_⟩
  filter_upwards [habs,hpot] with n hn hv
  change ∀ x ∈ X \ ball q r, |u n x| ≤ M at hn
  obtain ⟨P,hP,hPh,hH⟩ := hv
  refine ⟨fun x hx ↦ (hn x (hsub hx)).trans hML,?_⟩
  intro x hx z hz
  rcases lt_or_ge (dist z x) (r/2) with ht | ht
  · let U := {w : ℂ | ‖w‖ < 2 ∧ 2*r < dist w q}
    let G : Scalar := (fun _ ↦ M+C) - ((u n - P) ∘ foldDisk)
    have hg : HarmonicOnNhd G U := (harmonicOnNhd_const (M+C)).sub hH
    have hgn (w : ℂ) (hw : w ∈ U) : 0 ≤ G w := by
      obtain ⟨hw₁,hw₂⟩ := reflected_distance hq hr hw.1 hw.2
      have hw' := hn _ ⟨hw₁,fun h ↦ hw₂.not_ge (mem_ball.mp h).le⟩
      change 0 ≤ M + C - (u n (foldDisk w) - P (foldDisk w))
      linarith only [(abs_le.mp hw').2,(abs_le.mp (hP _ hw₁)).1]
    have hU : ball x (2*r) ⊆ U := by
      intro w hw
      have hxq : d ≤ dist x q := le_of_not_gt (fun h ↦ hx.2 (mem_ball.mpr h))
      have hw' := mem_ball.mp hw
      refine ⟨?_,?_⟩
      · rw [← dist_zero_right]
        linarith [dist_triangle w x 0, mem_closedBall.mp hx.1]
      linarith [dist_triangle x w q,dist_comm x w]
    have hval (w : ℂ) (hw : w ∈ X) : G w = M + C - (u n w - P w) := by
      simp only [G,Pi.sub_apply,Function.comp_apply,(foldDisk_spec.2.2 w hw).1]
    have hG : G x ≤ 2*(M+C) := by
      rw [hval _ hx.1]
      linarith only [(abs_le.mp (hn _ (hsub hx))).1,(abs_le.mp (hP _ hx.1)).2]
    have hos := harnack_oscillation hg hgn hr hU (ht.trans (half_lt_self hr))
    have hdt : dist z x ≤ √(dist z x) :=
      le_sqrt_of_sq_le (by nlinarith [dist_nonneg (x := z) (y := x)])
    have hg' : dist (G z) (G x) ≤ 8/r * (2*(M+C)) * √(dist z x) := by
      refine hos.trans ?_
      rw [mul_right_comm (8/r) (2*(M+C))]
      refine mul_le_mul ?_ hG (hgn _ (hU (mem_ball_self (by positivity)))) (by positivity)
      exact (harnack_ratio_upper hr dist_nonneg ht).trans
        (mul_le_mul_of_nonneg_left hdt (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hA (by positivity))
    unfold A
    rw [add_mul]
    refine le_trans ?_ (add_le_add (hPh z hz.1 x hx.1) hg')
    rw [hval _ hz.1,hval _ hx.1, Real.dist_eq,Real.dist_eq,Real.dist_eq]
    convert abs_sub (P z - P x) ((M+C-(u n z-P z))-(M+C-(u n x-P x))) using 2
    ring
  rw [Real.dist_eq]
  refine (abs_sub _ _).trans ((add_le_add (hn z (hsub hz)) (hn x (hsub hx))).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (by positivity))
  exact ((div_le_iff₀ (show 0 < √(r/2) by positivity)).mp
    (le_refl B)).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht) (by unfold B; positivity))

end GeometricAnalysis.NegativeLiouville
end
