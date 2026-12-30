module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.DiskSingleton
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakRegularity
import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.CoefficientExtension
import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option doc.verso true

/-!
# 超临界峰拉回后的全盘上界
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h v : Scalar} {y : ℕ → ℂ} {p : ℂ}

/-- **圆盘自同构拉回为原弱解**　若 $`s=(K,h,u)` 为标量弱解，
且 $`|a|<1`，则存在系数
$`K\circ m_a,h\circ m_a` 且解函数为 $`u\circ m_a+2\log J_a` 的标量弱解。 -/
theorem pulled_solution (u : Solution) {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ w : Solution, w.K = u.K ∘ mob a ∧ w.h = u.h ∘ mob a ∧ w.u = pulled u a := by
  obtain ⟨H,hH,hh⟩ := extend_circle_c1 u.regh
  have hm : ContDiffOn ℝ 1 (mob a) X :=
    fun z hz ↦ ((mob_reg ha z hz).of_le (by decide)).contDiffWithinAt
  have ht := hH.mob_comp ha
  have he : EqOn (u.h ∘ mob a) (H ∘ mob a) Y := fun z hz ↦ hh (mob_Y ha hz)
  have hr : ContDiffOn ℝ 1 (u.h ∘ mob a) Y :=
    (show ContDiffOn ℝ 1 (H ∘ mob a) Y from
      fun z hz ↦ (ht z (sphere_subset_closedBall hz)).contDiffWithinAt).congr he
  exact ⟨⟨_,_,_,u.regK.comp hm (fun _ hz ↦ mob_X ha hz),
    hr.comp_contDiff (contDiff_circleMap _ _) (circleMap_mem_sphere _ zero_le_one),
    pulled_reg u ha,fun _ hφ ↦ pulled_weak u ha hφ⟩,rfl,rfl,rfl⟩

/-- **小帽排除遗漏的高峰**　给定 $`q\in\mathbb C,b,M>0`，存在 $`\rho>0,L`。
若圆盘标量弱解满足 $`|K|\le M,0\le h\le M` 且
$`|u|\le b` 于 $`X\setminus B_\rho(q)`，则 $`u\le L` 于整个闭盘。 -/
theorem cap_sup (q : ℂ) {b M : ℝ} (hb : 0 < b) (hM : 0 < M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ ∀ u : Solution, (∀ x ∈ X, |u.K x| ≤ M) →
      (∀ x ∈ Y, 0 ≤ u.h x ∧ u.h x ≤ M) →
      (∀ x ∈ X, ρ ≤ dist x q → |u.u x| ≤ b) → ∀ z ∈ X, u.u z ≤ L := by
  obtain ⟨c,hc,hm⟩ := peak_mass hM
  obtain ⟨ρ,r,hρ,hr,hcap⟩ := cap_small_values q hb hM.le hc
  let δ := min r (1/4)
  have hd : 0 < δ := lt_min (hρ.trans hr) (by norm_num)
  refine ⟨ρ,max b (-2 * log δ),hρ,?_⟩
  intro u hk hh hu z hz
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨z,hz⟩ u.reg.cont
  refine (hmax hz).trans ?_
  by_contra! h
  have hdx : dist x q < ρ := lt_of_not_ge fun h' ↦ h.not_ge
    (((le_abs_self _).trans (hu x hx h')).trans (le_max_left _ _))
  let l := exp (-(u.u x)/2)
  have hl : l < δ := (lt_log_iff_exp_lt hd).mp (by linarith [le_max_right b (-2 * log δ)])
  have hsmall := hcap u.u u.reg (u.lowerWeak hk fun x hx ↦ (hh x hx).1) hu
  have hlarge := hm u x l hx rfl (hl.trans_le (min_le_right _ _))
    (fun x hx ↦ (hh x hx).2) (fun y hy _ ↦ (hmax hy).trans (by linarith))
  refine hsmall.not_ge (hlarge.trans ?_)
  refine setIntegral_mono_set (int_area u.reg.cont.rexp).restrict
    (Eventually.of_forall fun _ ↦ (exp_pos _).le) ?_
  filter_upwards [area_mem] with w hw
  intro hw'
  exact ⟨hw,mem_closedBall.mpr ((dist_triangle w x q).trans
    (by linarith [mem_ball.mp hw',hl.trans_le (min_le_left r (1/4))]))⟩

/-- **超临界峰的全盘归一化上界**　若标量弱解列的系数在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`，$`p\in S_1`，边界峰 $`y_n\to p` 对应的拉回
$`v_n` 在去点闭盘上有峰极限，
则存在 $`L\in\mathbb R` 使充分大的 $`n` 满足 $`\sup_X v_n\le L`。 -/
theorem PeakLimit.pulled_upper (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    (hp : p ∈ S₁ s K h) :
    ∃ L : ℝ, ∀ᶠ n in atTop, ∀ z ∈ X, pulled (s n) (peakParam s y n) z ≤ L := by
  obtain ⟨r,L,hr,hL⟩ := supercritical_local_bound cv hp
  have hk := cv.neg p hp.1.1
  obtain ⟨_,_,dev⟩ := hl.development hp.2.1 hk (by
    simpa using (lt_div_iff₀ (sqrt_pos.mpr (abs_pos.mpr hk.ne))).mp hp.2.2)
  have hlen := hl.length_of_local hr (C := L) (hL.mono fun _ h ↦ h.2)
  obtain ⟨b,hb⟩ := dev.bounded hlen.1
  obtain ⟨c,M,hc,hM,hcoe⟩ := cv.bounds
  obtain ⟨ρ,D,hρ,hD⟩ := cap_sup (-p) (b := |b|+1) (M := M+1) (by positivity) (by positivity)
  refine ⟨D,?_⟩
  filter_upwards [hcoe,hl.peak.map_bound hρ,
    Metric.tendstoUniformlyOn_iff.mp (hl.uniform ρ hρ) 1 zero_lt_one] with n hn hm hu
  obtain ⟨w,hw,hw',hwu⟩ := pulled_solution (s n) hm.1
  rw [← hwu]
  refine hD w ?_ ?_ ?_
  · rw [hw]
    exact fun _ hx ↦ (hn.1 _ (mob_X hm.1 hx)).2.trans (by linarith)
  · rw [hw']
    exact fun _ hx ↦ ⟨hc.le.trans (hn.2 _ (mob_Y hm.1 hx)).1,
      (hn.2 _ (mob_Y hm.1 hx)).2.trans (by linarith)⟩
  rw [hwu]
  intro x hx hx'
  have hu' := hu x ⟨hx, not_lt.mpr hx'⟩
  rw [Real.dist_eq,abs_lt] at hu'
  have hv := abs_le.mp (hb x hx (dist_pos.mp (hρ.trans_le hx')))
  rw [abs_le]
  constructor <;> linarith [le_abs_self b]

/-- **上有界拉回在任意去点区域的反演分解**　若弱解列的系数在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`，边界峰 $`y_n\to p` 的共形拉回 $`v_n` 最终在
$`X` 满足 $`v_n\le b`，则对任意 $`q\in Y,0<r<1`，存在一致有界且一致
$`1/2` 阶 Hölder 的势 $`P_n`，使充分大的 $`n` 的 $`v_n-P_n` 反演偶延拓
在 $`\{|z|<2,\ |z-q|>2r\}` 调和。 -/
theorem BoundaryPeak.reflected_at (hy : BoundaryPeak s p y) (cv : Converges s K h)
    {b : ℝ} (hu : ∀ᶠ n in atTop, ∀ z ∈ X, pulled (s n) (peakParam s y n) z ≤ b)
    {q : ℂ} (hq : q ∈ Y) :
    ReflectedPotential (fun n ↦ pulled (s n) (peakParam s y n)) q := by
  intro r hr _
  obtain ⟨c,M,hc,hM,hcoeff⟩ := cv.bounds
  let A := 2 * (M * exp b + M * exp (b/2) + 1)
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨C,hC,hP⟩ := local_potential hq hr hA
  refine ⟨C,hC,?_⟩
  filter_upwards [hy.map_bound hr,hcoeff,hu] with n hn hkn huv
  let a := peakParam s y n
  let v := pulled (s n) a
  let f := fun x ↦ -2 * density ((s n).K ∘ mob a) v x
  let g := fun x ↦ 2 * (lineDensity ((s n).h ∘ mob a) v x - 1)
  have hv : Test v := pulled_reg _ hn.1
  have hm : ContinuousOn (mob a) X :=
    fun z hz ↦ (mob_reg hn.1 z hz).continuousAt.continuousWithinAt
  have hK := (s n).regK.continuousOn.comp hm (fun _ hx ↦ mob_X hn.1 hx)
  have hh := (s n).conth.comp (hm.mono sphere_subset_closedBall) (fun _ hx ↦ mob_Y hn.1 hx)
  have hf : ContinuousOn f X := continuousOn_const.mul (hK.abs.mul hv.cont.rexp)
  have hg : ContinuousOn g Y := continuousOn_const.mul
    ((hh.mul (hv.trace.div_const 2).rexp).sub continuousOn_const)
  have hw (φ : Scalar) (hφ : Test φ) : (∫ x, inner ℝ (∇ v x) (∇ φ x) ∂area) =
      (∫ x, f x * φ x ∂area) + ∫ x, g x * φ x ∂ds := by
    unfold f g v a
    rw [pulled_weak _ hn.1 hφ]
    simp only [mul_assoc, integral_const_mul]
  have hfb (x : ℂ) (hx : x ∈ X) (_hd : r ≤ dist x q) : |f x| ≤ A := by
    have h₁ : |(s n).K (mob a x)| * exp (v x) ≤ M * exp b :=
      mul_le_mul (hkn.1 _ (mob_X hn.1 hx)).2
        (exp_le_exp.mpr (huv x hx)) (exp_pos _).le hM
    have h₂ : 0 ≤ M * exp (b/2) := by positivity
    change |-2 * (|(s n).K (mob a x)| * exp (v x))| ≤ A
    rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two, abs_of_nonneg (by positivity)]
    unfold A
    linarith only [h₁,h₂]
  have hgb (x : ℂ) (hx : x ∈ Y) (_hd : r ≤ dist x q) : |g x| ≤ A := by
    have hhn := hkn.2 _ (mob_Y hn.1 hx)
    have h₁ : (s n).h (mob a x) * exp (v x/2) ≤ M * exp (b/2) :=
      mul_le_mul hhn.2 (exp_le_exp.mpr
        (div_le_div_of_nonneg_right (huv _ (sphere_subset_closedBall hx)) zero_le_two))
        (exp_pos _).le hM
    have h₂ : 0 ≤ M * exp b := by positivity
    change |2 * ((s n).h (mob a x) * exp (v x/2) - 1)| ≤ A
    rw [abs_mul, abs_of_nonneg zero_le_two]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_two).trans ?_
    rw [abs_mul, abs_of_pos (hc.trans_le hhn.1), abs_of_pos (exp_pos _), abs_one]
    unfold A
    linarith only [h₁,h₂]
  obtain ⟨P,hcont,hb,hmod,hweak⟩ := hP v f g hv hf hg hw hfb hgb
  have hH := reflect_harmonic (H := v - P) (hv.cont.sub hcont) hweak
  exact ⟨P, hb, hmod, hH.mono fun _ hz ↦ (reflected_distance hq hr hz.1 hz.2).2⟩

/-- **遗漏点的连续极限**　若标量弱解列的系数在闭盘和圆周 $`C^1` 收敛到
$`K<0,h>0`，边界峰 $`y_n\to p` 的拉回 $`v_n` 有去点峰极限且最终在
$`X` 上满足 $`v_n\le b`，则存在实数 $`A`，使每列
$`z_n\to-p` 且最终属于 $`X` 的点均满足 $`v_n(z_n)\to A`。 -/
theorem PeakLimit.at_missing (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    {b : ℝ} (hu : ∀ᶠ n in atTop, ∀ z ∈ X, pulled (s n) (peakParam s y n) z ≤ b) :
    ∃ A : ℝ, ∀ z : ℕ → ℂ, (∀ᶠ n in atTop, z n ∈ X) → Tendsto z atTop (𝓝 (-p)) →
      Tendsto (fun n ↦ pulled (s n) (peakParam s y n) (z n)) atTop (𝓝 A) := by
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hl.peak.2.1 (Eventually.of_forall hl.peak.1)
  have hp' := mem_sphere_zero_iff_norm.mp hp
  have hn : p ≠ 0 := norm_pos_iff.mp (by rw [hp']; norm_num)
  let q := Complex.I * p
  have hq : q ∈ Y := mem_sphere_zero_iff_norm.mpr (by simp [q,hp'])
  have hne : q ≠ -p := by
    intro h
    have he : Complex.I = -1 := mul_right_cancel₀ hn (by simpa using h)
    exact absurd (congrArg Complex.im he) (by norm_num)
  have hne' : -p ≠ -q := by
    intro h
    have he : Complex.I = 1 := mul_right_cancel₀ hn (by simpa using (neg_injective h).symm)
    exact absurd (congrArg Complex.im he) (by norm_num)
  have hm : -p ∈ Y := mem_sphere_zero_iff_norm.mpr (by simp [hp'])
  have hq' : -q ∈ Y :=
    mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,mem_sphere_zero_iff_norm.mp hq])
  have he := (hl.peak.reflected_at cv hu hq').equicontinuousOff
    (fun _ _ ↦ ⟨b,hu.mono fun _ h z hz _ ↦ h z hz⟩)
    (fun _ ↦ hq) tendsto_const_nhds
    ⟨1 - v q,(hl.pointwise q (sphere_subset_closedBall hq) hne).eventually_const_le (by linarith)⟩
    (-p) (sphere_subset_closedBall hm) hne'
  let u := fun n ↦ pulled (s n) (peakParam s y n)
  have hc : CauchySeq (fun n ↦ u n (-p)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ,hδ,hd⟩ := he (ε/3) (by positivity)
    have hm' : -p ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall hm
    obtain ⟨x,hx,hxp⟩ := Metric.mem_closure_iff.mp hm' δ hδ
    have hx' := ball_subset_closedBall hx
    have hn' : x ≠ -p := by
      rintro rfl
      exact (mem_ball.mp hx).ne (mem_sphere.mp hm)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.and
      (Metric.tendsto_nhds.mp (hl.pointwise _ hx' hn') (ε/6) (by positivity)))
    refine ⟨N,fun i hi j hj ↦ ?_⟩
    rw [dist_comm] at hxp
    have h1 := (hN i hi).1 x hx' hxp
    have h2 := (hN j hj).1 x hx' hxp
    exact (dist_triangle4 _ (u i x) (u j x) _).trans_lt (by
      rw [dist_comm (u i (-p))]
      have h3 := dist_triangle_right (u i x) (u j x) (v x)
      unfold u at *
      linarith [(hN i hi).2,(hN j hj).2])
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨A,fun z hz ht ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ,hδ,hd⟩ := he (ε/2) (by positivity)
  filter_upwards [hz,Metric.tendsto_nhds.mp ht δ hδ,hd,
    Metric.tendsto_nhds.mp hA _ (half_pos hε)] with n hn hz' hd' hA'
  exact (dist_triangle _ (u n (-p)) _).trans_lt
    ((add_lt_add (hd' _ hn hz') hA').trans_eq (add_halves _))

end GeometricAnalysis.NegativeLiouville
end

