module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.NormalPair

set_option doc.verso true

/-!
# 一般负曲率的法向爆破位置条件
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {p : ℂ} {y : ℕ → ℂ} {K h H v : Scalar}

/-- **峰极限的法向曲率矩条件**　设弱解列的系数在闭盘、圆周 $`C^1` 收敛到
$`K<0,h>0`，$`p\in S_1`，边界峰有去点峰极限。
设 $`H` 在闭盘附近为 $`C^1` 且在盘内调和，连续实线性泛函场 $`E_n\to E`
在闭盘一致。记 $`P=\Phi(K,h)(p)`。若对每个 $`n` 及 $`w\in\mathbb C`、
$`|\alpha|<1`，在自同构 $`m=m_\alpha` 和拉回 $`U=u_n^\alpha` 下满足
$`\int_D e^U E_n(m)[V_w(m)]=-2\int_Ye^{U/2}DH(m)[V_w(m)]`，
且 $`(DH(p)+E(p)/(2P))[ip]=0`，则 $`(DH(p)+E(p)/(2P))[p]=0`。 -/
theorem PeakLimit.normal_condition (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    (hp : p ∈ S₁ s K h)
    (hH : Test H) (hh : HarmonicContOnCl H (ball (0:ℂ) 1))
    {E : ℕ → ℂ → ℂ →L[ℝ] ℝ} {e : ℂ → ℂ →L[ℝ] ℝ}
    (hE : ∀ n, ContinuousOn (E n) X) (he : ContinuousOn e X)
    (ht : TendstoUniformlyOn E e atTop X)
    (hw : ∀ n w α, ‖α‖ < 1 →
      (∫ z, exp (pulled (s n) α z) * E n (mob α z) (kwField w (mob α z)) ∂area) =
      -2 * ∫ z, exp (pulled (s n) α z/2) * fderiv ℝ H (mob α z) (kwField w (mob α z)) ∂ds)
    (hd : (fderiv ℝ H p + (1/(2*Phi K h p)) • e p) (p*Complex.I) = 0) :
    (fderiv ℝ H p + (1/(2*Phi K h p)) • e p) p = 0 := by
  let ρ := fun n ↦ 1 - peakScale s y n
  have hr : ∀ᶠ n in atTop, 1/2 ≤ ρ n ∧ ρ n < 1 := by
    filter_upwards [hl.peak.2.2.1.eventually_le_const
      (show (0:ℝ) < 1/2 by norm_num)] with n hn
    have hm : 0 < peakScale s y n := exp_pos _
    unfold ρ
    constructor <;> linarith
  have hr1 : Tendsto ρ atTop (𝓝 1) := by simpa only [sub_zero] using hl.peak.2.2.1.const_sub 1
  obtain ⟨V,C,_,hv,hc,hF,hA,hcV,hcu⟩ := hl.exp_uniform cv hp
  let U := fun n ↦ pulled (s n) (peakParam s y n)
  have hu : ∀ᶠ n in atTop, ContinuousOn (U n) X :=
    (hl.peak.map_bound zero_lt_one).mono fun _ hn ↦ (pulled_reg _ hn.1).cont
  have hA' : ∀ᶠ n in atTop, ContinuousOn (fun z ↦ exp (U n z / 2)) X :=
    hu.mono fun _ h ↦ (h.div_const 2).rexp
  have hD : ContinuousOn (fderiv ℝ H) X := fun x hx ↦
    ((hH x hx).continuousAt_fderiv (by decide)).continuousWithinAt
  have hP : 0 < Phi K h p := add_pos_of_pos_of_nonneg (cv.pos _ hp.2.1) (sqrt_nonneg _)
  refine paired_normal hl.peak.1 hl.peak.2.1 hr hr1 hH hh hd hA' (hc.div_const 2).rexp
    hA (exp_pos _) hcu hcV ?_
  refine kw_area_transfer hl.peak.1 hl.peak.2.1 hr hr1
    (F := fun n z ↦ exp (U n z)) (hu.mono fun _ h ↦ h.rexp) hc.rexp hF
    hE he ht hA' (hc.div_const 2).rexp hD hP ?_ ?_
  · filter_upwards [hl.peak.map_bound zero_lt_one] with n hn
    exact hw n (y n) _ hn.1
  filter_upwards [hl.peak.map_bound zero_lt_one] with n hn
  let g := fun z ↦ e p (kwField (y n) (mob (peakParam s y n) z))
  have ha : (∫ z, g z * exp (V z) ∂area) = ∫ z, g z * exp (v z) ∂area := by
    refine integral_congr_ae ?_
    filter_upwards [area_mem,ae_restrict_of_ae (volume.ae_ne (-p))] with z hz hn'
    rw [hv ⟨hz,hn'⟩]
  have hs : (∫ z, g z * exp (V z/2) ∂ds) = ∫ z, g z * exp (v z/2) ∂ds := by
    refine integral_congr_ae ?_
    filter_upwards [ds_mem,ds_ae_ne (-p)] with z hz hn'
    rw [hv ⟨sphere_subset_closedBall hz,hn'⟩]
  exact (congrArg (Phi K h p * ·) ha).trans
    ((hl.kw_weighted_field cv hp hn.1 (y n) (e p)).trans hs.symm)

end GeometricAnalysis.NegativeLiouville
end

