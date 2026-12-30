module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PulledEquation
public import «几何分析».Elliptic.Boundary.NegativeLiouville.HarnackPeak

set_option doc.verso true

/-!
# 边界峰放大后的势分解和渐近等度连续性

设 $`X=\overline D`，$`Y=\partial D`。对趋于 $`p` 的边界近似极大点 $`y_n`，
记 $`a_n=-(1-e^{-u_n(y_n)/2})y_n`，$`v_n=u_n^{a_n}` 为共形拉回。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ} {y : ℕ → ℂ}

/-- **边界峰在去点区域的势分解与调和反演延拓**

设圆盘弱解列 $`s_n` 的系数分别在闭盘和圆周 $`C^1` 收敛到 $`K<0,h>0`，
$`y_n` 是趋于 $`p` 的边界近似极大点。对每个 $`0<r<1`，存在 $`C>0`，
使充分大的 $`n` 均有 $`P_n:\mathbb C\to\mathbb R` 满足 $`|P_n(x)|\le C` 及
$`|P_n(x)-P_n(z)|\le C\sqrt{|x-z|}`（$`x,z\in X`）。
$`v_n-P_n` 的圆周反演偶延拓在 $`\{z:|z|<2,\ |z+p|>2r\}` 上调和。 -/
theorem BoundaryPeak.reflectedPotential (hy : BoundaryPeak s p y) (cv : Converges s K h) :
    ReflectedPotential (fun n ↦ pulled (s n) (peakParam s y n)) (-p) := by
  intro r hr _
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hy.2.1 (Eventually.of_forall hy.1)
  have hq : -p ∈ Y := mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp hp))
  obtain ⟨c,M,hc,hM,hcoeff⟩ := cv.bounds
  let b := 1 + 2 * (log 8 + log (1+(4/r)^2))
  let A := 2 * (M * exp b + M * exp (b/2) + 1)
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨C,hC,hP⟩ := local_potential hq hr hA
  refine ⟨C,hC,?_⟩
  filter_upwards [hy.map_bound hr,hcoeff] with n hn hkn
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
  have hfb (x : ℂ) (hx : x ∈ X) (hd : r ≤ dist x (-p)) : |f x| ≤ A := by
    have h₁ : |(s n).K (mob a x)| * exp (v x) ≤ M * exp b :=
      mul_le_mul (hkn.1 _ (mob_X hn.1 hx)).2
        (exp_le_exp.mpr (hn.2 x hx hd).2) (exp_pos _).le hM
    have h₂ : 0 ≤ M * exp (b/2) := by positivity
    change |-2 * (|(s n).K (mob a x)| * exp (v x))| ≤ A
    rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two, abs_of_nonneg (by positivity)]
    unfold A
    linarith only [h₁,h₂]
  have hgb (x : ℂ) (hx : x ∈ Y) (hd : r ≤ dist x (-p)) : |g x| ≤ A := by
    have hhn := hkn.2 _ (mob_Y hn.1 hx)
    have h₁ : (s n).h (mob a x) * exp (v x/2) ≤ M * exp (b/2) :=
      mul_le_mul hhn.2 (exp_le_exp.mpr
        (div_le_div_of_nonneg_right (hn.2 _ (sphere_subset_closedBall hx) hd).2 zero_le_two))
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

/-- **边界峰共形拉回的渐近等度连续性**

设圆盘弱解列 $`s_n` 的系数分别在闭盘和圆周 $`C^1` 收敛到 $`K<0,h>0`，
$`y_n` 是趋于 $`p` 的边界近似极大点。则对每个 $`x\in X\setminus\{-p\}`
和 $`\varepsilon>0`，存在 $`\delta>0`，使充分大的 $`n` 和所有
$`z\in X\cap B_\delta(x)` 满足 $`|v_n(z)-v_n(x)|<\varepsilon`。 -/
theorem BoundaryPeak.equicontinuousOff (hy : BoundaryPeak s p y) (cv : Converges s K h) :
    EquicontinuousOff (fun n ↦ pulled (s n) (peakParam s y n)) (-p) :=
  hy.equicontinuousOff_of_potential (hy.reflectedPotential cv)

end GeometricAnalysis.NegativeLiouville
end
