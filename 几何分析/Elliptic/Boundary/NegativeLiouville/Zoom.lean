module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Adaptive
public import «几何分析».Elliptic.Boundary.NegativeLiouville.BoundaryPeak

set_option doc.verso true

/-!
# 边界放大与圆盘自同构的比较
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

@[expose] def zoomParam (y : ℂ) (l : ℝ) := -((1-l) • y)
@[expose] def zoomDen (y : ℂ) (l : ℝ) (z : ℂ) := ‖y + (1-l) • z‖

variable {y z : ℂ} {l : ℝ}

/-- **边界放大的参数**　设 $`y\in Y,0<\ell\le1`，则 $`a=-(1-\ell)y`
满足 $`|a|=1-\ell<1`。 -/
theorem zoomParam_norm (hy : y ∈ Y) (hl : 0 < l) (hl' : l ≤ 1) :
    ‖zoomParam y l‖ = 1-l ∧ ‖zoomParam y l‖ < 1 := by
  rw [zoomParam,norm_neg,norm_smul,mem_sphere_zero_iff_norm.mp hy,
    Real.norm_of_nonneg (sub_nonneg.mpr hl'),mul_one]
  exact ⟨rfl,by linarith⟩

/-- **边界放大的距离公式**　若 $`y\in Y,z\in X,0<\ell\le1`，
记 $`a=-(1-\ell)y,d=|y+(1-\ell)z|`，则 $`d=|1-\bar a z|>0`，
$`|m_a(z)-y|/\ell=|z-y|/d`。 -/
theorem zoom_distance (hy : y ∈ Y) (hz : z ∈ X) (hl : 0 < l) (hl' : l ≤ 1) :
    let a := zoomParam y l
    let d := zoomDen y l z
    ‖1-star a*z‖ = d ∧ 0 < d ∧ dist (mob a z) y / l = ‖z-y‖ / d := by
  intro a d
  have h := mem_sphere_zero_iff_norm.mp hy
  have hstar : y * star y = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num
  have hden : y * (1-star a*z) = y + (1-l) • z := by
    unfold a zoomParam
    rw [star_neg,star_smul,star_trivial,Complex.real_smul,Complex.real_smul]
    linear_combination (((1-l : ℝ) : ℂ)*z) * hstar
  have he : ‖1-star a*z‖ = d := by
    unfold d zoomDen
    rw [← hden,norm_mul,h,one_mul]
  have hd := mob_den (zoomParam_norm hy hl hl').2 hz
  refine ⟨he, he ▸ norm_pos_iff.mpr hd,?_⟩
  have hm : mob a z - y = (l • (z-y))/(1-star a*z) := by
    rw [mob,div_sub' hd,mul_comm _ y,hden]
    simp only [a,zoomParam,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [dist_eq_norm,hm,norm_div,norm_smul,Real.norm_of_nonneg hl.le, he]
  field_simp

/-- **放大因子与二次权的比较**　设 $`y\in Y,z\in X,0<\ell\le1`，记
$`a=-(1-\ell)y,x=m_a(z)`，则
$`|\log J_a(z)-\log\ell-\log(1+|x-y|^2/\ell^2)|\le\log 8`。 -/
theorem zoom_log (hy : y ∈ Y) (hz : z ∈ X) (hl : 0 < l) (hl' : l ≤ 1) :
    let a := zoomParam y l
    |log (jac a z) - log l - log (1 + (dist (mob a z) y / l)^2)| ≤ log 8 := by
  intro a
  obtain ⟨ha,ha'⟩ := zoomParam_norm hy hl hl'
  obtain ⟨he,hd,hm⟩ := zoom_distance hy hz hl hl'
  let d := zoomDen y l z
  have hy' := mem_sphere_zero_iff_norm.mp hy
  have hz' := mem_closedBall_zero_iff.mp hz
  have hd' : d ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [hy', norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1-l)]
    nlinarith
  have hr := norm_sub_le z y
  have ht : 1 ≤ d + ‖z-y‖ := by
    have h := norm_add_le (y + (1-l) • z) ((1-l) • (y-z))
    rw [add_assoc,← smul_add,add_sub_cancel,
      show y + (1-l) • y = (1+(1-l)) • y by rw [add_smul,one_smul],
      norm_smul,hy',mul_one,Real.norm_of_nonneg (by linarith : 0 ≤ 1+(1-l)),
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hl'), norm_sub_rev] at h
    unfold d zoomDen
    nlinarith [norm_nonneg (z-y)]
  have hlo : 1 / 2 ≤ d^2 + ‖z-y‖^2 := by nlinarith [sq_nonneg (d-‖z-y‖)]
  have hhi : d^2 + ‖z-y‖^2 ≤ 8 := by
    change 0 < d at hd
    nlinarith [norm_nonneg (z-y)]
  have hpos : 0 < d^2 + ‖z-y‖^2 := by linarith
  have hj := jac_pos ha' hz
  rw [← log_div hj.ne' hl.ne', ← log_div (div_pos hj hl).ne' (by positivity)]
  have heq : jac a z / l / (1 + (dist (mob a z) y / l)^2) =
      (2-l) / (d^2 + ‖z-y‖^2) := by
    unfold a
    rw [jac,ha,he,hm]
    change 0 < d at hd
    change (1-(1-l)^2) / d^2 / l / (1 + (‖z-y‖ / d)^2) = _
    field_simp
    ring
  rw [heq,abs_le,← log_inv]
  constructor
  · apply log_le_log (by norm_num)
    rw [le_div_iff₀ hpos]
    linarith
  · apply log_le_log (div_pos (by linarith) hpos)
    rw [div_le_iff₀ hpos]
    linarith

/-- **去点闭盘上的放大距离**　若 $`p\in\mathbb C,y\in Y,z\in X,r>0`，
$`|y-p|<r/4,0<\ell\le1,\ell<r/4,|z+p|\ge r`，则
$`|m_{-(1-\ell)y}(z)-y|\le(4/r)\ell`。 -/
theorem zoom_near {p : ℂ} {r : ℝ} (hy : y ∈ Y) (hz : z ∈ X) (hr : 0 < r)
    (hyp : dist y p < r/4) (hl : 0 < l) (hl' : l ≤ 1) (hs : l < r/4)
    (hzp : r ≤ dist z (-p)) : dist (mob (zoomParam y l) z) y ≤ 4/r * l := by
  have hn := mem_closedBall_zero_iff.mp hz
  have h : r/2 ≤ zoomDen y l z := by
    have ht := norm_add_le (y + (1-l) • z) (p-y + l • z)
    rw [show y + (1-l) • z + (p-y + l • z) = z+p by rw [sub_smul,one_smul]; abel] at ht
    have he := norm_add_le (p-y) (l • z)
    rw [norm_sub_rev,norm_smul, Real.norm_of_nonneg hl.le] at he
    rw [dist_eq_norm,sub_neg_eq_add] at hzp
    rw [dist_eq_norm] at hyp
    unfold zoomDen
    linarith [mul_le_of_le_one_right hl.le hn]
  obtain ⟨_,hd,he⟩ := zoom_distance hy hz hl hl'
  rw [← div_le_iff₀ hl,he,div_le_div_iff₀ hd hr]
  have hn' : ‖z-y‖ ≤ 2 := (norm_sub_le z y).trans (by linarith [mem_sphere_zero_iff_norm.mp hy])
  linarith [mul_le_mul_of_nonneg_right hn' hr.le]

/-- **边界峰的二次增长控制**　对圆盘弱解列 $`s_n`、$`y_n\in\mathbb C` 和
$`\ell_n\in\mathbb R`，存在 $`C>0`，对每个 $`R>0`，所有充分大的 $`n` 均有
$`|u_n(x)+2\log\ell_n+2\log(1+|x-y_n|^2/\ell_n^2)|\le C`
于 $`X\cap\overline B_{R\ell_n}(y_n)`。 -/
@[expose] def ScaleControl (s : ℕ → Solution) (y : ℕ → ℂ) (l : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
    ∀ x ∈ X, dist x (y n) ≤ R * l n →
      |(s n).u x + 2 * log (l n) + 2 * log (1 + (dist x (y n) / l n)^2)| ≤ C

/-- **由任意固定放大半径上的二次增长控制推出全盘面积有界**　设圆盘弱解列的系数
分别在闭盘和圆周 $`C^1` 收敛到 $`K<0,h>0`，$`y_n\in Y,y_n\to p\in\mathbb C`，
$`0<\ell_n\to0`。若在 $`y_n,\ell_n` 上满足上述二次增长控制，则
$`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem ScaleControl.bounded {s : ℕ → Solution} {K h : Scalar} {p : ℂ}
    {y : ℕ → ℂ} {l : ℕ → ℝ} (hc : ScaleControl s y l) (cv : Converges s K h)
    (hy : ∀ n, y n ∈ Y) (hyp : Tendsto y atTop (𝓝 p))
    (hl : ∀ n, 0 < l n) (ht : Tendsto l atTop (𝓝 0)) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  obtain ⟨C,hC,hb⟩ := hc
  let a := fun n ↦ zoomParam (y n) (min (l n) 1)
  have ha (n : ℕ) : ‖a n‖ < 1 :=
    (zoomParam_norm (hy n) (lt_min (hl n) zero_lt_one) (min_le_right _ _)).2
  refine bounded_of_values cv (q := -p) (show 0 < C + 2*log 8 from
    add_pos hC (mul_pos zero_lt_two (log_pos (by norm_num)))) ha ?_
  intro r hr
  filter_upwards [hb (4/r) (by positivity), Metric.tendsto_nhds.mp hyp (r/4) (by positivity),
    ht.eventually_lt_const (show 0 < r/4 by positivity),ht.eventually_le_const zero_lt_one]
    with n hn hyn hln hl'
  intro z hz hzr
  have hnear := zoom_near (hy n) hz hr hyn (hl n) hl' hln hzr
  have h₁ := abs_le.mp (hn _ (mob_X (zoomParam_norm (hy n) (hl n) hl').2 hz) hnear)
  have h₂ := abs_le.mp (zoom_log (hy n) hz (hl n) hl')
  unfold a
  rw [min_eq_left hl',pulled,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end GeometricAnalysis.NegativeLiouville
end
