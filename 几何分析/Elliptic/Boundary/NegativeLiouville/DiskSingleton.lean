module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.WithoutIndex
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DiskOneCap

set_option doc.verso true

/-!
# 圆盘无指数假设下的整列单点集中
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set
open scoped Topology
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h v : Scalar} {y : ℕ → ℂ} {p : ℂ}

/-- **外区面积与拉回邻域面积的比较**　设 $`s=(K,h,u)` 是圆盘弱解，
$`a\in D,p,q\in\mathbb C,d,r>0`。若圆盘自同构 $`m_a` 在 $`X\setminus B_{2r}(q)`
上的像包含于 $`\overline B_{d/2}(p)`，则
$`\int_{D\setminus B_d(p)}e^u\le\int_{D\cap\overline B_{2r}(q)}e^{u^a}`。 -/
theorem Solution.exterior_le_pulled (u : Solution) {a q : ℂ} {r d : ℝ}
    (ha : ‖a‖ < 1) (hr : 0 < r) (hd : 0 < d)
    (hs : ∀ x ∈ X, 2*r ≤ dist x q → dist (mob a x) p ≤ d/2) :
    u.volumeOn (E p d) ≤ ∫ x in cap q r, exp (pulled u a x) ∂area := by
  obtain ⟨_,_,hc⟩ := exists_cutoff
  obtain ⟨η,hη,he⟩ := hc p (d/2) (half_pos hd)
  let f : Scalar := fun x ↦ exp (u.u x) * (1 - η x)
  have hf : ContinuousOn f X := u.reg.cont.rexp.mul (continuousOn_const.sub hη.cont)
  have h₀ : u.volumeOn (E p d) ≤ ∫ x, f x ∂area := by
    rw [Solution.volumeOn, ← integral_indicator (measE p d)]
    refine integral_mono_ae ((int_area u.reg.cont.rexp).indicator (measE p d))
      (int_area hf) ?_
    filter_upwards [area_mem] with x hx
    by_cases hx' : x ∈ E p d
    · rw [indicator_of_mem hx']
      simp only [f, (he x hx).2.2.2.1 (by linarith [(memE.mp hx').2]), sub_zero, mul_one,
        le_refl]
    rw [indicator_of_notMem hx']
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (he x hx).2.1)
  refine h₀.trans ?_
  rw [← mob_area ha hf, ← integral_indicator (cap_area q hr).1]
  have hj : ContinuousOn (fun x ↦ jac a x ^ 2 * f (mob a x)) X :=
    ((jac_reg ha).cont.pow 2).mul (hf.comp
      (fun x hx ↦ (mob_reg ha x hx).continuousAt.continuousWithinAt)
      (fun _ hx ↦ mob_X ha hx))
  apply integral_mono_ae (int_area hj)
    ((int_area (pulled_reg u ha).cont.rexp).indicator (cap_area q hr).1)
  filter_upwards [area_mem] with x hx
  have h := he (mob a x) (mob_X ha hx)
  unfold f
  rw [← mul_assoc, ← exp_pulled u ha hx]
  by_cases hq : x ∈ cap q r
  · rw [indicator_of_mem hq]
    exact mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ h.1)
  have ht : 2*r ≤ dist x q := le_of_not_gt fun hn ↦ hq ⟨hx,mem_closedBall.mpr hn.le⟩
  rw [indicator_of_notMem hq,h.2.2.1 (hs x hx ht),sub_self,mul_zero]

/-- **去点极限有界时原盘的外区面积消失**　设圆盘弱解列满足
$`K_n\to K<0,h_n\to h>0` 在闭盘和圆周分别 $`C^1` 收敛，存在趋于 $`p` 的
边界峰及其去点极限 $`v`。若 $`|v|\le b` 于 $`X\setminus\{-p\}`，
则对每个 $`d>0`，$`\int_{D\setminus B_d(p)}e^{u_n}\to0`。 -/
theorem PeakLimit.exterior_vanishes (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    {b d : ℝ} (hb : ∀ x ∈ X, x ≠ -p → |v x| ≤ b) (hd : 0 < d) :
    Tendsto (fun n ↦ (s n).volumeOn (E p d)) atTop (𝓝 0) := by
  obtain ⟨c,M,hc,hM,hcoe⟩ := cv.bounds
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨ρ,r,hρ,hr,hsmall⟩ := cap_small_values (-p) (b := |b| + 1)
    (by positivity) hM hε
  have hr' := hρ.trans hr
  have ht := (hl.peak.2.2.1.const_mul (4/ρ)).add (tendsto_iff_dist_tendsto_zero.mp hl.peak.2.1)
  rw [mul_zero,add_zero] at ht
  filter_upwards [hcoe,hl.peak.map_bound hρ,ht.eventually_le_const (half_pos hd),
    Metric.tendstoUniformlyOn_iff.mp (hl.uniform ρ hρ) 1 zero_lt_one] with n hn hm ht' hu
  have hnn : 0 ≤ (s n).volumeOn (E p d) := integral_nonneg fun _ ↦ (exp_pos _).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnn]
  have hg (x : ℂ) (hx : x ∈ X) (hx' : ρ ≤ dist x (-p)) :
      |pulled (s n) (peakParam s y n) x| ≤ |b| + 1 := by
    have hu' := hu x ⟨hx, not_lt.mpr hx'⟩
    rw [Real.dist_eq,abs_lt] at hu'
    have hv := abs_le.mp (hb x hx (dist_pos.mp (hρ.trans_le hx')))
    rw [abs_le]
    constructor <;> linarith [le_abs_self b]
  refine lt_of_le_of_lt ((s n).exterior_le_pulled hm.1 hr' hd ?_)
    (hsmall _ (pulled_reg _ hm.1) (pulled_lower _ hm.1 (fun x hx ↦ (hn.1 x hx).2)
      (fun x hx ↦ hc.le.trans (hn.2 x hx).1)) hg)
  intro x hx hx'
  exact (dist_triangle _ (y n) _).trans ((add_le_add
    (hm.2 x hx (by linarith)).1 le_rfl).trans ht')

/-- **超临界点外整列面积消失**　若圆盘弱解列的系数 $`K_n\to K<0,h_n\to h>0`
分别在闭盘及圆周 $`C^1` 收敛，且 $`p\in S_1`，
则对任意 $`d>0`，$`\int_{D\setminus B_d(p)}e^{u_n}\to0`。 -/
theorem supercritical_exterior_vanishes (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n ↦ (s n).volumeOn (E p d)) atTop (𝓝 0) := by
  obtain ⟨r,L,hr,hL⟩ := supercritical_local_bound cv hp
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  by_contra hn
  obtain ⟨σ,hσ,hs⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨τ,y,v,hτ,hl⟩ := extract_peak_limit (cv.subseq hσ) (S_subseq hσ hp.1)
  have hk := cv.neg p hp.1.1
  obtain ⟨_,_,dev⟩ := hl.development hp.2.1 hk (by
    simpa using (lt_div_iff₀ (sqrt_pos.mpr (abs_pos.mpr hk.ne))).mp hp.2.2)
  have hlen := hl.length_of_local hr (C := L)
    ((hσ.comp hτ).tendsto_atTop.eventually (hL.mono fun _ h ↦ h.2))
  obtain ⟨_,hb⟩ := dev.bounded hlen.1
  have ht := hl.exterior_vanishes ((cv.subseq hσ).subseq hτ) hb hd
  obtain ⟨n,h⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact hs (τ n) h

/-- **超临界点外整列一致衰减**　若圆盘弱解列的系数 $`K_n\to K<0,h_n\to h>0`
分别在闭盘及圆周 $`C^1` 收敛且 $`p\in S_1`，则对任意 $`d>0,t\in\mathbb R`，
当 $`n` 充分大时，在 $`X\setminus B_d(p)` 上有 $`u_n<t`。 -/
theorem supercritical_exterior_low (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ X, d ≤ dist x p → (s n).u x < t := by
  obtain ⟨_,M,_,hM,hm⟩ := cv.bounds
  obtain ⟨c,hc,hvol⟩ := mass_near_level t (half_pos hd) (show 0 < M+1 by linarith)
  filter_upwards [hm,(supercritical_exterior_vanishes cv hp
    (half_pos hd)).eventually_lt_const hc] with n hn hu
  intro x hx hdx
  by_contra! h
  refine hu.not_ge (hvol (s n) x _ (fun z hz ↦ (hn.2 z hz).2.trans
    (le_add_of_nonneg_right zero_le_one)) hx h (measE p (d/2)) ?_)
  intro z hz
  exact memE.mpr ⟨hz.1, by linarith [mem_ball.mp hz.2,dist_triangle x z p,dist_comm x z]⟩

/-- **给定的超临界爆破点是唯一爆破点**　对圆盘弱解列，若 $`K_n\to K<0,h_n\to h>0`
分别在闭盘及圆周 $`C^1` 收敛且 $`p\in S_1`，则同一序列上 $`S=\{p\}`。 -/
theorem supercritical_singleton (cv : Converges s K h) (hp : p ∈ S₁ s K h) :
    S s = {p} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hp.1)
  rintro z ⟨_,x,hx,hz,hu⟩
  change z = p
  by_contra hne
  have h := dist_pos.mpr hne
  have ht := hz.dist (tendsto_const_nhds (x := p))
  obtain ⟨n,hn,hdx,hux⟩ := ((supercritical_exterior_low cv hp (half_pos h) 0).and
    ((ht.eventually_const_le (half_lt_self h)).and (hu.eventually (eventually_ge_atTop 0)))).exists
  exact hux.not_gt (hn _ (hx n) hdx)

/-- **无指数条件的圆盘单点集中定理**　若单位圆盘弱解列满足
$`-\Delta u_n=-2|K_n|e^{u_n},\ \partial_\nu u_n+2=2h_n e^{u_n/2}`，
系数 $`K_n\to K<0,h_n\to h>0` 在闭盘和圆周分别 $`C^1` 收敛且同一序列上
$`S_1\ne\varnothing`，则 $`\sup_n\int_D e^{u_n}<\infty`，$`S_0=\varnothing`，
并且存在 $`p` 使 $`S=S_1=\{p\}`。 -/
theorem disk_singleton_without_index (cv : Converges s K h) (hs : (S₁ s K h).Nonempty) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧
      S₀ s K h = ∅ ∧ S s = S₁ s K h ∧ ∃ p, S s = {p} := by
  obtain ⟨hb,h₀,he,_⟩ := finite_area_without_index cv hs
  obtain ⟨p,hp⟩ := hs
  exact ⟨hb,h₀,he,p,supercritical_singleton cv hp⟩

end GeometricAnalysis.NegativeLiouville
end
