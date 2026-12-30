module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Rotation
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DiskError
public import «几何分析».Elliptic.Boundary.NegativeLiouville.CriticalScale
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakLower

set_option doc.verso true

/-!
# 临界爆破点与圆盘总面积发散
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **临界尺度估计中的常数**　设 $`0<t\le1,\ell>0,V\ge0,a,G,F,m\in\mathbb R`，
若 $`\ell(a+1),\ell G\le t^2`，$`\ell F\le t^2(V+1)`，且
$`\frac{tm}{4\ell}\le4[(t^2e/\ell+a+1)V+F]+(4tG+4t^2e/\ell)V`，
则 $`m\le 4(8e+12)t(V+1)`。 -/
theorem critical_arithmetic {t l V a G F m : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hl : 0 < l)
    (hv : 0 ≤ V) (ha : l * (a+1) ≤ t^2) (hg : l * G ≤ t^2) (hf : l * F ≤ t^2 * (V+1))
    (hm : t / (4*l) * m ≤ 4 * ((t^2 * (exp 1/l) + a + 1) * V + F) +
      (4*t*G + 4*t^2*(exp 1/l)) * V) :
    m ≤ 4 * (8 * exp 1 + 12) * t * (V + 1) := by
  have h₁ := mul_le_mul_of_nonneg_right ha hv
  have h₂ := mul_le_mul_of_nonneg_right hg (mul_nonneg ht.le hv)
  have h₃ := mul_le_mul_of_nonneg_right ht' (mul_nonneg (sq_nonneg t) hv)
  have he : 0 ≤ t^2 * exp 1 := by positivity
  field_simp at hm
  apply le_of_mul_le_mul_left _ ht
  linarith only [h₁,h₂,h₃,he,hf,hm,sq_nonneg t]

/-- **临界点附近的峰值面积上界**　设圆盘弱解列的系数在闭盘和圆周上分别 $`C^1`
收敛到 $`K<0,h>0`，$`p\in S_0`。对每个 $`0<t\le1`，所有充分大的 $`n` 均有
$`y\in X,\ \ell=e^{-u_n(y)/2}<1/4`，使 $`u_n\le u_n(y)+2` 于 $`X\cap\overline B_\ell(y)`，
且 $`\int_{D\cap B_\ell(y)}e^{u_n}\le4(8e+12)t(\int_D e^{u_n}+1)`。 -/
theorem critical_peak_upper {s : ℕ → Solution} {K h : Scalar} {p : ℂ}
    (cv : Converges s K h) (hp : p ∈ S₀ s K h) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∀ᶠ n in atTop, ∃ (y : ℂ) (l : ℝ), y ∈ X ∧ l = exp (-(s n).u y / 2) ∧ l < 1/4 ∧
      (∀ x ∈ X, dist x y ≤ l → (s n).u x ≤ (s n).u y + 2) ∧
      (s n).volumeOn (ball y l) ≤ 4 * (8 * exp 1 + 12) * t * ((s n).volumeOn X + 1) := by
  filter_upwards [critical_scale cv hp ht] with n hn
  obtain ⟨y,l,a,G,η,hy,hl,hlp,hls,ha,hla,hlG,hmax,he,hη,hnear,hb,hcut⟩ := hn
  have hL : 0 ≤ exp 1 / l := by positivity
  have hrot := rotation_bound (s n) (a := a) hp.2.1 hlp ht.le hL he hη
    (fun x hx h ↦ ⟨(hnear x hx h).1,(hnear x hx h).2.1⟩)
  have herr := disk_error (s n) ha (sq_nonneg t) hL he
    (fun x hx ↦ ⟨(hη x hx).1,(hη x hx).2.1⟩) (fun x hx h ↦ (hnear x hx h).2) hb
  refine ⟨y,l,hy,hl,hls,hmax,?_⟩
  exact critical_arithmetic ht ht' hlp (integral_nonneg fun _ ↦ (exp_pos _).le)
    hla hlG hcut (hrot.trans (add_le_add herr le_rfl))

/-- **临界点迫使整列总面积趋于无穷**　设圆盘弱解列满足
$`K_n\to K<0` 于 $`C^1(X)`、$`h_n\to h>0` 于 $`C^1(Y)`。
若存在 $`p\in S_0`，则 $`\int_D e^{u_n}\to+\infty`。 -/
theorem volume_diverges_of_S₀ {s : ℕ → Solution} {K h : Scalar} {p : ℂ}
    (cv : Converges s K h) (hp : p ∈ S₀ s K h) :
    Tendsto (fun n ↦ (s n).volumeOn X) atTop atTop := by
  obtain ⟨_,M,_,hM,hcoef⟩ := cv.bounds
  obtain ⟨c,hc,hlow⟩ := peak_mass (show 0 < M + 1 by linarith)
  refine tendsto_atTop.mpr fun L ↦ ?_
  have hz : Tendsto (fun t : ℝ ↦ 4 * (8 * exp 1 + 12) * t * (L + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa using (hi.const_mul (4 * (8 * exp 1 + 12))).mul_const (L + 1)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨t,hc',ht,ht'⟩ := ((hz.eventually_lt_const hc).and (hpos.and hsmall)).exists
  filter_upwards [hcoef,critical_peak_upper cv hp ht ht'] with n hn hu
  obtain ⟨y,l,hy,hl,hls,hmax,hup⟩ := hu
  have h := hlow (s n) y l hy hl hls
    (fun x hx ↦ (hn.2 x hx).2.trans (le_add_of_nonneg_right zero_le_one)) hmax
  exact le_of_not_gt fun hlt ↦ hc'.not_ge ((h.trans hup).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by have : 0 < t := ht; positivity)))

/-- **有限面积排除临界边界爆破点**　若圆盘弱解列满足 $`K_n\to K<0` 于
$`C^1(X)`、$`h_n\to h>0` 于 $`C^1(Y)`，且 $`\sup_n\int_D e^{u_n}<\infty`，
则 $`S_0=\varnothing`。 -/
theorem S₀_empty_of_bounded {s : ℕ → Solution} {K h : Scalar}
    (cv : Converges s K h) (hb : BddAbove (range fun n ↦ (s n).volumeOn X)) :
    S₀ s K h = ∅ :=
  eq_empty_of_forall_notMem fun _ hp ↦ not_bddAbove_of_tendsto_atTop
    (volume_diverges_of_S₀ cv hp) hb

end GeometricAnalysis.NegativeLiouville
end
