module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Exterior
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakLower

set_option doc.verso true

/-!
# 低质量区域的函数值控制
-/

public noncomputable section
open Filter Metric Set Real MeasureTheory
open scoped Topology
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **给定高度和邻域半径的局部选点**

对任意 $`t\in\mathbb R` 和 $`r>0`，存在 $`0<\theta\le1`，
使任意圆盘弱解 $`s=(K,h,u)` 与满足 $`u(z)\ge t` 的 $`z\in X` 都有 $`y\in X`，
令 $`\ell=\theta e^{-u(y)/2}`，则 $`|y-z|\le r/4`，$`\ell<1/4`，$`\ell\le r/4`，
且 $`u(x)\le u(y)+2` 对所有 $`x\in X\cap\overline B_\ell(y)` 成立。 -/
theorem peak_near_level (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ (s : Solution) (z : ℂ), z ∈ X → t ≤ s.u z →
      ∃ y ∈ X, dist y z ≤ r / 4 ∧
        θ * exp (-(s.u y) / 2) < 1 / 4 ∧ θ * exp (-(s.u y) / 2) ≤ r / 4 ∧
        ∀ x ∈ X, dist x y ≤ θ * exp (-(s.u y) / 2) → s.u x ≤ s.u y + 2 := by
  let θ := min 1 (min (1/8) (r/8) / exp (-t/2))
  have hθ : 0 < θ := by unfold θ; positivity
  have he : θ * exp (-t/2) ≤ min (1/8) (r/8) :=
    (le_div_iff₀ (exp_pos _)).mp (min_le_right _ _)
  refine ⟨θ, hθ, min_le_left _ _, ?_⟩
  intro s z hz ht
  let w (x : ℂ) := exp (-(s.u x) / 2)
  let F (x : ℂ) := 2 * θ * w x + dist x z
  have hw : ContinuousOn w X := (s.reg.cont.neg.div_const 2).rexp
  have hF : ContinuousOn F X :=
    (continuousOn_const.mul hw).add (continuous_id.dist continuous_const).continuousOn
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨z, hz⟩ hF
  have hbound : 2 * θ * w y + dist y z ≤ 2 * θ * w z := by
    simpa [F] using (show F y ≤ F z from hm hz)
  have hwz : w z ≤ exp (-t/2) := exp_le_exp.mpr (by linarith)
  have hzle := (mul_le_mul_of_nonneg_left hwz hθ.le).trans he
  have hwy : 0 ≤ θ * w y := mul_nonneg hθ.le (exp_pos _).le
  have hzr := hzle.trans (min_le_right _ _)
  have hz1 := hzle.trans (min_le_left _ _)
  have hn : 0 ≤ dist y z := dist_nonneg
  refine ⟨y, hy, by linarith, ?_, ?_, ?_⟩
  · change θ * w y < _
    linarith
  · change θ * w y ≤ _
    linarith
  intro x hx hd
  have hxy : 2 * θ * w y + dist y z ≤ 2 * θ * w x + dist x z := hm hx
  have hl : w y ≤ 2 * w x := by
    change dist x y ≤ θ * w y at hd
    apply le_of_mul_le_mul_left _ hθ
    linarith [dist_triangle x y z]
  have hle := hl.trans (mul_le_mul_of_nonneg_right
    (show (2 : ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) (show 0 ≤ w x from (exp_pos _).le))
  unfold w at hle
  rw [← exp_add, exp_le_exp] at hle
  linarith

/-- **给定高度附近的一致面积下界**

任取 $`t\in\mathbb R` 和 $`r,M>0`。存在 $`c>0`，使得对任意圆盘弱解
$`s=(K,h,u)`，若 $`h\le M` 于 $`Y`，$`z\in X` 且 $`u(z)\ge t`，
则每个满足 $`X\cap B_r(z)\subseteq W\subseteq\mathbb C` 的可测集 $`W` 都有
$`\int_{D\cap W}e^u\ge c`。 -/
theorem mass_near_level (t : ℝ) {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : Solution) (z : ℂ) (W : Set ℂ), (∀ x ∈ Y, s.h x ≤ M) →
      z ∈ X → t ≤ s.u z → MeasurableSet W → X ∩ ball z r ⊆ W → c ≤ s.volumeOn W := by
  obtain ⟨θ, hθ, hθ', hsel⟩ := peak_near_level t hr
  obtain ⟨c, hc, hm⟩ := peak_mass_scaled hM
  refine ⟨c * θ ^ 2, by positivity, ?_⟩
  intro s z W hh hz ht _ hsub
  obtain ⟨y, hy, hnear, hsize, hl, hup⟩ := hsel s z hz ht
  refine (hm s y _ θ hy hθ hθ' rfl hsize hh hup).trans ?_
  refine setIntegral_mono_set (int_area s.reg.cont.rexp).restrict
    (Eventually.of_forall fun _ => (exp_pos _).le) ?_
  filter_upwards [area_mem] with x hx
  intro hd
  exact hsub ⟨hx, mem_ball.mpr ((dist_triangle x y z).trans_lt
    (by linarith [mem_ball.mp hd]))⟩

/-- **环带面积消失推出人工交界上一致衰减**

设圆盘弱解列 $`s_n=(K_n,h_n,u_n)` 的系数在 $`X,Y` 上分别 $`C^1` 收敛到
$`K<0,h>0`。对任意 $`p\in\mathbb C`、$`r>0`，若
$`\int_{D\cap(B_{2r}(p)\setminus B_{r/2}(p))}e^{u_n}\to0`，
则对每个 $`t\in\mathbb R`，当 $`n` 充分大，$`u_n<t` 在 $`X\cap\partial B_r(p)` 上成立。 -/
theorem interface_of_vacuum {s : ℕ → Solution} {K h : Scalar} {p : ℂ} {r : ℝ}
    (cv : Converges s K h) (hr : 0 < r)
    (hv : Tendsto (fun n => (s n).volumeOn (U p (2*r) \ U p (r/2))) atTop (𝓝 0)) :
    InterfaceLow s p r := by
  intro t
  obtain ⟨_, M, _, hM, hcoeff⟩ := cv.bounds
  obtain ⟨c, hc, hmass⟩ := mass_near_level t (half_pos hr) (show 0 < M + 1 by linarith)
  filter_upwards [hcoeff, hv.eventually (gt_mem_nhds hc)] with n hn hsmall
  intro z hz hdist
  by_contra! ht
  refine hsmall.not_ge (hmass (s n) z _ (fun x hx =>
    (hn.2 x hx).2.trans (le_add_of_nonneg_right zero_le_one)) hz ht
    ((measU _ _).diff (measU _ _)) ?_)
  intro x hx
  have hnear := mem_ball.mp hx.2
  refine ⟨⟨hx.1, mem_ball.mpr ((dist_triangle x z p).trans_lt (by linarith))⟩, ?_⟩
  intro h
  linarith [mem_ball.mp h.2, dist_triangle z x p, dist_comm z x]

end GeometricAnalysis.NegativeLiouville
end
