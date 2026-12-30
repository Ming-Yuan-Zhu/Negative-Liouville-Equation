module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathWinding
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DiskSingleton

set_option doc.verso true

/-!
# 严格超临界系数路径上的总质量界
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskTools.Neumann

variable {u : ℕ → Solution} {K H h G : Scalar}

/-- **面积发散迫使最大值发散**　设 $`u_n` 为任意弱解列且
$`\int_D e^{u_n}\to\infty`，则存在 $`z_n\in X` 使 $`u_n(z_n)\to\infty`。 -/
theorem peak_of_divergent_volume
    (hd : Tendsto (fun n ↦ (u n).volumeOn X) atTop atTop) :
    ∃ z : ℕ → ℂ, (∀ n, z n ∈ X) ∧ Tendsto (fun n ↦ (u n).u (z n)) atTop atTop := by
  choose z hz hm using fun n ↦ (isCompact_closedBall _ _).exists_isMaxOn
    (show X.Nonempty from ⟨0,mem_closedBall_self zero_le_one⟩) (u n).reg.cont
  refine ⟨z,hz,tendsto_atTop.2 fun C ↦ ?_⟩
  filter_upwards [hd.eventually (eventually_gt_atTop (∫ _ : ℂ, exp C ∂area))] with n hn
  by_contra! hx
  apply hn.not_ge
  rw [Solution.volumeOn,Measure.restrict_eq_self_of_ae_mem area_mem]
  refine integral_mono_ae (int_area (u n).reg.cont.rexp) (integrable_const _) ?_
  filter_upwards [area_mem] with x hxx
  exact exp_le_exp.mpr ((show (u n).u x ≤ (u n).u (z n) from hm n hxx).trans hx.le)

/-- **全圆周严格超临界时的面积有界性**　设 $`K_n\to K<0,h_n\to h>0` 分别在
闭盘及圆周上 $`C^1` 收敛，$`\sqrt{|K|}<h` 于整个圆周。任取对应原弱解列，
有 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem Converges.supercritical_area (cv : Converges u K h)
    (hh : ∀ x ∈ Y, √|K x| < h x) : BddAbove (range fun n ↦ (u n).volumeOn X) := by
  by_contra hu
  obtain ⟨σ,hσ,hd⟩ := unbounded_subsequence hu
  obtain ⟨z,hz,hb⟩ := peak_of_divergent_volume (u := u ∘ σ) hd
  obtain ⟨p,hp,τ,hτ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hz
  have hcv := cv.subseq (hσ.comp hτ)
  have hs : p ∈ S (u ∘ (σ ∘ τ)) :=
    ⟨hp,z ∘ τ,fun n ↦ hz _,ht,hb.comp hτ.tendsto_atTop⟩
  have hy := (blowup_location hcv hs).1
  have h₁ : p ∈ S₁ (u ∘ (σ ∘ τ)) K h :=
    ⟨hs,hy,(one_lt_div (sqrt_pos.mpr (abs_pos.mpr (cv.neg p hp).ne))).mpr (hh p hy)⟩
  exact not_bddAbove_of_tendsto_atTop (hd.comp hτ.tendsto_atTop)
    (disk_singleton_without_index hcv ⟨p,h₁⟩).1

/-- **全圆周严格超临界时的质量有界性**　设 $`K_n\to K<0,h_n\to h>0` 分别在
闭盘及圆周上 $`C^1` 收敛，$`\sqrt{|K|}<h` 于整个圆周。任取对应原弱解列，
存在 $`C` 使充分大的 $`n` 满足 $`\int_D e^{u_n}+B_n(X)\le C`。 -/
theorem Converges.supercritical_masses (cv : Converges u K h)
    (hh : ∀ x ∈ Y, √|K x| < h x) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (u n).volumeOn X + (u n).B X ≤ C := by
  obtain ⟨R,hR⟩ := cv.supercritical_area hh
  obtain ⟨_,M,_,hm,hb⟩ := cv.bounds
  refine ⟨R + M*R + 2*π,?_⟩
  filter_upwards [hb] with n hn
  have hv : (u n).volumeOn X ≤ R := hR (mem_range_self n)
  have ha := ((u n).compare_A hn.1 X).2.trans (mul_le_mul_of_nonneg_left hv hm)
  linarith only [hv,ha,(u n).balance]

/-- **紧参数集上的一致质量界**　给定紧集 $`I\subset[0,1]`。
系数 $`F_s,B_s` 分别在 $`[0,1]\times X` 和 $`[0,1]\times Y` 每点联合 $`C^1`。
若对每个 $`s\in I` 有 $`F_s<0` 于闭盘且 $`B_s>\sqrt{|F_s|}` 于圆周，
则存在 $`C` 使所有 $`s\in I` 及系数为 $`F_s,B_s|_Y` 的圆盘弱解
满足 $`\int_D e^u+B(X)\le C`。 -/
theorem compact_path_mass {I : Set ℝ} {F B : ℝ → Scalar} (hi : IsCompact I)
    (hsub : I ⊆ Icc 0 1)
    (hf : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ X, ContDiffAt ℝ 1 ↿F p)
    (hb : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Y, ContDiffAt ℝ 1 ↿B p)
    (hk : ∀ s ∈ I, ∀ x ∈ X, F s x < 0) (hh : ∀ s ∈ I, ∀ x ∈ Y, √|F s x| < B s x) :
    ∃ C : ℝ, ∀ s ∈ I, ∀ v : Solution, v.K = F s → EqOn v.h (B s) Y →
      v.volumeOn X + v.B X ≤ C := by
  by_contra! hu
  choose t ht v hK hh' hd using fun n : ℕ ↦ hu n
  obtain ⟨s,hs,σ,hσ,hlim⟩ := hi.tendsto_subseq ht
  have cv := converges_of_joint (u := v ∘ σ) hf hb (fun n ↦ hsub (ht (σ n))) (hsub hs)
    hlim (hk s hs) (fun x hx ↦ (sqrt_nonneg _).trans_lt (hh s hs x hx))
    (fun n ↦ hK (σ n)) (fun n ↦ hh' (σ n))
  obtain ⟨C,hC⟩ := cv.supercritical_masses (hh s hs)
  obtain ⟨n,hn,hn'⟩ := (hC.and ((tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).eventually
    (eventually_gt_atTop C))).exists
  exact hn.not_gt ((show C < σ n from hn').trans (hd (σ n)))

/-- **一般负曲率问题的有界质量绕数路径**　设 $`K,H` 在闭盘每点光滑，
$`K<0` 于闭盘，$`H>\sqrt{|K|}` 于圆周，$`c<a<2c`，
$`\nabla\Phi` 的圆周绕数非零。存在闭盘每点光滑的 $`G` 和常数 $`C`，对每个
$`s\in[0,1]`，有 $`K_s<0` 于闭盘，$`\sqrt{|K_s|}<H_s` 于圆周，
若 $`s>0` 则 $`\nabla\Phi_s` 在圆周无零点且绕数保持不变。
对每个 $`s\in[0,1]` 及每个对应弱解均有 $`\int_D e^u+B(X)\le C`。 -/
theorem exists_bounded_winding_path {c a : ℝ} (hca : c < a) (hac : a < 2 * c)
    (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x) (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x)
    (hk : ∀ x ∈ X, K x < 0) (hh : ∀ x ∈ Y, √|K x| < H x)
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    ∃ (G : Scalar) (C : ℝ), (∀ x ∈ X, ContDiffAt ℝ ∞ G x) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ X, pathK c a K G s x < 0) ∧
      (∀ x ∈ Y, √|pathK c a K G s x| < pathH c H s x) ∧
      (0 < s → (∀ x ∈ Y, ∇ (Phi (pathK c a K G s) (pathH c H s)) x ≠ 0) ∧
        boundaryWinding (∇ (Phi (pathK c a K G s) (pathH c H s))) =
          boundaryWinding (∇ (Phi K H))) ∧
      ∀ v : Solution, v.K = pathK c a K G s → EqOn v.h (pathH c H s) Y →
        v.volumeOn X + v.B X ≤ C := by
  obtain ⟨G,hG,h⟩ := exists_winding_path hca hac hK hH hk hh hw
  obtain ⟨C,hC⟩ := compact_path_mass (F := pathK c a K G) (B := pathH c H)
    isCompact_Icc (Subset.refl _)
    (fun p hp ↦ (pathK_smooth c a p.1 (hK p.2 hp.2) (hG p.2 hp.2)).of_le (by simp))
    (fun p hp ↦ (pathH_smooth c p.1 (hH p.2 (sphere_subset_closedBall hp.2))).of_le (by simp))
    (fun s hs ↦ (h s hs).1) (fun s hs ↦ (h s hs).2.1)
  exact ⟨G,C,hG,fun s hs ↦ ⟨(h s hs).1,(h s hs).2.1,(h s hs).2.2,hC s hs⟩⟩

end GeometricAnalysis.NegativeLiouville
end

