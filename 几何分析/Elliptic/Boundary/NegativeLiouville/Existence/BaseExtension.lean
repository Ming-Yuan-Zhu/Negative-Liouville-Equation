module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.WindingDegree

set_option doc.verso true

/-!
# 从圆盘内的移动迹极限恢复边界绕数
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

variable {F V : ℂ → ℂ}

/-- **从序列边界值拼接闭盘连续映射**　设 $`F:D\to\mathbb C,V:Y\to\mathbb C`
分别连续，对每个 $`p\in Y` 及每列 $`a_n\in D`，若 $`a_n\to p` 则
$`F(a_n)\to V(p)`。则存在闭盘连续映射 $`G`，满足 $`G=F` 于开盘且
$`G=V` 于圆周。 -/
theorem trace_extension_continuous (hf : ContinuousOn F (ball 0 1))
    (hv : ContinuousOn V Y) (ht : ∀ p ∈ Y, ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ < 1) →
      Tendsto a atTop (𝓝 p) → Tendsto (fun n ↦ F (a n)) atTop (𝓝 (V p))) :
    ∃ G : ℂ → ℂ, ContinuousOn G X ∧ EqOn G F (ball 0 1) ∧ EqOn G V Y := by
  classical
  let D := ball (0:ℂ) 1
  let G := D.piecewise F V
  have he : EqOn G F D := D.piecewise_eqOn F V
  have hb : EqOn G V Y := (D.piecewise_eqOn_compl F V).mono <|
    fun _ hz ↦ Set.disjoint_left.mp sphere_disjoint_ball hz
  refine ⟨G,?_,he,hb⟩
  have hX : X = D ∪ Y := ball_union_sphere.symm
  intro p hp
  rw [hX] at hp ⊢
  rcases hp with hp|hp
  · exact ((hf.congr he).continuousAt (isOpen_ball.mem_nhds hp)).continuousWithinAt
  refine ContinuousWithinAt.union ?_ ((hv.congr hb) p hp)
  change Tendsto G (𝓝[D] p) (𝓝 (G p))
  rw [hb hp]
  refine tendsto_of_seq_tendsto ?_
  intro a ha
  obtain ⟨ha',hm⟩ := tendsto_nhdsWithin_iff.mp ha
  let b := fun n ↦ if a n ∈ D then a n else 0
  have hba : b =ᶠ[atTop] a := hm.mono fun n hn ↦ ite_eq_left hn
  have hbd (n : ℕ) : ‖b n‖ < 1 := by
    unfold b
    split_ifs with h
    · exact mem_ball_zero_iff.mp h
    · simp
  refine (ht p hp b hbd (ha'.congr' hba.symm)).congr' ?_
  filter_upwards [hba,hm] with n hn hn'
  rw [hn,Function.comp_apply,he hn']

/-- **由边界序列迹的非零绕数得到开盘零点**　设 $`F:D\to\mathbb C`、
$`V:Y\to\mathbb C` 连续。对每个 $`p\in Y` 及每列 $`a_n\in D` 朝 $`p` 收敛者，
若 $`F(a_n)\to V(p)`，且 $`\operatorname{wind}_Y V\ne0`，则存在
$`z\in D` 满足 $`F(z)=0`。 -/
theorem trace_extension_zero (hf : ContinuousOn F (ball 0 1))
    (hv : ContinuousOn V Y) (ht : ∀ p ∈ Y, ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ < 1) →
      Tendsto a atTop (𝓝 p) → Tendsto (fun n ↦ F (a n)) atTop (𝓝 (V p)))
    (hw : boundaryWinding V ≠ 0) : ∃ z ∈ ball (0:ℂ) 1, F z = 0 := by
  obtain ⟨G,hG,he,hb⟩ := trace_extension_continuous hf hv ht
  obtain ⟨z,hz,h⟩ := exists_zero_of_winding hG ((boundaryWinding_congr hb).trans_ne hw)
  exact ⟨z,hz,(he hz).symm.trans h⟩

/-- **径向缩小圆上的一致迹极限**　设 $`F:D\to\mathbb C,V:Y\to\mathbb C`
连续。若对每个 $`p\in Y` 和每列 $`a_n\in D` 趋于 $`p` 者均有
$`F(a_n)\to V(p)`，则 $`r\to1^-` 时 $`z\mapsto F(rz)` 在圆周上一致趋于 $`V`。 -/
theorem trace_extension_uniform (hf : ContinuousOn F (ball 0 1))
    (hv : ContinuousOn V Y) (ht : ∀ p ∈ Y, ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ < 1) →
      Tendsto a atTop (𝓝 p) → Tendsto (fun n ↦ F (a n)) atTop (𝓝 (V p))) :
    TendstoUniformlyOn (fun (r : ℝ) z ↦ F (r • z)) V (𝓝[<] 1) Y := by
  obtain ⟨G,hG,he,hb⟩ := trace_extension_continuous hf hv ht
  have hc := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hG
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1:ℝ) hδ)] with r hr hr' hrδ
  intro z hz
  have h₀ : 0 < r := hr
  have h₁ : r • z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg h₀.le,mem_sphere_zero_iff_norm.mp hz,mul_one]
    exact hr')
  rw [← hb hz,← he h₁]
  refine hd z (sphere_subset_closedBall hz) _ (ball_subset_closedBall h₁) ?_
  rw [dist_comm,dist_eq_norm,show r • z - z = (r-1) • z by rw [sub_smul,one_smul],
    norm_smul,mem_sphere_zero_iff_norm.mp hz,mul_one,← dist_eq_norm]
  exact mem_ball.mp hrδ

/-- **充分靠近圆周的内圈具有相同绕数**　设 $`F:D\to\mathbb C,V:Y\to\mathbb C`
连续。若对每个 $`p\in Y` 及每列 $`a_n\in D` 趋于 $`p` 者有
$`F(a_n)\to V(p)`，且 $`\operatorname{wind}_Y V\ne0`，则存在 $`0<r_0<1`，
使每个 $`r_0<r<1` 皆满足 $`\operatorname{wind}_{z\in Y} F(rz)=\operatorname{wind}_Y V`
且 $`F(rz)\ne0` 对每个 $`z\in Y` 成立。 -/
theorem trace_extension_winding (hf : ContinuousOn F (ball 0 1))
    (hv : ContinuousOn V Y) (ht : ∀ p ∈ Y, ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ < 1) →
      Tendsto a atTop (𝓝 p) → Tendsto (fun n ↦ F (a n)) atTop (𝓝 (V p)))
    (hw : boundaryWinding V ≠ 0) :
    ∃ r₀ ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo r₀ 1,
      boundaryWinding (fun z ↦ F (r • z)) = boundaryWinding V ∧ ∀ z ∈ Y, F (r • z) ≠ 0 := by
  have hc : ∀ᶠ r : ℝ in 𝓝[<] 1, ContinuousOn (fun z ↦ F (r • z)) Y := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),
      self_mem_nhdsWithin] with r hr hr'
    refine hf.comp (f := fun z ↦ r • z) (by fun_prop) ?_
    intro z hz
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (show 0 < r from hr).le,
      mem_sphere_zero_iff_norm.mp hz,mul_one]
    exact hr'
  have h := eventually_winding_eq hv (boundaryWinding_regular hw).2 hc
    (trace_extension_uniform hf hv ht)
  obtain ⟨a,ha,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  exact ⟨max a (1/2),⟨lt_max_of_lt_right (by norm_num),max_lt ha (by norm_num)⟩,
    fun _ hr ↦ hs ⟨(le_max_left _ _).trans_lt hr.1,hr.2⟩⟩

end GeometricAnalysis.NegativeLiouville
end

