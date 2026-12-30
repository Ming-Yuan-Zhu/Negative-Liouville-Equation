module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.SliceFamily
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.LinearOperatorJoint
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitDegree

set_option doc.verso true

/-!
# 真实不动点到基准轨道的线性距离界
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {c a : ℝ} {K G H : Scalar} {u : DiskFunction}

/-- **四点归一化的连续性**　$`P:C(X)\to\mathbb R^2` 连续。 -/
theorem orbitSlice_continuous : Continuous orbitSlice := by
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  obtain ⟨_,h,_⟩ := orbitSlice_derivative u
  exact h.hasFDerivAt.continuousAt

/-- **零参数附近的残差估计**　设 $`c<a<2c`，$`K,G,H` 在闭盘各点附近为
$`C^1`，且 $`T_0(u)=u`。令 $`R(v)=-2\log q_{P(v)}`。
存在 $`d>0`，使任意充分靠近 $`u` 的 $`v\in C(X)` 都满足
$`d\|v-R(v)\|_\infty\le\|v-T_0(v)\|_\infty`。 -/
theorem initial_slice_bound (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hu : generalOperator c a hK hG hH 0 u = u) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ v in 𝓝 u,
      d * ‖v-sliceFamily hca hac (orbitSlice v)‖ ≤ ‖v-generalOperator c a hK hG hH 0 v‖ := by
  obtain ⟨hk,hb⟩ := diskPath_eqOn (restrictTest_on hK) (restrictTest_on hG)
    (restrictTest_on hH) c a 0
  obtain ⟨hk',hb',_⟩ := path_endpoints c a K H G
  rw [hk'] at hk
  rw [hb'] at hb
  have hh := hb.mono sphere_subset_closedBall
  have he := sliceFamily_reconstruct hca hac hk hh hu
  obtain ⟨d,hd,h⟩ := constant_slice_estimate hca hac hk hh hu
  have ht : Tendsto (fun v ↦ (v,sliceFamily hca hac (orbitSlice v))) (𝓝 u) (𝓝 (u,u)) := by
    have ht' := (sliceFamily hca hac).continuous.comp orbitSlice_continuous
    simpa only [Function.comp_apply,id_eq,he] using
      (continuous_id.prodMk ht').tendsto u
  refine ⟨d,hd,?_⟩
  filter_upwards [ht.eventually h] with v hv
  let w := sliceFamily hca hac (orbitSlice v)
  let T := generalOperator c a hK hG hH 0
  change d * ‖v-w‖ ≤ ‖(v-T v)-(w-T w)‖ + ‖orbitSlice v-orbitSlice w‖ at hv
  have hw : T w = w := sliceFamily_fixed hca hac hK hG hH _
  have hp : orbitSlice w = orbitSlice v := orbitSlice_family hca hac _
  rw [hw,hp,sub_self,sub_self,sub_zero,norm_zero,add_zero] at hv
  exact hv

/-- **移动参数的局部距离估计**　若 $`c<a<2c`，$`K,G,H` 在闭盘各点附近为
$`C^1` 且 $`T_0(u)=u`，则存在 $`C>0`，使所有充分靠近 $`(0,u)` 的
$`(t,v)` 满足
$`\|v-R(v)\|_\infty\le C(|t|+\|v-T_t(v)\|_\infty)`，其中 $`R(v)=-2\log q_{P(v)}`。 -/
theorem initial_perturbation_bound (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hu : generalOperator c a hK hG hH 0 u = u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ × DiskFunction in 𝓝 (0,u),
      ‖p.2 - sliceFamily hca hac (orbitSlice p.2)‖ ≤
      C * (|p.1| + ‖p.2 - generalOperatorFamily c a hK hG hH p‖) := by
  let F := generalOperatorFamily c a hK hG hH
  have hc : ContDiffAt ℝ 1 F (0,u) := (curvatureOperator_diskPath_initial hca hac
    (restrictTest hK) (restrictTest hG) (restrictTest hH) u).of_le (by simp)
  obtain ⟨L,W,hW,hl⟩ := hc.exists_lipschitzOnWith
  obtain ⟨d,hd,h⟩ := initial_slice_bound hca hac hK hG hH hu
  refine ⟨((L:ℝ)+1)/d,by positivity,?_⟩
  have ht : Tendsto (fun p : ℝ × DiskFunction ↦ ((0:ℝ),p.2)) (𝓝 (0,u)) (𝓝 (0,u)) :=
    (continuous_const.prodMk continuous_snd).tendsto _
  filter_upwards [hW,ht.eventually hW, (continuous_snd.tendsto ((0:ℝ),u)).eventually h]
    with p hp hp' he
  have hf := hl.dist_le_mul p hp (0,p.2) hp'
  rw [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,max_eq_left (abs_nonneg _),
    dist_eq_norm] at hf
  have hh := (norm_sub_le_norm_sub_add_norm_sub p.2 (F p) (F (0,p.2))).trans
    (add_le_add le_rfl hf)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ d]
  refine (he.trans hh).trans ?_
  change ‖p.2 - F p‖ + L * |p.1| ≤ ((L:ℝ)+1) * (|p.1| + ‖p.2 - F p‖)
  linarith only [abs_nonneg p.1,mul_nonneg L.coe_nonneg (norm_nonneg (p.2 - F p))]

/-- **紧集上的一致轨道距离估计**　设 $`c<a<2c`，$`K,G,H` 在闭盘各点附近为
$`C^1`。对任意紧集 $`A\subset C(X)`，存在 $`C>0`，使所有充分小的 $`|t|`
及所有 $`v\in A` 满足
$`\|v-R(v)\|_\infty\le C(|t|+\|v-T_t(v)\|_\infty)`，其中 $`R(v)=-2\log q_{P(v)}`。 -/
theorem compact_perturbation_bound (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H) {A : Set DiskFunction} (hc : IsCompact A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ A,
      ‖v - sliceFamily hca hac (orbitSlice v)‖ ≤
        C * (|t| + ‖v - generalOperator c a hK hG hH t v‖) := by
  let F := generalOperatorFamily c a hK hG hH
  let R := fun v ↦ sliceFamily hca hac (orbitSlice v)
  let f := fun p : ℝ × DiskFunction ↦ ‖p.2-R p.2‖
  let g := fun p : ℝ × DiskFunction ↦ |p.1| + ‖p.2-F p‖
  have hf : Continuous f :=
    (continuous_snd.sub (((sliceFamily hca hac).continuous.comp orbitSlice_continuous).comp
      continuous_snd)).norm
  have hg : Continuous g := continuous_fst.abs.add (continuous_snd.sub F.continuous).norm
  have h (v : DiskFunction) : ∃ C : ℝ, ∀ᶠ p in 𝓝 ((0:ℝ),v), f p ≤ C * g p := by
    by_cases h₀ : F (0,v) = v
    · obtain ⟨C,_,hh⟩ := initial_perturbation_bound hca hac hK hG hH h₀
      exact ⟨C,hh⟩
    have hp : 0 < g (0,v) := add_pos_of_nonneg_of_pos (abs_nonneg _)
      (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h₀)))
    obtain ⟨C,hC⟩ := exists_gt (f (0,v) / g (0,v))
    exact ⟨C,(hf.continuousAt.eventually_lt
      (continuousAt_const.mul hg.continuousAt) ((div_lt_iff₀ hp).mp hC)).mono fun _ hv ↦ hv.le⟩
  have hu : ∀ᶠ p : (ℝ × ℝ) × DiskFunction in
      ((atTop : Filter ℝ) ×ˢ 𝓝 0) ×ˢ 𝓝ˢ A,
      f (p.1.2,p.2) ≤ p.1.1 * g (p.1.2,p.2) := by
    rw [hc.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro v _
    obtain ⟨C,hC⟩ := h v
    have ht : Tendsto (fun p : (ℝ × ℝ) × DiskFunction ↦ (p.1.2,p.2))
        (((atTop : Filter ℝ) ×ˢ 𝓝 0) ×ˢ 𝓝 v) (𝓝 (0,v)) :=
      (tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd
    filter_upwards [ht.eventually hC,
      (tendsto_fst.comp tendsto_fst).eventually (eventually_ge_atTop C)] with p hp hle
    exact hp.trans (mul_le_mul_of_nonneg_right hle (add_nonneg (abs_nonneg _) (norm_nonneg _)))
  obtain ⟨C,hC,hv⟩ := ((eventually_gt_atTop 0).and hu.curry.curry).exists
  exact ⟨C,hC,hv.mono fun t ht ↦ ht.self_of_nhdsSet⟩

/-- **非零绕数路径上全部不动点的线性距离界**　设 $`c<a<2c`，
$`K,H` 在闭盘各点光滑，$`H` 在开盘调和，$`K<0` 于闭盘，
$`H>\sqrt{|K|}` 于单位圆且 $`\operatorname{wind}_Y\nabla\Phi\ne0`。
存在闭盘附近光滑的修正 $`G`，在圆周附近等于规定的修正项，使 $`K_t<0`
于 $`0\le t\le1` 的闭盘。正参数不动点集的闭包紧，且存在 $`C>0`，
使一切充分小正参数 $`t` 及所有不动点 $`T_t(v)=v` 满足
$`\|v-R(v)\|_\infty\le Ct`，其中 $`R(v)=-2\log q_{P(v)}`
满足 $`T_0(R(v))=R(v)`、$`P(R(v))=P(v)`。 -/
theorem winding_slice_distance (hca : c < a) (hac : a < 2*c)
    (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x) (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x)
    (hk : ∀ p ∈ X, K p < 0) (hh : ∀ p ∈ Y, √|K p| < H p)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1))
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    let h₁ : Test K := fun x hx ↦ (hK x hx).of_le (by simp)
    let h₂ : Test H := fun x hx ↦ (hH x hx).of_le (by simp)
    ∃ (G : Scalar) (hG : ∀ x ∈ X, ContDiffAt ℝ ∞ G x),
      (∀ x ∈ Y, G =ᶠ[𝓝 x] pathCorrection c a K H) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ X, pathK c a K G t z < 0) ∧
      let F := generalOperatorFamily c a h₁ (fun x hx ↦ (hG x hx).of_le (by simp)) h₂
      IsCompact (closure {w | ∃ r ∈ Ioc (0:ℝ) 1, F (r,w) = w}) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v, F (t,v) = v →
        let w := sliceFamily hca hac (orbitSlice v)
        F (0,w) = w ∧ orbitSlice w = orbitSlice v ∧ ‖v-w‖ ≤ C*t := by
  intro h₁ h₂
  obtain ⟨G,hG,hg,hn,hc,_⟩ := winding_localization hca hac hK hH hk hh hhar hw
  let h₃ : Test G := fun x hx ↦ (hG x hx).of_le (by simp)
  obtain ⟨C,hC,h⟩ := compact_perturbation_bound hca hac h₁ h₃ h₂ hc
  refine ⟨G,hG,hg,hn,hc,C,hC,?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht ht' ht''
  intro v hv
  refine ⟨sliceFamily_fixed hca hac h₁ h₃ h₂ _,orbitSlice_family hca hac _,?_⟩
  have he := ht v (subset_closure ⟨t,⟨ht',le_of_lt ht''⟩,hv⟩)
  change generalOperator c a h₁ h₃ h₂ t v = v at hv
  rw [hv,sub_self,norm_zero,add_zero,abs_of_pos ht'] at he
  exact he

end GeometricAnalysis.NegativeLiouville
end

