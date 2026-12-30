module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.SliceDistance

set_option doc.verso true

/-!
# 常数据曲率算子的核与二维轨道参数
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open Asymptotics
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **可提升直线方向属于导数的像**　设 $`f:E\to V` 在 $`x` 可微，导数 $`A`
的像闭。设 $`y\in V`，$`\gamma(t)\to x` 当 $`t\to0^+`，
且此时 $`\gamma(t)-x=O(t)`，对充分小正数 $`t` 有
$`f(\gamma(t))-f(x)=ty`。则存在 $`v\in E` 使 $`Av=y`。 -/
theorem derivative_range_of_line {f : E → V} {x : E} {A : E →L[ℝ] V}
    (hf : HasFDerivAt f A x) (hc : IsClosed (range A)) {γ : ℝ → E} {y : V}
    (ht : Tendsto γ (𝓝[>] 0) (𝓝 x))
    (hb : (fun t ↦ γ t - x) =O[𝓝[>] 0] fun t ↦ t)
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, f (γ t) - f x = t • y) :
    ∃ v, A v = y := by
  have hh : (fun t ↦ f (γ t) - f x - A (γ t - x)) =o[𝓝[>] 0] fun t ↦ t :=
    ((hasFDerivAt_iff_isLittleO.mp hf).comp_tendsto ht).trans_isBigO hb
  have hm : Tendsto (fun t : ℝ ↦ A (t⁻¹ • (γ t - x))) (𝓝[>] 0) (𝓝 y) := by
    have h := (tendsto_const_nhds (x := y)).sub hh.tendsto_inv_smul_nhds_zero
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin,he] with t ht' ht''
    have hn : t ≠ 0 := (show 0 < t from ht').ne'
    rw [ht'',smul_sub,inv_smul_smul₀ hn,sub_sub_cancel,map_smul]
  exact hc.mem_of_tendsto hm (Eventually.of_forall fun t ↦ mem_range_self _)

/-- **不动点族的参数微分刻画整个核**　设 $`E` 为实 Banach 空间，$`V` 为实赋范空间，
$`F:E\to E,P:E\to V` 在 $`x` 严格可微，导数 $`L,J` 中 $`L` 紧。
若 $`Lv=v,Jv=0` 仅有零解，$`U:V\to E` 连续，且 $`F\circ U=U`，
$`P\circ U=I`，$`U(Px)=x`，则对每个 $`b\in V` 存在唯一
$`v\in E` 满足 $`Lv=v,Jv=b`。 -/
theorem compact_slice_tangent [CompleteSpace E] {L : E →L[ℝ] E} {J : E →L[ℝ] V}
    {F : E → E} {P : E → V} {x : E} (hF : HasStrictFDerivAt F L x)
    (hP : HasStrictFDerivAt P J x) (hL : IsCompactOperator L)
    (hj : ∀ v, L v = v → J v = 0 → v = 0) (U : C(V,E))
    (hu : ∀ p, F (U p) = U p) (hp : ∀ p, P (U p) = p) (hx : U (P x) = x) (b : V) :
    ∃! v, L v = v ∧ J v = b := by
  let A := (ContinuousLinearMap.id ℝ E - L).prod J
  let f := fun u ↦ (u-F u,P u)
  have hf : HasFDerivAt f A x :=
    ((hasFDerivAt_id x).sub hF.hasFDerivAt).prodMk hP.hasFDerivAt
  obtain ⟨d,hd,h⟩ := compact_slice_bound hL J hj
  have ha : ∃ K, AntilipschitzWith K A := by
    refine antilipschitzWith_iff_exists_mul_le_norm.mpr ⟨d/2,by positivity,?_⟩
    intro v
    change d/2 * ‖v‖ ≤ ‖(v-L v,J v)‖
    rw [Prod.norm_def]
    linarith only [h v,le_max_left ‖v-L v‖ ‖J v‖,le_max_right ‖v-L v‖ ‖J v‖]
  obtain ⟨_,ha⟩ := ha
  let γ := fun t : ℝ ↦ U (P x + t • b)
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
    have h₀ : γ 0 = x := by simp [γ,hx]
    exact h₀ ▸ ((show Continuous γ from by unfold γ;fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)))
  have h₀ : F x = x := by simpa only [hx] using hu (P x)
  have hb : (fun t ↦ γ t - x) =O[𝓝[>] 0] fun t ↦ t := by
    obtain ⟨r,hr,hh⟩ := compact_slice_local hF hP hL hj
    refine isBigO_iff.mpr ⟨‖b‖/r,?_⟩
    filter_upwards [(hγ.prodMk_nhds (tendsto_const_nhds (x := x))).eventually hh] with t ht
    simp only [γ,hu,h₀,hp,sub_self,norm_zero,zero_add,add_sub_cancel_left,norm_smul] at ht
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm _ r,mul_comm ‖b‖]
    exact ht
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, f (γ t) - f x = t • ((0:E),b) := by
    refine Eventually.of_forall fun t ↦ ?_
    ext <;> simp [f,γ,hu,h₀,hp]
  obtain ⟨v,hv⟩ := derivative_range_of_line hf (ha.isClosed_range A.uniformContinuous) hγ hb he
  change (v-L v,J v) = ((0:E),b) at hv
  refine ⟨v,⟨(sub_eq_zero.mp (Prod.mk.inj hv).1).symm,(Prod.mk.inj hv).2⟩,?_⟩
  rintro w ⟨hw,hw'⟩
  apply ha.injective
  change (w-L w,J w) = (v-L v,J v)
  rw [hw,hw',sub_self,hv]

/-- **零参数曲率算子在全部基准解上的二维核**　设 $`c<a<2c`，
$`K,G,H` 在闭盘各点附近为 $`C^1`，$`u\in C(X)` 满足 $`T_0(u)=u`。
记 $`L=DT_0(u),J=DP(u)`。这两个导数均为严格微分，$`L` 紧，
且 $`J:\ker(I-L)\to\mathbb R^2` 为线性同构。 -/
theorem initial_operator_kernel {c a : ℝ} {K G H : Scalar} {u : DiskFunction}
    (hca : c < a) (hac : a < 2*c) (hK : Test K) (hG : Test G) (hH : Test H)
    (hu : generalOperator c a hK hG hH 0 u = u) :
    let F := generalOperator c a hK hG hH 0
    ∃ (L : DiskFunction →L[ℝ] DiskFunction) (J : DiskFunction →L[ℝ] (ℝ × ℝ)),
      HasStrictFDerivAt F L u ∧ HasStrictFDerivAt orbitSlice J u ∧
      IsCompactOperator L ∧ (∀ p : ℝ × ℝ, ∃! v, L v = v ∧ J v = p) ∧
      Module.finrank ℝ (LinearMap.ker
        ((ContinuousLinearMap.id ℝ DiskFunction - L).toLinearMap)) = 2 := by
  intro F
  obtain ⟨hk,hb⟩ := diskPath_eqOn (restrictTest_on hK) (restrictTest_on hG)
    (restrictTest_on hH) c a 0
  obtain ⟨hk',hb',_⟩ := path_endpoints c a K H G
  rw [hk'] at hk
  rw [hb'] at hb
  have hh := hb.mono sphere_subset_closedBall
  obtain ⟨L,J,hL,hJ,hc,h⟩ := constant_derivative_slice hca hac hk hh hu
  have he := sliceFamily_reconstruct hca hac hk hh hu
  have ht := compact_slice_tangent (F := F) hL hJ hc h (sliceFamily hca hac)
    (sliceFamily_fixed hca hac hK hG hH) (orbitSlice_family hca hac) he
  refine ⟨L,J,hL,hJ,hc,ht,?_⟩
  let N := LinearMap.ker ((ContinuousLinearMap.id ℝ DiskFunction - L).toLinearMap)
  let B := J.toLinearMap.comp N.subtype
  have hv (v : N) : L v = v :=
    (sub_eq_zero.mp (show v.val - L v = 0 from v.property)).symm
  have hbij : Function.Bijective B := by
    constructor
    · intro x y hxy
      exact Subtype.ext ((ht (B y)).unique ⟨hv x,hxy⟩ ⟨hv y,rfl⟩)
    intro p
    obtain ⟨x,⟨hx,hp⟩,_⟩ := ht p
    exact ⟨⟨x,show x-L x = 0 from sub_eq_zero.mpr hx.symm⟩,hp⟩
  exact (LinearEquiv.ofBijective B hbij).finrank_eq.trans (by
    rw [Module.finrank_prod,Module.finrank_self])

end GeometricAnalysis.NegativeLiouville
end

