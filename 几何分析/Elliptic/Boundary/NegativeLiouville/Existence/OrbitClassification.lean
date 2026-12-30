module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitVanish
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitParameter
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitQuadratic
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.InitialBalance

set_option doc.verso true

/-!
# 保势路径退化端点的完整分类
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a c : ℝ} {K H G : Scalar}

/-- **常负曲率与超临界常边界曲率的圆盘弱解分类**　设 $`c<a<2c`，$`s` 为
$`K=a^2-2ac`、$`h|_Y=c` 的原标量弱解。存在 $`|x|<1` 使
$`u_s(z)=U_x(z)` 对所有 $`z\in X` 成立。 -/
theorem Solution.constant_classification (s : Solution) (hca : c < a) (hac : a < 2*c)
    (hk : s.K = fun _ ↦ a^2-2*a*c) (hh : EqOn s.h (fun _ ↦ c) Y) :
    ∃ x : ℂ, ‖x‖ < 1 ∧ EqOn s.u (orbitProfile c a x) X := by
  obtain ⟨ht,hi,hb,hs⟩ := s.orbit_stress hca hac hk hh
  have hp : ∀ z ∈ X, 0 < invFactor s.u z := fun _ _ ↦ exp_pos _
  have he := orbit_stress_zero ht hp hi hb hs
  obtain ⟨x,hx,hu⟩ := orbit_of_quadratic s hca hac hk hh
    (quadratic_of_stress ht.cont (fun z hz ↦ hp z (ball_subset_closedBall hz)) hi he)
  exact ⟨x,hx,fun z hz ↦ hu z hz⟩

/-- **零参数不动点集的双向刻画**　若 $`c<a<2c` 且 $`K,G,H` 在闭盘各点附近为
$`C^1`，则对每个 $`w\in C(X)`，$`T_0(w)=w` 当且仅当存在 $`|x|<1`
使 $`w=U_x` 在闭盘上成立。 -/
theorem initial_fixed_iff (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H) (w : DiskFunction) :
    generalOperator c a hK hG hH 0 w = w ↔
      ∃ x : ℂ, ‖x‖ < 1 ∧ EqOn (diskExtension w) (orbitProfile c a x) X := by
  obtain ⟨hk,hh,_⟩ := path_endpoints c a K H G
  constructor
  · intro hw
    obtain ⟨s,hk',hh',hu⟩ := general_solution hK hG hH (h := pathH c H 0) (fun _ _ ↦ rfl) hw
    obtain ⟨x,hx,h⟩ := s.constant_classification hca hac (hk'.trans hk)
      (by rw [hh',hh];exact fun _ _ ↦ rfl)
    exact ⟨x,hx,hu.symm.trans h⟩
  rintro ⟨x,hx,hu⟩
  obtain ⟨s,hk',hh',hs,_⟩ := initial_solution hca hac hx
  obtain ⟨h₁,h₂⟩ := diskPath_eqOn (restrictTest_on hK) (restrictTest_on hG)
    (restrictTest_on hH) c a 0
  rw [hk,← hk'] at h₁
  rw [hh,← hh'] at h₂
  exact fixed_of_solution s h₁ (h₂.mono sphere_subset_closedBall) (by rw [hs];exact hu.symm)

/-- **基准轨道上的一阶平衡与向量零点等价**　设 $`c<a<2c`、$`|x|<1`，
$`K,G,H` 在闭盘各点附近为 $`C^1`，$`H` 在开盘调和。若原解 $`s` 满足
$`u_s=U_x` 于闭盘，则 $`M(x)=0` 当且仅当对所有 $`w\in\mathbb C` 有
$`B_s(w)=0`。 -/
theorem initialVector_zero_iff (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1))
    {x : ℂ} (hx : ‖x‖ < 1) (s : Solution) (hu : EqOn s.u (orbitProfile c a x) X) :
    initialVector c a K G H x = 0 ↔ ∀ w, initialResidual K G H s w = 0 := by
  obtain ⟨v,_,_,hv,hB,hA⟩ := initial_solution hca hac hx
  have he : EqOn s.u v.u X := by rw [hv];exact hu
  have hq := initialResidual_eq hca hac hK hG hH hhar hx s
    (fun z hz ↦ by rw [he (sphere_subset_closedBall hz),hB z hz])
    (fun b hb ↦ by
      refine Eq.trans ?_ (hA b hb)
      refine integral_congr_ae ?_
      filter_upwards [area_mem] with z hz
      rw [he hz])
  constructor
  · intro heq w
    have h₁ : initialComponent c a K G H 1 x = 0 := congrArg Complex.re heq
    have h₂ : initialComponent c a K G H Complex.I x = 0 := congrArg Complex.im heq
    obtain ⟨r,l,rfl⟩ := initialField_span hx w
    rw [initialResidual_combine hK hG hH,hq,hq,h₁,h₂]
    ring
  intro hr
  have h₁ : 0 < 1-‖x‖^2 := by nlinarith [norm_nonneg x]
  have h₂ : 0 < a := by linarith
  have hz (w : ℂ) : initialComponent c a K G H w x = 0 :=
    (mul_eq_zero.mp ((hq w).symm.trans (hr _))).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (by positivity)) h₁.ne')
  exact Complex.ext (hz 1) (hz Complex.I)

end GeometricAnalysis.NegativeLiouville
end

