module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.InitialVector

set_option doc.verso true

/-!
# 一阶矩零点对应的基准解
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {c a : ℝ} {K G H : Scalar} {x : ℂ}

/-- **基准解的共形轨道**　取 $`c<a<2c, |x|<1`，在闭盘上置
$`U_x(z)=-2\log q_{2ac-a^2,c}(m_x(z))+2\log J_x(z)`。 -/
@[expose] def orbitProfile (c a : ℝ) (x z : ℂ) :=
  -2 * log (baseFactor (2*a*c-a^2) c (mob x z)) + 2 * log (jac x z)

/-- **自同构族的双测度表示**　设 $`c<a<2c` 且 $`|x|<1`。存在常系数
$`K=a^2-2ac,h=c` 的原弱解 $`s` 满足 $`u_s=U_x`，其边界密度为 $`J_x/(a-c)`，且对闭盘上
每个连续函数 $`b` 有 $`\int_D b e^{u_s}=\int_D f_{c,a}(b\circ m_{-x})`。 -/
theorem initial_solution (hca : c < a) (hac : a < 2*c) (hx : ‖x‖ < 1) :
    ∃ s : Solution, s.K = (fun _ ↦ a^2-2*a*c) ∧ s.h = (fun _ ↦ c) ∧
      s.u = orbitProfile c a x ∧ (∀ z ∈ Y, exp (s.u z / 2) = jac x z / (a-c)) ∧
      ∀ b : Scalar, ContinuousOn b X →
        (∫ z, b z * exp (s.u z) ∂area) =
          ∫ z, initialDensity c a z * b (mob (-x) z) ∂area := by
  obtain ⟨hc,ht,hd,hs,hf⟩ := initial_parameters hca hac
  obtain ⟨u,hk,hh,hu⟩ := constant_solution ht.le hc hd
  obtain ⟨s,hK,hH,hU⟩ := pulled_solution u hx
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · rw [hK,hk,neg_sub]
    rfl
  · rw [hH,hh]
    rfl
  · funext z
    rw [hU,pulled,hu]
    rfl
  · intro z hz
    simp only [hU,pulled,hu]
    have he : baseFactor (2*a*c-a^2) c (mob x z) = a-c := by
      rw [baseFactor,mem_sphere_zero_iff_norm.mp (mob_Y hx hz),hs]
      ring
    rw [he,show (-2 * log (a-c) + 2 * log (jac x z))/2 =
      log (jac x z) - log (a-c) by ring,exp_sub,exp_log (jac_pos hx (sphere_subset_closedBall hz)),
      exp_log (sub_pos.mpr hca)]
  intro b hb
  have hn : ‖-x‖ < 1 := by rwa [norm_neg]
  have hm : ContinuousOn (mob (-x)) X := fun z hz ↦
    (mob_reg hn z hz).continuousAt.continuousWithinAt
  refine Eq.trans ?_ (mob_area hx (f := fun z ↦ initialDensity c a z * b (mob (-x) z))
    (hf.mul (hb.comp hm (fun _ hz ↦ mob_X hn hz))))
  refine integral_congr_ae ?_
  filter_upwards [area_mem] with z hz
  rw [hU,exp_pulled u hx hz,hu,mob_inv hx hz,initialDensity]
  ring

/-- **重参数化方向的生成性**　若 $`|x|<1`，则每个 $`w\in\mathbb C` 可写作
$`r I_x 1+s I_x i`，其中 $`r,s\in\mathbb R`。 -/
theorem initialField_span (hx : ‖x‖ < 1) (w : ℂ) :
    ∃ r s : ℝ, w = r • initialField x 1 + s • initialField x Complex.I := by
  let T : ℂ →ₗ[ℝ] ℂ :=
    { toFun := initialField x
      map_add' := by intro u v; simp only [initialField,star_add]; ring
      map_smul' := by
        intro t u
        change initialField x (t • u) = t • initialField x u
        simp only [initialField,star_smul,star_trivial]
        simp only [Complex.real_smul]
        ring }
  have hinj : Function.Injective T := by
    intro v z he
    have h := congrArg (fun w ↦ kwField w x) he
    change kwField (initialField x v) x = kwField (initialField x z) x at h
    rw [kwField_initialField,kwField_initialField] at h
    exact smul_right_injective ℂ (by nlinarith [norm_nonneg x] : -(1-‖x‖^2) ≠ 0) h
  obtain ⟨v,rfl⟩ := LinearMap.surjective_of_injective hinj w
  refine ⟨v.re,v.im,?_⟩
  have he : v.re • (1:ℂ) + v.im • Complex.I = v := by simp
  exact (congrArg T he.symm).trans (by rw [map_add,map_smul,map_smul]; rfl)

/-- **圆盘共形场关于参数的实线性**　任取 $`u,v,z\in\mathbb C,r,s\in\mathbb R`，
$`V_{ru+sv}(z)=r V_u(z)+s V_v(z)`。 -/
theorem kwField_combine (r s : ℝ) (u v z : ℂ) :
    kwField (r • u + s • v) z = r • kwField u z + s • kwField v z := by
  simp only [kwField,star_add,star_smul,star_trivial]
  simp only [Complex.real_smul]
  ring

end GeometricAnalysis.NegativeLiouville
end

