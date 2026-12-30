import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence

/-!
# 单位圆盘上的负高斯曲率方程

X 是闭圆盘，Y 是单位圆周。边界上的曲率比为 𝔇 = h / √|K|。
在 VS Code 中将光标移到定理名上可查看完整声明。
-/

open GeometricAnalysis.NegativeLiouville

/- 定理一  存在性
K 在 X 上光滑且严格负，h 在 Y 上光滑，𝔇 > 1。
令 H 为 h 的调和延拓，Φ = H + √(H² + K)。
若 ∇Φ 在 Y 上绕原点的绕数非零，则给定 K 和 h 的方程有经典解。 -/
#check exists_solution_of_winding

/- 定理二  无 Morse 指数上界的爆破二择一
设 Kₙ → K < 0 和 hₙ → h > 0 分别在 X 和 Y 上 C¹ 收敛，爆破集 S 非空。
(i)  S = S₀，所有爆破点均满足 𝔇 = 1，总面积趋于无穷。
(ii) S = {p}，𝔇(p) > 1，总面积有界，uₙ 在 p 外局部一致趋于负无穷，
     且 h + √(h² + K) 在 p 处的切向导数为零。 -/
#check blowup_dichotomy

-- 单独使用 (ii) 中的切向条件，只需系数收敛及 p ∈ S₁。
#check kw_general_tangent

#print axioms exists_solution_of_winding
#print axioms blowup_dichotomy
#print axioms kw_general_tangent
