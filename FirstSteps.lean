import Init

/-!
第一课：一条能量估计为何要算两次 P？

这里使用整数练习读写 Lean 证明。正式的抽象引理见 StellarEnergy.lean。
A 是初始能量差，P 是引力场梯度误差的加权平方，D 和 K 是距离项与动能。
-/

namespace FirstSteps

-- 第 1 步。把已知的不等式作为结论交给 Lean。
example (D K A P : Int) (h : D + K ≤ A + P) : D + K ≤ A + P := by
  exact h

-- 第 2 步。X 非负，去掉它只能让左侧变小。
-- 在 VS Code 内把光标移到每条指令之后，可以查看证明目标怎样变化。
example (D K X P E A : Int)
    (hb : E = D + X - P + K) (hx : 0 ≤ X) (he : E ≤ A) :
    D + K ≤ A + P := by
  have h₁ : D + K ≤ E + P := by omega
  have h₂ : E + P ≤ A + P := by omega
  exact Int.le_trans h₁ h₂

-- 第 3 步。式 (3.10) 的对象是 D + K，稳定性结论的对象是 D + P + K。
-- 给不等式两侧同时加上 P，再整理加法顺序。
theorem add_field (D K A P : Int) (h : D + K ≤ A + P) :
    D + P + K ≤ A + P + P := by
  have hadd : D + K + P ≤ A + P + P := Int.add_le_add_right h P
  rw [Int.add_right_comm D P K]
  exact hadd

-- 第 4 步。试把右侧的两个 P 改为一个，并思考下例为何会失败。
-- D = P = 1，K = A = 0。前提成立，少一个 P 的结论不成立。
example : (1 : Int) + 0 ≤ 0 + 1 ∧ ¬ ((1 : Int) + 1 + 0 ≤ 0 + 1) := by
  decide

-- 在线练习的简短写法。与 add_field 对比，判断自动化替你完成了哪些步骤。
example (D K A P : Int) (h : D + K ≤ A + P) :
    D + P + K ≤ A + P + P := by
  omega

end FirstSteps
