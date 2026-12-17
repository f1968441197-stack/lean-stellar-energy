# 从气态恒星的能量估计到 Lean 4

这份练习从非等熵气态恒星的条件非线性稳定性证明中抽出一个问题。论文式 (3.10) 的右边只加了一次引力场误差，为什么控制完整稳定性泛函时要算两次？

**范围**　Lean 文件检查一个标量不等式、一个序列收敛推理和一个反证步骤。稳态解的存在、外部积分的非负性、能量恒等式、能量耗散及紧性等分析结论以假设或已提取的标量条件进入证明。这里没有形式化整篇论文或其定理 1.4。

**来源**　Yan Feng, Tao Luo, Yucong Wang. [Existence and conditional nonlinear stability of non-isentropic gaseous stars](https://doi.org/10.3934/cpaa.2026.102939). *Communications on Pure and Applied Analysis*, 40 (2027), 102939. 参见引理 3.4 与第 22 页式 (3.8)–(3.10)。

**代码说明**　这是一份由 AI 根据论文生成的学习样例。论文的作者署名只用于引用原文。读者可在复现、修改和独立解释证明后，单独记录自己的工作。

## 第一次打开

先试 [一行证明](https://live.lean-lang.org/#code=example%20%28D%20K%20A%20P%20%3A%20Int%29%20%28h%20%3A%20D%20%2B%20K%20%E2%89%A4%20A%20%2B%20P%29%20%3A%0A%20%20%20%20D%20%2B%20P%20%2B%20K%20%E2%89%A4%20A%20%2B%20P%20%2B%20P%20%3A%3D%20by%0A%20%20omega)。原式可以用 `omega` 证明。把结论右边的 `A + P + P` 改成 `A + P`，看看 Lean 给出的反馈。

1. 打开 [Lean 在线编辑器](https://live.lean-lang.org/)，将 `FirstSteps.lean` 全文复制进去。该文件可单独运行，不需要 Mathlib。
2. 找到 `add_field`。把光标放在 `have hadd` 之后，查看已知条件，再移到 `rw` 之后，比较要证明的两边。
3. 在副本里试着将结论右侧的 `A + P + P` 改成 `A + P`。最下面的整数例子会告诉你，为什么换一种证明策略也救不了这个结论。
4. 恢复原式，再读 `StellarEnergy.lean`。其中的抽象证明允许初始能量差带符号。编辑器若使用不同的 Lean 版本，优先按下文的固定版本复现。

## 与论文对照

固定一个时刻，将两个能量都减去同一个稳态能量。表中每一项都是标量。

| 记号 | Lean 变量 | 论文中的量 |
| --- | --- | --- |
| $D$ | `d` | 式 (1.7) 的距离泛函 |
| $K$ | `k` | 动能，已含系数 $1/2$ |
| $X$ | `x` | 式 (3.2) 的外部积分 |
| $P$ | `p` | 引力势梯度之差的 $L^2$ 范数平方，再除以 $8\pi$ |
| $E$ | `e` | 当前总能量减去稳态能量 |
| $A$ | `e₀` | 初始总能量减去稳态能量 |

由式 (3.2) 及能量耗散，$E = D + X - P + K$ 且 $E \le A$。利用 $X \ge 0$，得到

$$
0 \le D + K \le E + P \le A + P.
$$

式 (3.10) 估计的是 $D + K$。要控制的是 $D + P + K$，所以还要把 $P$ 加回去。结合 $P \ge 0$ 可得

$$
0 \le D + P + K \le A + 2P.
$$

假设沿着已经选出的子列，$A_n$ 和 $P_n$ 都趋于零。给定 $\varepsilon>0$，取 $\delta>0$ 且 $3\delta\le\varepsilon$。当下标超过两个收敛阈值的较大者时，$A_n<\delta$ 且 $P_n<\delta$，因而 $D_n+P_n+K_n<\varepsilon$。这与式 (3.8) 的固定正下界矛盾。

## 文件和定理

| 文件 | 重点 |
| --- | --- |
| [FirstSteps.lean](FirstSteps.lean) | 四个整数小例子，逐步学习 `exact`、`have`、`rw` 和 `omega` |
| [StellarEnergy.lean](StellarEnergy.lean) | `energy_squeeze` 给出式 (3.10) 的标量部分，`total_bound` 控制完整泛函，`stability_limit` 和 `no_persistent_gap` 分别处理收敛与反证，`exclude_instability` 将两者合并 |
| [Checks.lean](Checks.lean) | 检查具体数值、两个反例、有理数上的容差选取和抽象定理的公理依赖 |

一般证明使用带线性序的加法结构。序列收敛按双边 ε 定义展开，`CanSplit` 显式要求每个正容差可以再分成三份。实数可取 $\delta=\varepsilon/3$。`Checks.lean` 证明了有理数满足 `CanSplit`。整数只用于检验单个时刻的不等式，没有把这个可分性假设套用到整数上。

## 本地复现

按 [Lean 官方指南](https://lean-lang.org/install/) 安装带有 Elan 的 Lean 4。打开本目录，`lean-toolchain` 指定 Lean 4.28.0。无需另行下载 Mathlib。

```sh
lake build
lake env lean FirstSteps.lean
lake env lean Checks.lean
```

最后一条命令会输出公理依赖。请确认没有编译错误，也没有未完成证明的警告。本项目只依赖 Lean 自带的 `Init`，不需要论文 PDF。

## 两个值得动手的问题

1. 让 $D=P=1$，其余量均为零。这个标量例子满足平衡式和符号条件。试写出一行 Lean 代码，检查为什么 $A+P$ 不能作为完整泛函的上界。
2. 假设去掉 $X\ge0$，取 $D=1$、$X=-1$，其余量均为零。检查式 (3.10) 哪一步失效，并说明论文中哪条结论排除了这个例子。

这些反例只说明抽象标量条件的作用，不能据此断言存在相应的气态恒星解。
