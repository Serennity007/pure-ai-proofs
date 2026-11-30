# AGENT BRIEF — Lean4 数学形式化项目

## 路径
- 项目根目录: C:\\Users\\ztl\\AppData\\Local\\Temp\\DeepSeek-Harness-Check\\lean4-math-proofs
- Lean 工具链 bin: C:\\Users\\ztl\\AppData\\Local\\Temp\\DeepSeek-Harness-Check\\lean4-math-proofs\\toolchain\\lean-4.36.0-windows\\bin
- 已有基础文件: Proofs/Basic.lean（已编译通过，不要修改）

## 编译命令（每个 agent 用这个，不要用 lake build，避免与并行 agent 冲突）
```powershell
$env:PATH = "<项目根>\\toolchain\\lean-4.36.0-windows\\bin;" + $env:PATH
cd "<项目根>"
& "<项目根>\\toolchain\\lean-4.36.0-windows\\bin\\lake.exe" env lean Proofs/<你的文件>.lean
```
（lake env 会把 .lake/build/lib/lean 加入 LEAN_PATH，因此 import Proofs.Basic 可用。）
输出 0 行 error 才算通过。最后 root 会统一 lake build。

## 语言/工具链硬性限制（Lean 4.36 + 核心库，无 Mathlib）
不可用：`lemma` 关键字（用 `theorem`）、`by_contra`、`push_neg`、`ring`、`linarith`、`norm_num`、`grind`、`simp_all`、`aesop`、`exact?`、`ℕ`/`ℤ` 记号（用 `Nat`/`Int`）、`Set`、`Finset`、`Multiset`、Mathlib 任何东西。
可用：`rcases`/`obtain`、`by_cases`、`simp`、`decide`、`omega`、`rw`、`calc`、`exact`、`refine`、`constructor`、`intro`、`apply`、`exfalso`、`have`、`show`、`Classical.byContradiction`（term 形式）、`Classical.em`、`Nat.strongRecOn`（强归纳）。
`omega` 只做线性 Nat/Int（包括对常数的 `%` 和 `/`）；乘法、整除、幂需要手写引理/重写。遇到"omega could not prove"通常是要先补一个 `have` 线性事实或用 `Nat.mul_*\` 重写。

## 核心库常用引理（已验证存在）
Nat: `Nat.dvd_add` `Nat.dvd_sub` `Nat.dvd_mul_right/left` `Nat.dvd_trans` `Nat.dvd_of_mod_eq_zero` `Nat.mod_eq_zero_of_dvd` `Nat.div_add_mod` `Nat.div_add_mod'` `Nat.mod_lt` `Nat.mod_eq_of_lt` `Nat.div_eq_of_lt` `Nat.mul_mod` `Nat.add_mod` `Nat.mod_two_eq_zero_or_one` `Nat.div_lt_self` `Nat.mul_div_cancel'` `Nat.div_mul_cancel` `Nat.mul_left_cancel` `Nat.mul_right_cancel` `Nat.mul_le_mul` `Nat.mul_pos` `Nat.mul_ne_zero` `Nat.le_of_dvd` `Nat.pos_of_dvd_of_pos` `Nat.lt_of_not_le` `Nat.lt_of_le_of_ne` `Nat.lt_of_lt_of_le` `Nat.succ_le_iff` `Nat.add_lt_add_right/left` `Nat.add_sub_cancel_left/right` `Nat.mul_assoc/comm/left_comm` `Nat.mul_zero` `Nat.zero_mul` `Nat.add_zero` `Nat.zero_add` `Nat.mul_one` `Nat.one_mul` `Nat.dvd_zero` `Nat.dvd_one` `Nat.one_dvd` `Nat.dvd_add_iff_left/right` `Nat.strongRecOn` `Nat.pos_of_ne_zero` `Nat.pos_iff_ne_zero` `Nat.mod_eq_sub_mod`.
List: `List.prod_cons` `List.prod_nil` `List.prod_append` `List.prod_singleton` `List.mem_cons` `List.mem_cons_self` `List.mem_cons_of_mem` `List.mem_append` `List.mem_filter` `List.mem_range` `List.mem_singleton` `List.length_cons` `List.length_append` `List.eq_nil_of_length_eq_zero` `List.length_pos_iff_exists_mem` `List.erase_cons_head` `List.erase_cons_tail` `List.mem_of_mem_erase` `List.length_erase_of_mem` `List.count_cons` `List.count_cons_self` `List.count_cons_of_ne` `List.count_erase` `List.count_eq_zero` `List.perm_cons` `List.Perm.cons` `List.Perm.trans` `List.Perm.symm` `List.Perm.append` `List.Perm.count_eq` `List.Perm.erase` `List.Perm.length_eq` `List.Perm.mem_iff`.
逻辑: `propext` `Classical.choice` `Classical.em` `Classical.byContradiction` `Classical.not_forall` `Iff.of_eq` `congrFun` `beq_iff_eq` `Nat.beq_eq` `of_decide_eq_true` `decide_eq_true_eq`。

## 项目已有 API（import Proofs.Basic 后 open Proofs）
- `Prime p := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p`
- `Prime.two_le`, `Prime.pos`, `Prime.ne_zero`, `Prime.ne_one`, `prime_two`
- `dvd_mul_of_dvd_left (h : a ∣ b) (c) : a ∣ b * c`
- `dvd_mul_of_dvd_right (h : a ∣ b) (c) : a ∣ c * b`
- `mul_eq_div_mul_add_mod (x y d) : x * y = d * (x / d * y) + (x % d) * y`
- `two_le_of_ne_zero_ne_one : a ≠ 0 → a ≠ 1 → 2 ≤ a`
- `prime_dvd_mul (hp : Prime p) : ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b`
- `prime_dvd_of_dvd_mul_self (hp : Prime p) : p ∣ a * a → p ∣ a`
- `exists_prime_dvd : ∀ n, 2 ≤ n → ∃ p, Prime p ∧ p ∣ n`
- `fact`, `fact_pos`, `one_le_fact`, `dvd_fact : 0 < m → m ≤ n → m ∣ fact n`
- `dvd_prod_of_mem : a ∈ l → a ∣ l.prod`
- `prod_one_le : (∀ a, a ∈ l → 1 ≤ a) → 1 ≤ l.prod`
- `prod_mod_four_one : (∀ a, a ∈ l → a % 4 = 1) → l.prod % 4 = 1`
- `exists_prime_factorization : ∀ n, 2 ≤ n → ∃ l, (∀ p, p ∈ l → Prime p) ∧ l.prod = n`

## 规则
1. 只写自己的文件（路径见任务）。不要改 Basic.lean、lakefile.toml、别人的文件。
2. 禁止 `sorry`、`admit`、新 `axiom`、`native_decide`。主定理不得预先存在于 Basic 中。
3. 需要额外辅助引理就写在自己文件里（可加 `private` 或用独特名字前缀）。
4. 迭代到 0 error。最后在文件末尾临时加 `#print axioms <主定理名>`，确认输出不含 `sorryAx`（允许 propext / Classical.choice / Quot.sound），把输出贴到报告中，然后删掉这些行并再编译一次确认干净。
5. 不要把验证用的 `#print axioms` 留在最终文件里。
6. 完成后报告：最终文件路径、定理清单、最后一次编译命令与输出摘要（0 error）、#print axioms 实际输出、已知限制/风险。若确实卡住无法完成，先报告清晰的具体障碍（哪一行、什么 goal、试过什么），不要用 sorry 交差。
