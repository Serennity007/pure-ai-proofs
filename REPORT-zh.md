# 用 Lean 4 + Agent + lemma DAG 形式化数学（v2.0.0）

> GitHub 仓库：<https://github.com/Serennity007/pure-ai-proofs>
>
> GitHub Actions CI（verify workflow）：通过（每次 push 在干净 runner 上重新安装 Lean 4.36、
> 编译、扫描 `sorry`、审计 36 个主定理的公理、并用 `leanchecker` 独立内核重放）。
>
> 本报告同时覆盖 v1.0.0（2026-11-30 傍晚）与 v2.0.0（2026-11-30 深夜）两次迭代。

---

## 0. 摘要（TL;DR）

在 **约 40 分钟**（v1 约 25 分钟 + v2 约 15 分钟）里，用一个 root agent + 多个并行 subagent，
从零形式化了 **64 个公开定理/定义（36 个主定理做了公理审计）**，共 **1707 行 Lean 4 代码**，
**不依赖 Mathlib**。覆盖：

- **Euclid 引理**：素数整除乘积 ⇒ 整除某个因子（对 a+b 强归纳/无穷递降，不用 gcd/Bézout）
- **素数无穷多**（Euclid）；**模 4 余 3 的素数无穷多**
- **√p 无理数**（p 素数），含 √2
- **算术基本定理**：存在性 + 唯一性（Perm 形式 / count 形式）
- **Cantor 对角线定理**：不存在 α → (α → Prop) 的满射；自然数幂集不可数
- **Fermat 小定理**（互素形式与一般形式）——用 **[1, p-1] 的置换乘积** 证明
- **Dirichlet 定理的两个初等特例**：无穷多素数 ≡ 1 (mod 4)（Euler 判别法），
  无穷多素数 ≡ 1 (mod 3)（x²+x+1 构造 + 阶 3 论证）

**验证证据**：

| 检查项 | 结果 |
|---|---|
| `lake build`（24 个模块目标） | ✅ 0 error |
| `sorry` / `admit` / `native_decide` / 新 `axiom` 扫描 | ✅ 0 处 |
| 36 个主定理 `#print axioms` | ✅ 只出现 `propext` / `Classical.choice` / `Quot.sound`，**无 `sorryAx`** |
| `leanchecker`（独立内核重放 `Proofs` 模块） | ✅ exit 0 |
| lemma DAG | 从**已编译证明项**自动提取：64 节点、133 条边、7 层 |

**诚实结论**：这是「**新的、机器验证的数学形式化**」，**不是**「新的数学定理」。
本轮新增的 FLT 与两个 Dirichlet 特例都是 18–19 世纪的经典结果；价值在于
「已知证明 → 机器可审计证明」的成本已经低到 15 分钟量级，而不是发现了新数学。
详见第 7 节。

---

## 1. 交付物

```
lean4-math-proofs/
├── Proofs.lean                  # 库入口（import 全部 10 个模块）
├── lakefile.toml / lean-toolchain
├── Proofs/
│   ├── Basic.lean               # 311 行：素数、Euclid 引理、素因子、阶乘、列表乘积、分解存在性
│   ├── Congruence.lean          # 129 行：模同余框架 ModEq + 加法/乘法/幂/减法/消去+整除互推
│   ├── ListExtra.lean           # 147 行：Perm 保乘积、nodup_map、perm_of_nodup、prod_map_mul 等
│   ├── Fermat.lean              # 185 行：Fermat 小定理（置换乘积证明）+ 一般形式 p | a^p - a
│   ├── PrimesOneMod4.lean       # 207 行：无穷多素数 ≡ 1 (mod 4)（Euler 判别法）
│   ├── PrimesOneMod3.lean       # 265 行：无穷多素数 ≡ 1 (mod 3)（x²+x+1 + 阶 3）
│   ├── Irrational.lean          #  83 行：√p 无理数（含 √2）
│   ├── Euclid.lean              # 157 行：素数无穷、素数 ≡ 3 (mod 4) 无穷
│   ├── FTA.lean                 # 184 行：算术基本定理唯一性（Perm / count）
│   └── Cantor.lean              #  39 行：Cantor 对角线定理
├── tools/
│   ├── Dag.lean                 # 自动从 Environment 的证明项提取 lemma 依赖 DAG
│   ├── render_dag.py            # DAG → PNG
│   └── verify.ps1                # 一键验证（build + 无 sorry 扫描 + axioms + leanchecker）
├── verify/Axioms.lean           # 36 个主定理的 #print axioms
├── artifacts/                   # lemma_dag.json/.mmd/.dot/.png + verify.log
├── REPORT-zh.md                 # 本文件
└── AGENT-BRIEF.md               # 并行 agent 协作规范
```

源码 SHA256（v2.0.0）：

| 文件 | SHA256 |
|---|---|
| Basic.lean | `8B856840304CF1C409BDE5C12CC9AE02AD755A190D93FCB60043D80935DF46B0` |
| Congruence.lean | `111C6FC539D3F572539221A412847451340026D188FAB830E1359CB155DFEDC9` |
| ListExtra.lean | `47C889F13A3EA3BA69739A0F224B8730672A135AB334AB425769167CB418679A` |
| Fermat.lean | `34E7DE6E09C1296F85AC73A96A00A573AA335961678F4BF5218DFF8AD7876529` |
| PrimesOneMod4.lean | `A20B480BC6E53BC6F062C0F948F9306744F22C101C7A3F21F495677A355A3544` |
| PrimesOneMod3.lean | `0A83298B992069431C8E6D14ED01EA850400F5FEEC62CF8F8DEEC2B552DD8A4A` |
| Irrational.lean | `975DFE8EEAEAB102925EFE8310DECFD34CA628FBA6D80C6099019DF3DF952788` |
| Euclid.lean | `C0B3343A976EB0CFB9E5212D011B426E3DB58A59F095B648F62B5CD502F6F7F2` |
| FTA.lean | `1DDC571F5E0C1219F6382A6498C65D9E89D0D25FC4F08A623237DE5BB5FF43F2` |
| Cantor.lean | `2A777C7DA4CFED7D1A3FFAA1D36987610F4B51DC9B1A984546B069F9C99F7C37` |

---

## 2. 定理清单

### 2.1 Basic.lean —— 从零搭建的数论基础

| 定理 | 陈述 / 作用 |
|---|---|
| `Prime p` | 素数定义：`2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p` |
| `Prime.two_le / pos / ne_zero / ne_one`, `prime_two` | 素数基本性质 |
| `dvd_mul_of_dvd_left / right` | 整除乘法的搬运 |
| `mul_eq_div_mul_add_mod` | 带余除法的乘积形式 |
| `two_le_of_ne_zero_ne_one` | 非 0 非 1 的自然数 ≥ 2 |
| **`prime_dvd_mul`** | **Euclid 引理**：p 素数，p ∣ a·b ⇒ p ∣ a 或 p ∣ b |
| `prime_dvd_of_dvd_mul_self` | 素数整除 a² ⇒ 整除 a |
| `exists_prime_dvd` | 每个 n ≥ 2 都有素因子 |
| `fact / fact_pos / one_le_fact / dvd_fact` | 阶乘 |
| `dvd_prod_of_mem / prod_one_le / prod_mod_four_one` | 列表乘积引理 |
| `exists_prime_factorization` | 分解存在性 |

Euclid 引理是整条链的基石，**没有用 gcd / Bézout**：对 `a + b` 做强归纳（无穷递降）。
若 `p ≤ a`，写 `a = p*(a/p) + a%p`，把 `a` 换成更小的 `a%p`，用
`Nat.dvd_add_iff_right` 得到 `p ∣ (a%p)*b`；若 `a < p`，对称地用
`p = a*(p/a) + p%a` 把第一因子换成更小的 `p%a`。两种情况都得到更小的反例，与最小性矛盾。

### 2.2 Congruence.lean —— 模同余框架

`ModEq a b n := a % n = b % n`，并证明：

- `modEq_refl / symm / trans / mod`
- `modEq_zero_iff_dvd : ModEq a 0 n ↔ n ∣ a`
- `modEq_of_dvd`、`dvd_of_modEq`（同余与整除的互推）
- `modEq_add / mul / pow`、逐点同余 ⇒ 乘积同余（`modEq_prod_map`）
- `modEq_lt`、`modEq_cancel_add_right`（加法消去）、`modEq_sub`（减法保持同余）

### 2.3 ListExtra.lean —— FLT 所需的列表引理

- `perm_prod_eq`：`l₁.Perm l₂ ⇒ l₁.prod = l₂.prod`
- `nodup_map`：单射 + Nodup ⇒ map 后 Nodup
- `perm_of_nodup`：两个 Nodup、长度相同、互相包含 ⇒ `Perm`
- `prod_map_mul`：`(l.map (a * ·)).prod = a^l.length * l.prod`
- `[1..n]` 的 Nodup / 成员 / 长度刻画

### 2.4 Fermat.lean —— Fermat 小定理（v2 核心）

```lean
theorem pow_pred_modEq_one {p a : Nat} (hp : Prime p) (hpa : ¬ p ∣ a) :
    ModEq (a ^ (p - 1)) 1 p

theorem prime_dvd_pow_sub_self {p a : Nat} (hp : Prime p) : p ∣ a ^ p - a
```

证明（置换乘积，不依赖群论）：
令 `L = [1, 2, …, p-1]`。由 `p ∤ a` 和 Euclid 引理，映射 `k ↦ (a*k) % p` 在 `L` 上单射，
于是 `L.map f` 与 `L` 等长、Nodup、元素互相包含 ⇒ 二者 `Perm`（`perm_of_nodup`），
乘积相等：
```
∏ ((a*k) % p) = ∏ k = (p-1)!
```
而每项 `((a*k) % p) ≡ a*k (mod p)`，所以
```
(p-1)! ≡ a^(p-1) * (p-1)! (mod p)
```
又 `p ∤ (p-1)!`（否则 p 整除某个 ≤ p-1 的因子），由 Euclid 引理约去 ` (p-1)!`，
得 `a^(p-1) ≡ 1 (mod p)`。

### 2.5 Euclid.lean / Irrational.lean / FTA.lean / Cantor.lean

- **素数无穷多**：`N = n!+1`，其素因子 p > n。
- **素数 ≡ 3 (mod 4) 无穷**：`P` 为不超过 n 且 ≡3 (mod 4) 的数之积，`N = 4P-1`，其素因子分解中必有 `q ≡ 3 (mod 4)`；若 q ≤ n 则 q ∣ P 且 q ∣ N ⇒ q ∣ 1 矛盾。
- **√p 无理数**（p 素数，含 √2）：对 a 强归纳/无穷递降，`a² = p·b²` ⇒ `p ∣ a` 且 `p ∣ b`，约去得 `a′² = p·b′²` 且 `a′ < a`。
- **算术基本定理**：分解存在性 + 唯一性（素数分解列表乘积相等 ⇒ Perm；等价地每个素数 count 相同）。
- **Cantor 定理**：`f : α → (α → Prop)` 不可能是满射（对角线集 `s x := ¬ f x x`）。

### 2.6 PrimesOneMod4.lean —— 无穷多素数 ≡ 1 (mod 4)

```lean
theorem infinitely_many_primes_one_mod_four :
    ∀ n : Nat, ∃ p : Nat, n ≤ p ∧ Prime p ∧ p % 4 = 1
```

对任意 n：令 `P` 为不超过 n 且 ≡1 (mod 4) 的正整数之积，`N = (2P)² + 1`。
取素数 `q ∣ N`。`N` 是奇数 ⇒ `q ≠ 2`，于是 `q ≥ 3`。
`q ∤ 2P`（否则 `q ∣ (2P)²` 且 `q ∣ N`，得 `q ∣ 1`）。
由 `q ∣ N` 得 `q ∣ (2P)² + 1`，即 `(2P)² ≡ -1 (mod q)`。
Fermat 小定理：`(2P)^(q-1) ≡ 1 (mod q)`；写 `(2P)^(q-1) = ((2P)²)^k`，`k = (q-1)/2`，
得 `(-1)^k ≡ 1 (mod q)`。
- 若 k 奇，则 `(q-1)^k ≡ q-1 (mod q)`，与 ≡1 组合推出 `q ∣ 2`，矛盾（q ≥ 3）；
- 故 k 偶，即 `q-1 = 2k = 4·(k/2)` ⇒ `4 ∣ q-1` ⇒ **q ≡ 1 (mod 4)**。

最后 `q > n`：若 `q ≤ n`，则 `q` 出现在乘积 `P` 中 ⇒ `q ∣ P ⇒ q ∣ 2P`，
与 `q ∤ 2P` 矛盾。

实现中先用两个私有引理处理：`(q-1)² ≡ 1 (mod q)`（需要对 Nat 证明
`(q-1)*(q-1) = q*(q-2)+1`），以及由 `q ∣ y+1` 推出 `y ≡ q-1 (mod q)`。

### 2.7 PrimesOneMod3.lean —— 无穷多素数 ≡ 1 (mod 3)

```lean
theorem infinitely_many_primes_one_mod_three :
    ∀ n : Nat, ∃ p : Nat, n ≤ p ∧ Prime p ∧ p % 3 = 1
```

对任意 n：令 `P` 为不超过 n 且 ≡1 (mod 3) 的正整数之积，`x = 3P`，`N = x² + x + 1`。
- `N ≡ 1 (mod 3)`，故 `3 ∤ N`；`N` 是奇数，故 `q ∣ N` 的素因子 `q ∉ {2,3}` ⇒ `q ≥ 5`。
- `q ∤ x`：否则 `q ∣ x`、`q ∣ x²`、`q ∣ N = x²+x+1` ⇒ `N - x² = x+1` 也被 q 整除 ⇒ `q ∣ 1`。
- 由 `q ∣ N` 得 `q ∣ x·N`；两式相减：`x·N - N = x³ - 1`，故 **`x³ ≡ 1 (mod q)`**。
- Fermat 小定理：`x^(q-1) ≡ 1 (mod q)`。写 `q-1 = 3k + r`（`r < 3`），则
  `x^(q-1) = (x³)^k · x^r ≡ x^r`，故 **`x^r ≡ 1 (mod q)`**。
  - `r = 0`：直接得 `3 ∣ q-1`，即 `q ≡ 1 (mod 3)`；
  - `r = 1`：`x ≡ 1 (mod q)` ⇒ `N = x²+x+1 ≡ 3 (mod q)`，结合 `q ∣ N` 得 `q ∣ 3`，
    矛盾（`q ≥ 5`）；
  - `r = 2`：`x² ≡ 1`，乘以 x 得 `x³ ≡ x`；又 `x³ ≡ 1` ⇒ `x ≡ 1`，归约到 `r = 1` 的矛盾。
- `q > n` 的论证同 mod 4 情形。

---

## 3. 关键证明技术小结

1. **Euclid 引理的强归纳证明**：完全避开 gcd/Bézout，只用带余除法 + 强归纳。这是整个基础层的关键。
2. **置换乘积证明 FLT**：把一个「乘法在 [1,p-1] 上构成排列」的直观论证完整形式化，
   需要 `nodup_map`、`perm_of_nodup`、`Perm` 保乘积三个列表引理。
3. **Euler 判别法的初等特例**：`.`.`(q-1)` 与偶/奇次幂的结合，避免了二次互反律；
   代价是要在 Nat 上显式证明 `(q-1)² ≡ 1 (mod q)`。
4. **没有 `ring` / `linarith` / `conv` 时的工程纪律**：
   - `rw` 会重写所有出现位置，遇到 `a = n*(a/n) + a%n` 这类等式必须先
     `have` 出中间等式或抽象成原子，否则会把 `a/n` 里的 `a` 也一并重写坏；
   - `omega` 在含除法/取模项的上下文里会失效，需要先 `have` 出线性事实；
   - 乘法重排只能用 `Nat.mul_assoc / comm / left_comm` 一步步来。
   这些「坑」本身也是 agent 形式化的真实成本。

---

## 4. lemma DAG（自动提取）

`tools/Dag.lean` 在 Lean 的 `Environment` 中取出每条定理的**证明项表达式树**，
收集其中出现的本项目常量，得到「直接依赖边」。因此这张图不是人工标注，而是
从机器验证过的证明本身提取的真实依赖结构。

![lemma DAG](artifacts/lemma_dag.png)

- 节点：**64**（定理 + def）
- 边：**133**
- 层数：**7**（按到叶子的最长路径分层）
- 格式：`artifacts/lemma_dag.json` / `.mmd` / `.dot` / `.png`

几条关键链：

```
Prime ─ prime_dvd_mul ─ ... ─ prime_dvd_of_dvd_mul_self ─ irrational_sqrt_prime ─ irrational_sqrt_two
Perm 列表引理 ─ pow_pred_modEq_one ─┬─ prime_dvd_pow_sub_self
                                     ├─ infinitely_many_primes_one_mod_four
                                     └─ infinitely_many_primes_one_mod_three
prime_not_dvd_prod_range_succ ─ pow_pred_modEq_one
not_iff_not_self ─ cantor_no_surjective ─ nat_powerset_uncountable
```

---

## 5. 验证证据

一键验证：

```powershell
pwsh -ExecutionPolicy Bypass -File tools/verify.ps1
```

`artifacts/verify.log` 的要点（2026-11-30 23:30）：

```
## 1. lake build
Build completed successfully (24 jobs).            build exit = 0

## 2. source files and line counts
  Basic.lean: 311 lines, Congruence.lean: 129, ListExtra.lean: 147, Fermat.lean: 185,
  PrimesOneMod4.lean: 207, PrimesOneMod3.lean: 265, Irrational.lean: 83,
  Euclid.lean: 157, FTA.lean: 184, Cantor.lean: 39
  total: 1707 lines

## 3. forbidden keyword scan
  OK: no sorry / admit / native_decide / new axiom found

## 4. #print axioms（36 个主定理）
  全部只有 propext / Classical.choice / Quot.sound（无 sorryAx）

## 5. independent kernel replay (leanchecker)
leanchecker exit = 0
```

代表性公理审计：

```
'Proofs.prime_dvd_mul' depends on axioms: [propext, Quot.sound]
'Proofs.fact_pos' depends on axioms: []                    -- 完全不依赖公理
'Proofs.perm_prod_eq' depends on axioms: [propext]
'Proofs.pow_pred_modEq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.prime_dvd_pow_sub_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.infinitely_many_primes_one_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.infinitely_many_primes_one_mod_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`propext`（命题外延）、`Classical.choice`（选择公理）、`Quot.sound`（商类型）是 Lean 自带的
标准公理，形式化数学中的通行做法。关键点是：**没有 `sorryAx`，没有项目自定义公理**。

---

## 6. 这次 Agent 流水线的实测

| 阶段 | 时间（2026-11-30） | 内容 |
|---|---|---|
| v1 | 20:30–20:56 | 下载/安装 Lean 4.36、探测 API、Basic.lean、4 个并行 agent（Cantor / Irrational / FTA / Euclid）、DAG、发布 v1.0.0 |
| v2 | 23:15–23:30 | 新链路：Congruence → ListExtra → Fermat（root 主写）+ 3 个 agent（ListExtra / PrimesOneMod4 / PrimesOneMod3）、36 定理审计、DAG 更新 |

- v1：**约 25 分钟**（含 848MB 工具链下载）；774 行、25 个主定理。
- v2：**约 15 分钟**；新增 933 行（Congruence 129 + ListExtra 147 + Fermat 185 + PrimesOneMod4 207 + PrimesOneMod3 265），新增 11 个主定理审计。
- 两个阶段都是**多 agent 并行 + 文件级写作用域隔离 + 独立编译**；root 负责接口文件、
  集成、全量验证、DAG 与发布。
- 出现过两次真实的多 agent 协作事故并修复（v1：euclid agent 覆盖了 root 的文件；
  v2：mod3 agent 迟迟未落盘，root 同步写了备份实现，最终采用 agent 版本并复核）。
  这说明当前多 agent 形式化仍需要 root 级复核与写锁协议。

**为什么快**：不是因为 AI「数学更强」，而是因为这些**证明全部已知**，任务本质是
「把已知证明翻译成 Lean 并让内核验收」。这是当前 LLM 最擅长的环节。

---

## 7. 这个工作说明了什么、没说明什么

### 说明了什么

1. **形式化边际成本极低**：v2 的 933 行、包含 FLT 与两个 Dirichlet 特例，只用了约 15 分钟
   （人只给了证明思路与验收标准）。在「证明已知、需要严格化」的场景，成本结构已经变了。
2. **lemma DAG 可以自动获得**：证明项本身就是依赖图，约 100 行 Lean 元编程即可提取。
   这对 agent 的检索/规划/并行分解是直接可用的结构。
3. **「从零」可行**：不用 Mathlib 也能在核心库上做到 FLT 与初等 Dirichlet 特例；
   代价是大量列表引理、Nat 减法/取模的显式操作。
4. **可审计性**：没有 `sorry` 能混过去；agent 的幻觉会在 `lake build` 处立刻暴露。
   这是比「读起来很顺的 LaTeX 证明」强得多的验证方式。

### 没有说明什么（必须诚实）

1. **没有做出新数学**。v2 的 FLT、模 4/3 的 Dirichlet 特例都是 18–19 世纪的经典定理，
   证明思路来自教科书。用户要求「做一个新数学」时，我明确回答：真正的**新定理**需要
   「新猜想 + 证明 + 同行承认」，LLM 目前最不可靠的恰恰是「新颖性/重要性」判断，
   以及在没有已知证明时独立做出正确证明。这一轮交付的是**新形式化**，不是新数学。
2. **不等同于「理解」**。Lean 检查 proof term 的类型正确性，不判断证明是否有数学洞察/美感。
3. **无 Mathlib 就无法触及现代数学**：代数几何、表示论、分析等对象的形式化必须依赖
   Mathlib 级别的库；本项目的「从零」路线只适合基础数论/集合论。
4. **仍然需要人类/root 纠错**：本次仍有 agent 覆盖文件、文件落盘延迟等事故。
5. **时间对比有幸存者偏差**：我们选的是非常熟悉的经典定理；换成不熟悉领域的新结果，
   效率会显著下降。

---

## 8. 下一步

1. **Mathlib 对照组**：用 `omega/ring/nlinarith/simp` 重写同样的定理，量化「无库 vs 有库」成本差。
2. **更硬的已知定理**：Bertrand 公设、Schur 定理（任意非常数整系数多项式有无限多素因子）、
   二次互反律、Erdős–Szekeres 定理——这些都是「已知但未在 Lean 核心库形式化」的真实增量。
3. **真正的新数学路径**：猜想生成 + 大规模计算证据 + 形式化小特例，再交给同行判断新颖性；
   AI 可以加速前两步，但最后一步仍需要人类数学共同体。
4. **工程化**：文件级写锁、agent patch 提交制、DAG 驱动的引理检索/任务分解。
5. **交叉验证**：接入 `lean4lean` / `nanoda` 等独立内核实现做二次检查。

---

## 9. 复现

```powershell
git clone https://github.com/Serennity007/pure-ai-proofs.git
cd pure-ai-proofs
$bin = "$PWD\toolchain\lean-4.36.0-windows\bin"   # 若本地无工具链，用 elan 按 lean-toolchain 自动安装
$env:PATH = "$bin;" + $env:PATH
lake build
pwsh -ExecutionPolicy Bypass -File tools/verify.ps1
lake env lean tools/Dag.lean
python tools/render_dag.py artifacts/lemma_dag.json artifacts/lemma_dag.png "lemma DAG"
```

---

## 附：环境

- OS: Windows（x86_64-w64-mingw32）；32 逻辑核；RAM 31.2 GB
- Lean: 4.36.0（commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release）；Lake 5.0.0-src+611c117
- 无 Mathlib，无第三方 Lean package