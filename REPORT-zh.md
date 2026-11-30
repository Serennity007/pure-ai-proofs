# 用 Lean 4 + Agent + lemma DAG 形式化经典数学定理

> GitHub 仓库：<https://github.com/Serennity007/pure-ai-proofs>
>
> GitHub Actions CI（verify workflow）：已通过（2026-11-30，首轮 21 秒；clean-runner 上重新安装工具链并复验 build / 无 sorry / axioms / leanchecker）
>
> 本报告对应目录：`lean4-math-proofs/`
> 完成时间：2026-11-30 20:30–20:56（Asia/Shanghai）
> 工具链：Lean 4.36.0（Windows x64），**不依赖 Mathlib**，无第三方依赖

---

## 0. 摘要（TL;DR）

在约 25 分钟内，用 4 个并行 agent + 1 个 root agent，从零形式化了 **36 个公开定理/定义（25 个主定理做公理审计）**，共 **774 行 Lean 4 代码**，覆盖：

- Euclid 引理（素数整除乘积 ⇒ 整除某个因子）
- 素数无穷多（Euclid 经典证明）
- 模 4 余 3 的素数无穷多
- √p（p 素数）无理数，含 √2
- 算术基本定理的**存在性与唯一性**（唯一性：素数分解在 `List.Perm` 意义下唯一，并给出 `count` 形式）
- Cantor 对角线定理（不存在 α → (α → Prop) 的满射；自然数幂集不可数）

**验证证据**：

| 检查项 | 结果 |
|---|---|
| `lake build`（全部模块） | ✅ 成功，0 error |
| `sorry` / `admit` / `native_decide` / 新 `axiom` 扫描 | ✅ 0 处 |
| 25 个主定理 `#print axioms` | ✅ 只出现 `propext` / `Classical.choice` / `Quot.sound`（Lean 标准公理），**无 `sorryAx`** |
| `leanchecker`（内核重放检查）对 `Proofs` 模块 | ✅ exit 0 |
| lemma DAG | 从**已编译的证明项**自动提取：36 节点、49 条边、6 层 |

**诚实结论**：这个项目证明的是「Lean4 + Agent + lemma DAG 流水线可行，且形式化与验证的边际成本已经极低」，**不是**「AI 做出了新数学」。这些定理都是教科书经典结果，真正稀缺的仍然是数学洞察而不是形式化劳动。详见第 6、8 节。

---

## 1. 交付物清单

```
lean4-math-proofs/
├── Proofs.lean                 # 库入口（import 全部模块）
├── lakefile.toml               # Lake 配置（仅核心库）
├── Proofs/
│   ├── Basic.lean              # 311 行，21 个公开声明
│   ├── Irrational.lean         #  83 行， 3 个公开定理
│   ├── Euclid.lean             # 157 行， 2 个公开定理 + 3 个 private 辅助引理
│   ├── FTA.lean                # 184 行， 6 个公开定理 + 6 个 private 辅助引理
│   └── Cantor.lean             #  39 行， 4 个公开定理
├── tools/
│   ├── Dag.lean                # 从 Lean Environment 自动提取 lemma 依赖，生成 DAG
│   ├── render_dag.py           # DAG 渲染为 PNG（networkx + matplotlib）
│   └── verify.ps1              # 一键验证：build + 无 sorry 扫描 + #print axioms + leanchecker
├── verify/Axioms.lean          # 25 个主定理的公理审计
├── artifacts/
│   ├── lemma_dag.json / .mmd / .dot
│   ├── lemma_dag.png           # 依赖图（见第 5 节）
│   └── verify.log              # 完整验证日志
├── AGENT-BRIEF.md              # 并行 agent 的协作规范（环境/坑/API/规则）
├── README.md
└── REPORT-zh.md                # 本文件
```

源码 SHA256：

| 文件 | SHA256 |
|---|---|
| Basic.lean | `8B856840304CF1C409BDE5C12CC9AE02AD755A190D93FCB60043D80935DF46B0` |
| Cantor.lean | `2A777C7DA4CFED7D1A3FFAA1D36987610F4B51DC9B1A984546B069F9C99F7C37` |
| Euclid.lean | `C0B3343A976EB0CFB9E5212D011B426E3DB58A59F095B648F62B5CD502F6F7F2` |
| FTA.lean | `1DDC571F5E0C1219F6382A6498C65D9E89D0D25FC4F08A623237DE5BB5FF43F2` |
| Irrational.lean | `975DFE8EEAEAB102925EFE8310DECFD34CA628FBA6D80C6099019DF3DF952788` |

---

## 2. 定理清单

### 2.1 Basic.lean —— 从零搭建的数论基础（311 行）

| 定理 | 陈述 / 作用 |
|---|---|
| `Prime p` | 素数定义：`2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p` |
| `Prime.two_le / pos / ne_zero / ne_one` | 素数的基本性质 |
| `prime_two` | 2 是素数 |
| `dvd_mul_of_dvd_left / right` | 整除乘法的搬运引理 |
| `mul_eq_div_mul_add_mod` | 带余除法的乘积形式：`x*y = d*(x/d*y) + (x%d)*y` |
| `two_le_of_ne_zero_ne_one` | 非 0 非 1 的自然数 ≥ 2 |
| **`prime_dvd_mul`** | **Euclid 引理**：p 素数，p ∣ a·b ⇒ p ∣ a 或 p ∣ b |
| `prime_dvd_of_dvd_mul_self` | 素数整除 a² ⇒ 整除 a |
| `exists_prime_dvd` | 每个 n ≥ 2 都有素因子 |
| `fact` / `fact_pos` / `one_le_fact` / `dvd_fact` | 阶乘：0 < m ≤ n ⇒ m ∣ n! |
| `dvd_prod_of_mem` / `prod_one_le` / `prod_mod_four_one` | 列表乘积：成员整除乘积；全 ≥1 则乘积 ≥1；全 ≡1 (mod 4) 则乘积 ≡1 |
| `exists_prime_factorization` | 分解存在性：n ≥ 2 可写成若干素数之积 |

其中 `prime_dvd_mul` 是整条链的基石，**没有用 gcd / Bézout**：对 `a + b` 做强归纳（无穷递降）：

- 若 p ≤ a：写 `a = p*(a/p) + a%p`。若 `a%p = 0` 则 p ∣ a；否则用带余除法的乘积形式
  `a*b = p*(a/p*b) + (a%p)*b` 与 `Nat.dvd_add_iff_right` 得到 `p ∣ (a%p)*b`，
  而 `(a%p) + b < a + b`，与反例的最小性矛盾。
- 若 a < p：对称地写 `p = a*(p/a) + p%a`，把第一因子换成更小的 `p%a`，同样得到更小的反例。

这样把「素数 ⇒ 整除乘积之一」完全建立在**带余除法 + 强归纳**上，不需要任何代数数论工具。这是本项目「不依赖 Mathlib 也能从零做起」的关键。

### 2.2 Euclid.lean —— 素数无穷（157 行）

**定理 1：`infinitely_many_primes : ∀ n, ∃ p, n ≤ p ∧ Prime p`**

经典 Euclid 构造：`N = n! + 1`，取素因子 p。若 p ≤ n，则 p ∣ n!，于是 p ∣ N − n! = 1，与 p ≥ 2 矛盾；故 p > n。

**定理 2：`infinitely_many_primes_three_mod_four : ∀ n, ∃ p, n ≤ p ∧ Prime p ∧ p % 4 = 3`**

这是 Dirichlet 定理 p ≡ 3 (mod 4) 特例的初等证明。关键构造（也是本次实现中最「省」的一个简化）：

```
P := (所有 m ≤ n 且 m % 4 = 3 的正整数) 之积
N := 4*P - 1
```

- N ≥ 3 且 N ≡ 3 (mod 4)。
- 取 N 的素数分解列表 fs（存在性来自 `exists_prime_factorization`）。
- 若 fs 中所有素数都 ≡ 1 (mod 4)，则 `fs.prod ≡ 1 (mod 4)`（`prod_mod_four_one`），与 N ≡ 3 矛盾；
  故存在 q ∈ fs，q % 4 = 3（q 是奇素数，q ≠ 2 由 N 是奇数得到）。
- 若 q ≤ n，则 q 出现在乘积 P 中，故 q ∣ P，从而 q ∣ 4P；又 q ∣ N = 4P − 1，于是 q ∣ 1，
  与 q 是素数矛盾。故 q > n。

注意：这里 **P 不需要「只乘素数」**，只需要「所有 ≤ n 且 ≡ 3 mod 4 的数」——因为反证只需要
「q ≤ n 且 q ≡ 3 mod 4 ⇒ q 出现在 P 里」。这个简化让构造完全避开 classical 可判定性，也让证明短很多。

### 2.3 Irrational.lean —— √p 无理数（83 行）

```lean
theorem mul_self_mul_self (p x : Nat) : (p * x) * (p * x) = p * (p * (x * x))

theorem irrational_sqrt_prime {p : Nat} (hp : Prime p) :
    ∀ a b : Nat, b ≠ 0 → a * a ≠ p * (b * b)

theorem irrational_sqrt_two : ∀ a b : Nat, b ≠ 0 → a * a ≠ 2 * (b * b)
```

证明是**对 a 的强归纳（无穷递降）**：若有 `a² = p·b²`，则 p ∣ a²，由 Euclid 引理（平方形式）得 p ∣ a，
写 a = p·a′；代入并利用 `mul_self_mul_self` 与 `Nat.mul_left_cancel` 得 `p·a′² = b²`；同理 p ∣ b，
写 b = p·b′，再化简得 `a′² = p·b′²`，且 `a′ < a`（由 `2·a′ ≤ p·a′` 与 a′ > 0）。与 a 的最小性矛盾。
√2 是 p = 2 的直接推论。

> 核心库没有 `ring`/`linarith`，所以所有乘法重排都要显式用 `Nat.mul_assoc / mul_comm / mul_left_comm` 或
> 自己写的 `mul_self_mul_self` 引理。

### 2.4 FTA.lean —— 算术基本定理的唯一性（184 行）

```lean
theorem prod_erase_of_mem {l : List Nat} {q : Nat} (h : q ∈ l) :
    l.prod = q * (l.erase q).prod

theorem prime_dvd_prod_imp_mem {p : Nat} (hp : Prime p) :
    ∀ {l : List Nat}, (∀ q, q ∈ l → Prime q) → p ∣ l.prod → p ∈ l

theorem perm_cons_erase {l : List Nat} {q : Nat} (h : q ∈ l) :
    (q :: l.erase q).Perm l

theorem prod_nonempty_prime_ge_two :
    ∀ {l : List Nat}, (∀ q, q ∈ l → Prime q) → l ≠ [] → 2 ≤ l.prod

theorem prime_factorization_perm {l m : List Nat}
    (hl : ∀ p, p ∈ l → Prime p) (hm : ∀ p, p ∈ m → Prime p)
    (h : l.prod = m.prod) : l.Perm m

theorem prime_factorization_unique_counts … :
    ∀ p : Nat, Prime p → l.count p = m.count p
```

证明结构：

1. `prime_dvd_prod_imp_mem`：素数 p 整除素数列表的乘积 ⇒ p 出现在列表里（对列表归纳 + Euclid 引理 + 素数只有 1 和自身两个因子）。
2. `prod_erase_of_mem` / `perm_cons_erase`：列表删去一个元素后乘积/排列的搬运引理（对列表归纳，`erase_cons_head` / `erase_cons_tail` 分情况）。
3. `prime_factorization_perm`：对 `l.length` 强归纳。取 l 的头 q，由 1. 得 q ∈ m；用 2. 把 m 写成 `m ~ q :: m.erase q`，
   比较乘积并 `Nat.mul_left_cancel` 约掉 q，化归到更短的 l′ 与 m.erase q，用归纳假设。
4. `count` 形式：`List.Perm.count_eq` 直接得到「每个素数的重数相同」。

配合 Basic.lean 的 `exists_prime_factorization`，就得到完整的 FTA：**存在 + 在 Perm 意义下唯一**。

### 2.5 Cantor.lean —— 对角线定理（39 行）

```lean
theorem not_iff_not_self (p : Prop) : ¬ (p ↔ ¬ p)

theorem cantor_no_surjective {α : Type} (f : α → (α → Prop)) :
    ¬ Function.Surjective f

theorem cantor_no_surjective_exists {α : Type} :
    ¬ ∃ f : α → (α → Prop), Function.Surjective f

theorem nat_powerset_uncountable :
    ¬ ∃ f : Nat → (Nat → Prop), Function.Surjective f
```

对任意 `f : α → (α → Prop)`，取对角线集合 `s x := ¬ f x x`。若 f 满射，取 a 使 f a = s，
则 `f a a = ¬ f a a`（由 `congrFun`），与 `not_iff_not_self` 矛盾。
核心库没有 `Set`，幂集直接用 `α → Prop` 表示。

---

## 3. lemma DAG：从证明项自动提取

**做法**（`tools/Dag.lean`）：在 Lean 的 `Environment` 中，对每条登记的定理取出它的**证明项表达式树**，
遍历表达式收集其中出现的常量，只保留本项目公开声明，得到「直接依赖边」。
因此这张图**不是人工标注的知识图谱**，而是从机器验证过的证明本身提取出来的真实依赖关系。

![lemma DAG](artifacts/lemma_dag.png)

- 节点：36（34 个 theorem + 2 个 def：`Prime`、`fact`）
- 边：49
- 层数：6（按「到叶子的最长路径」分层，叶子是只依赖核心库的引理）
- 出度最高的节点：`infinitely_many_primes`（7 条）、`infinitely_many_primes_three_mod_four`（7 条）、
  `prime_dvd_mul`（5 条）、`irrational_sqrt_prime`（5 条）

几条关键链（这也是 agent 复用时可以直接拿去做检索/规划的「路线」）：

```
Prime
 └─ Prime.two_le ─┐
                  ├─ prime_dvd_of_dvd_mul_self ─ irrational_sqrt_prime ─ irrational_sqrt_two
prime_two ────────┘
Prime ─ prime_dvd_mul ─ prime_dvd_of_dvd_mul_self / prime_dvd_prod_imp_mem
fact ─ fact_pos ─ one_le_fact ─ infinitely_many_primes
Prime ─ exists_prime_factorization ─ infinitely_many_primes_three_mod_four
not_iff_not_self ─ cantor_no_surjective ─ cantor_no_surjective_exists / nat_powerset_uncountable
```

DAG 的三种机器可读格式都在 `artifacts/`：JSON（节点/边）、Mermaid（`.mmd`）、Graphviz（`.dot`）。

---

## 4. 验证证据

### 4.1 一键验证

```powershell
pwsh -ExecutionPolicy Bypass -File tools/verify.ps1
```

`artifacts/verify.log` 的要点：

```
## 1. lake build
Build completed successfully (14 jobs).            build exit = 0

## 2. source files and line counts
  Basic.lean: 311 lines
  Cantor.lean: 39 lines
  Euclid.lean: 157 lines
  FTA.lean: 184 lines
  Irrational.lean: 83 lines
  total: 774 lines
  theorem/def/inductive declarations: 45（含 private）

## 3. forbidden keyword scan
  OK: no sorry / admit / native_decide / new axiom found

## 4. #print axioms（25 个主定理）
  （全部只有 propext / Classical.choice / Quot.sound，无 sorryAx；fact_pos 连公理都不依赖）

## 5. independent kernel replay (leanchecker)
leanchecker exit = 0
```

### 4.2 全部主定理的公理审计（节选）

```
'Proofs.prime_two' depends on axioms: [propext, Quot.sound]
'Proofs.fact_pos' does not depend on any axioms
'Proofs.prime_dvd_mul' depends on axioms: [propext, Quot.sound]
'Proofs.exists_prime_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.exists_prime_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.irrational_sqrt_prime' depends on axioms: [propext, Quot.sound]
'Proofs.irrational_sqrt_two' depends on axioms: [propext, Quot.sound]
'Proofs.prime_factorization_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.prime_factorization_unique_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.cantor_no_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.infinitely_many_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.infinitely_many_primes_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`propext`（命题外延）、`Classical.choice`（选择公理）、`Quot.sound`（商类型）是 Lean 自带的标准公理，
在形式化数学中是通行做法。关键点是：**没有 `sorryAx`，也没有任何项目自定义公理**。

### 4.3 关于「独立内核」

工具链自带 `leanchecker`（Lean 官方内核重放检查器）与 `lean4lean`、`nanoda` 等第三方检查器。
本项目验证了 `leanchecker Proofs` 返回 0（通过）。`lean4lean` 对当前 Lean 4.36 olean 格式报
「incompatible header」，属于工具版本兼容问题，未作为证据使用——这里如实记录。

---

## 5. 这次 Agent 流水线的实测过程（时间与分工）

| 时间（20:30 起） | 事件 |
|---|---|
| 20:31–20:35 | 下载 Lean 4.36.0 Windows 版（848 MB，~4.9 MB/s） |
| 20:35–20:36 | 解压（18 秒，32 核机器） |
| 20:36–20:45 | 探测工具链 API（无 Mathlib、无 `ring/linarith/by_contra`、无 `ℕ/ℤ` 记号等），写并验证 `Basic.lean`（311 行） |
| 20:45–20:47 | 建立项目骨架、`AGENT-BRIEF.md`、共享任务板，启动 4 个并行 agent |
| 20:49–20:51 | `Cantor.lean`、`Irrational.lean` 先后交付（均 0 error） |
| 20:52 | `FTA.lean` 交付（0 error，184 行） |
| 20:53 | root 接管 `Euclid.lean`（agent 与 root 发生写覆盖竞态；agent 版本残留 4 个 `decide` 空目标错误，root 修复并保留其更好的辅助引理结构） |
| 20:54–20:56 | 全量 `lake build`、`#print axioms`、`leanchecker`、DAG 提取与渲染、验证日志 |

**总耗时约 25 分钟**（含下载/安装）。对比：同样的经典定理如果由熟练的人类形式化工程师手写，
通常需要数天到数周（取决于是否已有 Mathlib 现成引理可复用）。

**协作方式**（这次真正用了 Agent Teams）：

- 4 个 subagent 各自负责一个文件，**写作用域互不重叠**（`Proofs/Euclid.lean`、`Irrational.lean`、`FTA.lean`、`Cantor.lean`）；
- root 负责 `Basic.lean`、项目骨架、DAG 工具、集成、全量验证与报告；
- 每个 agent 只在**自己的文件**上迭代 `lake env lean`，避免并发 `lake build` 冲突；
- 共享任务板记录任务与写作用域，完成后 root 统一 `lake build` 复验；
- 出现过一次真实竞态：agent 在收到停止指令前覆盖了 root 写的 `Euclid.lean`，root 修复后保留 agent 版本。
  这说明当前「多 agent 并行写同一文件」仍然需要明确的作用域/锁协议。

---

## 6. 这个工作说明了什么、没说明什么

### 说明了什么

1. **形式化成本结构变了**。25 分钟、零手写 LaTeX、零人工核对证明步骤——所有证明由内核检查。
   在「证明已经知道、但需要严格化」的场景里，边际成本已经接近「电费 + 推理 token」。
2. **lemma DAG 是可以自动获得的**。证明项本身就是一张依赖图；`tools/Dag.lean` 用约 100 行代码
   就能从编译产物里提取节点/边。这意味着 agent 可以拿它做检索、规划、并行分解，而不是靠人肉维护知识图谱。
3. **「从零」是可行的**。不用 Mathlib，也能在核心库上把 Euclid 引理、FTA、Cantor 这类结果做完；
   代价是证明更长、更琐碎（没有 `ring`、`linarith`、`simp` 的领域引理）。
4. **失败模式是可观测的**。没有 `sorry` 能混过去：只要编译通过，证明就是真的被内核接受；
   agent 的幻觉会在 `lake build` 处立刻暴露。这比「读起来很顺的 LaTeX 证明」可审计得多。

### 没有说明什么（必须诚实）

1. **没有做出任何新数学**。以上全部是 19–20 世纪的经典定理（且证明思路都是教科书上的）。
   本工作证明的是「已知证明 → 机器验证」的转化效率，不是「发现新定理」。
2. **不等于「理解」**。Lean 检查的是 proof term 的类型正确性；它不判断证明是否有「数学洞察/美感」。
   一个通过 `decide`/`simp` 硬算的证明和一个人性化的证明在编译器眼里等价（虽然本项目没有滥用这一点）。
3. **无 Mathlib 就不能触及现代数学**。代数几何、表示论、分析、概率中的对象，其形式化几乎必须依赖
   Mathlib 级别的库。本项目的「从零」路线适合基础数论/集合论，不代表能直接复刻到前沿。
4. **Agent 仍然需要人类/root 代理纠错**。本次就有 agent 覆盖文件、留下 4 个空目标 `decide` 错误、
   以及最终由 root 接管修复的情况。当前多 agent 形式化的可靠性还不足以「无人值守」。
5. **时间对比有幸存者偏差**。25 分钟里有大量「模型推理 + 工具试错」，而且我们选的是自己非常熟悉的
   经典定理；换成一个不熟悉领域的新定理，效率会显著下降。

---

## 7. 下一步

1. **引入 Mathlib 重做对照组**：同样的定理用 Mathlib 的 `omega/ring/nlinarith/simp` 重写，
   量化「无库 vs 有库」的行数与时间差；再向 `Bertrand 公设`、`Fermat 小定理`、`二次互反律` 推进。
2. **把 lemma DAG 变成 agent 的规划结构**：用 DAG 做引理检索（给一个目标，检索可复用的下游引理）、
   任务分解（叶子先证）、并行调度（同层节点并行，写作用域隔离）。
3. **加固多 agent 写协议**：文件级锁、写前 hash 校验、agent 只能提交 patch 由 root 合并。
4. **交叉验证**：接入 `lean4lean` / `nanoda` 等独立内核实现，对同一批 olean 做二次检查
   （本次 `lean4lean` 版本不兼容，未完成）。
5. **选一个真正有分量的目标**：例如把某个 Erdős 问题的已知证明完整形式化，或形式化某篇论文的核心引理——
   这类工作人工需要数月，正好是检验「agent + lemma DAG」规模化能力的地方。

---

## 8. 复现

```powershell
# 1. 构建
$bin = "$PWD\toolchain\lean-4.36.0-windows\bin"
$env:PATH = "$bin;" + $env:PATH
lake build

# 2. 公理审计 + 无 sorry 扫描 + leanchecker
pwsh -ExecutionPolicy Bypass -File tools/verify.ps1
Get-Content artifacts/verify.log

# 3. 重新生成 lemma DAG
lake env lean tools/Dag.lean
python tools/render_dag.py artifacts/lemma_dag.json artifacts/lemma_dag.png "lemma DAG"

# 4. 任选一个文件单独检查
lake env lean Proofs/Euclid.lean
```

---

## 附：环境

- OS: Windows（x86_64-w64-mingw32）
- CPU: 32 逻辑核；RAM: 31.2 GB；磁盘剩余: 416 GB
- Lean: 4.36.0（commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release）
- Lake: 5.0.0-src+611c117
- 无 Mathlib，无第三方 Lean package
