# 可机器验证的初等数论
### 从 Euclid 到 Fermat 小定理（教材式讲义）

> 本讲义配套 Lean 4 形式化仓库：<https://github.com/Serennity007/pure-ai-proofs>
>
> 讲义中每个定理都在 Lean 4.36 中从零证明（**不依赖 Mathlib**），
> 每个证明只使用 Lean 核心库与项目自身的前置定理；定理名与文件位置见各节末尾的
> 「Lean 对照」。所有代码经 `lake build`、`#print axioms`、`leanchecker` 内核检查，
> 无 `sorry`、无自定义公理。

---

## 前言

### 这份讲义是什么

一份**可机器验证的初等数论讲义**：每一条定理都有完整的、可以直接翻译成 Lean 4 的证明。
它不是「AI 生成、未经检验的数学」，而是「证明被内核逐句检查过的数学」。

读者只需要：集合与函数的基本概念、数学归纳法、整除的定义。所有超出这些的内容
（带余除法、强归纳、置换与排列、同余）都会在用到的地方给出证明或精确引用。

### 约定

- `ℕ = {0, 1, 2, ...}`（Lean 中写作 `Nat`）。
- `a ∣ b` 表示存在 `c` 使 `b = a·c`；特别地 `a ∣ 0` 对一切 `a` 成立，`0 ∣ b` 当且仅当 `b = 0`。
- 本讲义中的「素数」一律指 `p ≥ 2` 且只有 `1` 与 `p` 两个正因子的自然数。
- Lean 侧所有定理都在命名空间 `Proofs` 下，例如 `Proofs.prime_dvd_mul`。

### Lean 代码在哪里

| 讲义章节 | Lean 文件 |
|---|---|
| 第 1 章 整除与 Euclid 引理 | `Proofs/Basic.lean` |
| 第 2 章 素数无穷多 | `Proofs/Euclid.lean` |
| 第 3 章 无理数 | `Proofs/Irrational.lean` |
| 第 4 章 算术基本定理 | `Proofs/FTA.lean`、`Proofs/Basic.lean` |
| 第 5 章 同余与 Fermat 小定理 | `Proofs/Congruence.lean`、`Proofs/ListExtra.lean`、`Proofs/Fermat.lean` |
| 第 6 章 素数 ≡ 1 (mod 4)、(mod 3) | `Proofs/PrimesOneMod4.lean`、`Proofs/PrimesOneMod3.lean` |
| 第 7 章 Cantor 对角线 | `Proofs/Cantor.lean` |

---

## 第 1 章 整除、素数、Euclid 引理

### 定义 1.1（整除）

对 `a, b ∈ ℕ`，称 `a` 整除 `b`（记 `a ∣ b`），若存在 `c ∈ ℕ` 使 `b = a·c`。

### 定义 1.2（素数）

`p ∈ ℕ` 是素数，若 `p ≥ 2` 且对任意 `d ∈ ℕ`，`d ∣ p` 蕴含 `d = 1` 或 `d = p`。

### 定理 1.3（带余除法）

对任意 `a, n ∈ ℕ`，存在唯一的 `q, r ∈ ℕ` 使 `a = n·q + r` 且 `r < n`（`n > 0`）。

**证明**：这就是欧几里得算法中的除法步骤；本讲义直接使用 Lean 核心库的
`Nat.div_add_mod`：`n * (a / n) + a % n = a`，以及 `Nat.mod_lt`：`a % n < n`（`n > 0`）。

> Lean 对照：`Nat.div_add_mod`、`Nat.mod_lt`（核心库）。

### 定理 1.4（Euclid 引理）

设 `p` 是素数，`a, b ∈ ℕ`。若 `p ∣ a·b`，则 `p ∣ a` 或 `p ∣ b`。

**证明**（对 `a + b` 的强归纳 / 无穷递降）：

反设存在反例。取所有反例 ` (a, b)` 中 `a + b` 最小者。

若 `a = 0`，则 `p ∣ 0 = a`，矛盾；同理 `b ≠ 0`。

**情形 1：`p ≤ a`。** 由定理 1.3 写 `a = p·(a/p) + (a % p)`。

- 若 `a % p = 0`，则 `p ∣ a`，矛盾。
- 否则 `0 < a % p < p`。由条件
  `a·b = p·((a/p)·b) + (a % p)·b`，
  且 `p` 整除左式与第一项，故 `p ∣ (a % p)·b`。而
  `(a % p) + b < a + b`，
  与 ` (a, b)` 的最小性矛盾。

**情形 2：`a < p`。**

- 若 `a = 1`，则 `p ∣ b`（因为 `p ∣ 1·b`），矛盾。
- 否则 `2 ≤ a < p`。由于 `p` 是素数而 `a ∣ p` 不可能（否则 `a = 1` 或 `a = p`，均与 `2 ≤ a < p` 矛盾），
  由定理 1.3 写 `p = a·(p/a) + (p % a)` 且 `0 < p % a < a`。
  由 `p ∣ a·b` 得 `p ∣ (p % a)·b`（乘以 `b` 后相减），而
  `(p % a) + b < a + b`，
  与最小性矛盾。∎

> Lean 对照：`Proofs.prime_dvd_mul`。形式化时把「最小反例」实现为对 `a + b` 的 `Nat.strongRecOn`。

### 推论 1.5（平方形式）

若 `p` 是素数且 `p ∣ a²`，则 `p ∣ a`。

> Lean 对照：`Proofs.prime_dvd_of_dvd_mul_self`。

### 习题 1

1. 不使用定理 1.4，直接证明：若 `p` 是素数且 `p ∣ a·b` 且 `p < a, b`，则 `p ∣ a` 或 `p ∣ b`。（提示：对比 `a` 与 `p` 的大小分情况。）
2. 证明 `2` 是素数；证明若 `p` 是素数则 `p ≠ 0, 1`。
3. 证明：若 `a ∣ b` 且 `a ∣ b + 1`，则 `a = 1`。

---

## 第 2 章 素数无穷多

### 定理 2.1（Euclid）

对任意 `n ∈ ℕ`，存在素数 `p` 使 `p ≥ n`。

**证明**：令 `N = n! + 1`（阶乘：`0! = 1`，`(k+1)! = (k+1)·k!`）。因 `n! ≥ 1`，`N ≥ 2`，故 `N` 有素因子（引理 2.2）。取素数 `p ∣ N`。

若 `p ≤ n`，则 `p` 是 `n!` 的因子，故 `p ∣ n!`；于是 `p ∣ N - n! = 1`，与 `p ≥ 2` 矛盾。所以 `p > n`，即 `p ≥ n`。∎

> Lean 对照：`Proofs.infinitely_many_primes`；依赖 `Proofs.fact`、`Proofs.dvd_fact`、`Proofs.exists_prime_dvd`。

### 引理 2.2（素因子存在）

每个 `n ≥ 2` 都有素因子 `p ∣ n`。

**证明**：对 `n` 强归纳。若 `n` 本身是素数，取 `p = n`。否则存在真因子 `1 < d < n`；由归纳假设 `d` 有素因子 `p`；`p ∣ d ∣ n`。∎

> Lean 对照：`Proofs.exists_prime_dvd`。

### 引理 2.3（因子分解存在）

每个 `n ≥ 2` 都可以写成有限个素数之积。

**证明**：对 `n` 强归纳。若 `n` 是素数，`n` 本身即可；否则取真因子 `d`（`2 ≤ d < n`），
设 `n = d·(n/d)`；对 `d` 与 `n/d` 分别用归纳假设，把两个素数列表连接起来。∎

> Lean 对照：`Proofs.exists_prime_factorization`（列表乘积）与 `Proofs.Basic` 中的 `List.prod` 引理。

### 定理 2.4（素数 ≡ 3 (mod 4) 无穷多）

对任意 `n` 存在素数 `p ≥ n` 且 `p % 4 = 3`。

**证明**：令 `P` 为所有满足 `m ≤ n`、`m % 4 = 3` 的正整数之积（空积为 1），`N = 4P - 1`。

- `P ≥ 1`，故 `N ≥ 3`，且 `N % 4 = 3`，`N` 为奇数。
- 由引理 2.3 把 `N` 分解为素数之积 `N = q₁···q_k`。若所有 `qᵢ % 4 = 1`，则
  `N % 4 = 1`（因为两个 `≡1 (mod 4)` 的数之积仍 `≡1`），与 `N % 4 = 3` 矛盾。
  故某个 `q = qᵢ` 满足 `q % 4 ≠ 1`；`q` 是奇素数，故 `q % 4 = 3`。
- 若 `q ≤ n`，则 `q` 出现在乘积 `P` 中，故 `q ∣ P`，从而 `q ∣ 4P`；又 `q ∣ N = 4P - 1`
  给出 `q ∣ 4P - (4P-1) = 1`，与 `q ≥ 2` 矛盾。所以 `q > n`。∎

> Lean 对照：`Proofs.infinitely_many_primes_three_mod_four`。
> 关键技巧：`P` 只需要取「所有 ≤ n 且 ≡3 (mod 4) 的数」之积，不必只取素数——
> 反证只需要「`q ≤ n` 且 `q ≡ 3 (mod 4) ⇒ q 出现在 P 中」。

### 习题 2

1. 证明：`n! + 2, n! + 3, …, n! + n` 全是合数。
2. 证明定理 2.4 中 `P` 可以替换为「不超过 n 的所有素数之积」时，证明需要额外说明什么。
3. 形式化「素数 ≡ 2 (mod 3) 无穷多」（提示：`N = 3P - 1`）。

---

## 第 3 章 无理数：`√2` 与 `√p`

### 定理 3.1

不存在 `a, b ∈ ℕ`、`b ≠ 0` 使 `a² = 2b²`。即 `√2` 是无理数。

**证明**（无穷递降）：反设存在，取 `a` 最小的解 `(a, b)`。

- 由 `a² = 2b²` 知 `2 ∣ a²`，由推论 1.5 得 `2 ∣ a`。写 `a = 2a′`，代入得 `4a′² = 2b²`，即 `2a′² = b²`。
- 于是 `2 ∣ b²`，故 `2 ∣ b`，写 `b = 2b′`，代回得 `a′² = 2b′²`。
- 但 `a′ < a`（因为 `a = 2a′` 且 `a > 0`），与 `a` 的最小性矛盾。∎

### 定理 3.2（一般形式）

设 `p` 是素数，则不存在 `a, b ∈ ℕ`、`b ≠ 0` 使 `a² = p·b²`。

**证明**：与定理 3.1 相同，只是把 `2` 换成素数 `p`，反复使用推论 1.5 与
`p` 的整除性。∎

> Lean 对照：`Proofs.irrational_sqrt_two`、`Proofs.irrational_sqrt_prime`。
> 形式化关键：`(p·a′)² = p·(p·a′²)` 的乘法重排；核心库没有 `ring`，需要显式
> `Nat.mul_assoc / Nat.mul_comm / Nat.mul_left_comm` 重写，并构造引理
> `Proofs.mul_self_mul_self`。

### 习题 3

1. 证明 `√3`、`√5` 是无理数。
2. 证明若整数 `n` 不是完全平方数，则 `√n` 是无理数。（提示：对 `n` 的素因子分解用推论 1.5。）

---

## 第 4 章 算术基本定理

### 定理 4.1（存在性）

每个 `n ≥ 2` 都是有限个素数之积（重数计入）。

> 见引理 2.3；Lean 对照：`Proofs.exists_prime_factorization`。

### 定理 4.2（唯一性，`Perm` 形式）

设 `l, m` 是两个素数列表（`l` 中每个元素是素数，`m` 同理），且
`l.prod = m.prod`。则 `l` 与 `m` 互为排列（`l.Perm m`）。

**证明思路**：

1. 若素数 `p` 整除素数列表的乘积，则 `p` 出现在该列表中（对列表长度归纳，使用 Euclid 引理 1.4）。
2. 若 `q` 出现在列表 `l` 中，则 `l.prod = q·(l.erase q).prod`（对列表归纳，分头元素是否为 `q`）。
3. 对 `l` 的长度强归纳：取 `l` 的头 `q`（`l = q :: l′`）。由 1，`q` 出现在 `m` 中；
   由 2，`m` 与 `q :: (m.erase q)` 互为排列，且乘积相等给出
   `q·l′.prod = q·(m.erase q).prod`，约去 `q` 得 `l′.prod = (m.erase q).prod`。对更短的
   `l′` 用归纳假设得 `l′.Perm (m.erase q)`；两边添上 `q` 再与 `m` 排列复合即可。∎

> Lean 对照：`Proofs.prime_factorization_perm`，及其推论
> `Proofs.prime_factorization_unique_counts`（每个素数在两列表中的 `count` 相同）。

### 习题 4

1. 用算术基本定理证明：若 `a² = b³`，则 `a` 是某个数的立方、`b` 是某个数的平方。
2. 证明 `√2` 的无理性也可由算术基本定理推出（与第 3 章对照）。

---

## 第 5 章 同余与 Fermat 小定理

### 定义 5.1（同余）

对 `n > 0`，记 `a ≡ b (mod n)` 当且仅当 `a % n = b % n`（Lean：`Proofs.ModEq a b n`）。

### 引理 5.2（同余的基本性质）

- `a ≡ a`，`a ≡ b ⇒ b ≡ a`，`a ≡ b ≡ c ⇒ a ≡ c`；
- `a ≡ a′`、`b ≡ b′` ⇒ `a + b ≡ a′ + b′`、`a·b ≡ a′·b′`；
- `a ≡ a′ ⇒ a^k ≡ a′^k`；
- `a ≡ 0 (mod n)` 当且仅当 `n ∣ a`；
- 若 `b ≤ a` 且 `n ∣ a - b`，则 `a ≡ b (mod n)`；反之，若 `a ≡ b` 则 `n ∣ a - b`。

> Lean 对照：`Proofs.Congruence` 中的 `modEq_refl / symm / trans / add / mul / pow /
> modEq_zero_iff_dvd / modEq_of_dvd / dvd_of_modEq / modEq_sub` 等。

### 定理 5.3（Fermat 小定理，互素形式）

设 `p` 是素数，`p ∤ a`。则 `a^(p-1) ≡ 1 (mod p)`。

**证明**（置换乘积）：

令 `L = [1, 2, …, p-1]`，记 `f(k) = (a·k) % p`。

1. **`f` 把 `L` 映入 `L`**：`f(k) < p` 显然；若 `f(k) = 0`，则 `p ∣ a·k`，由 Euclid 引理与
   `p ∤ a` 得 `p ∣ k`，但 `1 ≤ k < p`，矛盾。故 `1 ≤ f(k) ≤ p-1`。
2. **`f` 在 `L` 上单射**：若 `f(x) = f(y)`，则 `a·x ≡ a·y (mod p)`，故
   `p ∣ a·x - a·y`（不妨 `y ≤ x`），即 `p ∣ a·(x-y)`；由 Euclid 引理与 `p ∤ a` 得
   `p ∣ x - y`。而 `0 ≤ x - y < p`，故 `x - y = 0`，即 `x = y`。
3. 于是 `L.map f` 是 `L` 的一个排列（两者都无重复元素、长度相同、元素互相包含）。
   排列保乘积：
   ``
   ∏_{k=1}^{p-1} f(k) = ∏_{k=1}^{p-1} k = (p-1)!
   ``
4. 而每个 `f(k) = (a·k) % p` 与 `a·k` 模 `p` 同余，故
   ``
   (p-1)! ≡ a^(p-1)·(p-1)!  (mod p)
   ``
5. 又 `p ∤ (p-1)!`（否则 `p` 整除某个 `k ≤ p-1`，而 `0 < k < p` 不可能）。
   由 Euclid 引理约去 ` (p-1)!`：
   ``
   a^(p-1) ≡ 1  (mod p)
   ``
   ∎

> Lean 对照：`Proofs.pow_pred_modEq_one`。所需列表引理见 `Proofs/ListExtra.lean`：
> `perm_prod_eq`、`nodup_map`、`perm_of_nodup`、`prod_map_mul`。

### 定理 5.4（一般形式）

对素数 `p` 与任意 `a ∈ ℕ`，`p ∣ a^p - a`。

**证明**：若 `p ∣ a`，写 `a = pk`，则 `p ∣ a^p` 且 `p ∣ a`，故 `p ∣ a^p - a`。
若 `p ∤ a`，由定理 5.3 得 `a^(p-1) ≡ 1 (mod p)`；两边乘以 `a` 得 `a^p ≡ a (mod p)`，
再由引理 5.2 得 `p ∣ a^p - a`。∎

> Lean 对照：`Proofs.prime_dvd_pow_sub_self`。

### 习题 5

1. 用 Fermat 小定理证明：对素数 `p`，`a^p ≡ a (mod p)`。（这其实就是定理 5.4。）
2. 证明 `p ∣ a^(p-1) - 1` 与 `p ∣ a^p - a` 的等价关系（当 `p ∤ a` 时）。
3. 举例说明：`p` 为合数时定理 5.3 不成立（如 `p = 4, a = 2`）。

---

## 第 6 章 算术级数中的素数：两个特例

### 定理 6.1（无穷多素数 ≡ 1 (mod 4)）

对任意 `n` 存在素数 `p ≥ n` 且 `p % 4 = 1`。

**证明**：令 `P` 为所有满足 `m ≤ n`、`m % 4 = 1` 的正整数之积，`N = (2P)² + 1`。

1. `N` 是奇数，故其素因子 `q` 是奇素数（`q ≥ 3`）。
2. `q ∤ 2P`：否则 `q ∣ (2P)²` 且 `q ∣ N`，于是 `q ∣ 1`，矛盾。
3. 由 `q ∣ N` 得 `(2P)² ≡ -1 (mod q)`。
4. 由 Fermat 小定理，`(2P)^(q-1) ≡ 1 (mod q)`。写 `k = (q-1)/2`，则
   `(2P)^(q-1) = ((2P)²)^k ≡ (-1)^k (mod q)`。
5. 若 `k` 为奇数，则 `(q-1)^k ≡ q-1 (mod q)`，与 `≡ 1` 矛盾（推出 `q ∣ 2`，而 `q ≥ 3`）。
   故 `k` 为偶数，即 `q - 1 = 2k = 4·(k/2)` 是 `4` 的倍数，所以 **`q ≡ 1 (mod 4)`**。
6. 若 `q ≤ n`，则 `q` 出现在乘积 `P` 中，故 `q ∣ P`，从而 `q ∣ 2P`，与第 2 步矛盾。
   因此 `q > n`。∎

> Lean 对照：`Proofs.infinitely_many_primes_one_mod_four`。
> 实现细节：先证明两个私有引理——`(q-1)² ≡ 1 (mod q)`（利用 Nat 恒等式
> `(q-1)(q-1) = q(q-2) + 1`，`q ≥ 2`）和「`q ∣ y+1 ⇒ y ≡ q-1 (mod q)`」。

### 定理 6.2（无穷多素数 ≡ 1 (mod 3)）

对任意 `n` 存在素数 `p ≥ n` 且 `p % 3 = 1`。

**证明**：令 `P` 为所有满足 `m ≤ n`、`m % 3 = 1` 的正整数之积，`x = 3P`，`N = x² + x + 1`。

1. `N ≡ 1 (mod 3)`，所以 `3 ∤ N`；`N` 是奇数，所以 `2 ∤ N`。因此 `q ∣ N` 的素因子 `q ≥ 5`。
2. `q ∤ x`：否则 `q ∣ x`、`q ∣ x²`、`q ∣ N = x² + x + 1`，于是 `q ∣ 1`，矛盾。
3. 由 `q ∣ N` 得 `q ∣ x·N`；而 `x·N - N = x³ - 1`，故 `q ∣ x³ - 1`，即 **`x³ ≡ 1 (mod q)`**。
4. Fermat 小定理：`x^(q-1) ≡ 1 (mod q)`。写 `q - 1 = 3k + r`（`0 ≤ r < 3`），则
   `x^(q-1) = (x³)^k·x^r ≡ x^r (mod q)`，故 **`x^r ≡ 1 (mod q)`**。
5. 分情况：
   - `r = 0`：`3 ∣ q - 1`，即 `q ≡ 1 (mod 3)`，完成；
   - `r = 1`：`x ≡ 1 (mod q)`，于是 `N = x² + x + 1 ≡ 3 (mod q)`；结合 `q ∣ N` 得
     `q ∣ 3`，与 `q ≥ 5` 矛盾；
   - `r = 2`：`x² ≡ 1 (mod q)`；两边乘 `x` 得 `x³ ≡ x (mod q)`；又 `x³ ≡ 1`，故 `x ≡ 1`，化归 `r = 1` 的矛盾。
6. 于是 `q ≡ 1 (mod 3)`；若 `q ≤ n`，则 `q` 出现在 `P` 中，`q ∣ P` ⇒ `q ∣ 3P = x`，与第 2 步矛盾。
   故 `q > n`。∎

> Lean 对照：`Proofs.infinitely_many_primes_one_mod_three`。

### 注（Dirichlet 定理）

一般地，若 `gcd(a, m) = 1`，则模 `m` 余 `a` 的素数有无穷多（Dirichlet，1837）。
上面的 `m = 3, 4` 特例有初等证明；一般情形需要解析数论，超出本讲义范围。

### 习题 6

1. 说明为什么定理 6.1、6.2 的证明都依赖 Fermat 小定理。
2. 用定理 6.1 的构造给出显式的素数下界表达式（例如：下一个 ≡1 (mod 4) 的素数 ≤ (2P)² + 1）。
3. 补全定理 6.2 中 r = 2 情形化归到 r = 1 的全部细节（特别是 `(x² ≡ 1) ∧ (x³ ≡ 1) ⇒ x ≡ 1` 的推导）。

---

## 第 7 章 Cantor 对角线定理

### 定理 7.1

不存在满射 `f : α → (α → 	ext{Prop})`。

**证明**：反设 `f` 是满射。定义对角线集合
`S(x) :⇔ ¬ f(x)(x)`。
由满射性取 `a` 使 `f(a) = S`。于是
`S(a) ⇔ ¬ f(a)(a) ⇔ ¬ S(a)`，矛盾。∎

### 推论 7.2

不存在满射 `f : ℕ → (ℕ → 	ext{Prop})`；自然数的幂集不可数。

> Lean 对照：`Proofs.cantor_no_surjective`、`Proofs.nat_powerset_uncountable`。

### 习题 7

1. 证明：不存在单射 `g : (α → 	ext{Prop}) → α`（提示：若有，取 `f` 为 `g` 的逆并构造满射，或用选择公理）。
2. 说明为什么 Cantor 定理不需要选择公理，而上述习题可能需要。

---

## 附录 A：本讲义对应的 Lean 定理一览

| 讲义 | Lean 定理（`Proofs.` 前缀） |
|---|---|
| 定理 1.4 | `prime_dvd_mul` |
| 推论 1.5 | `prime_dvd_of_dvd_mul_self` |
| 定理 2.1 | `infinitely_many_primes` |
| 引理 2.2 | `exists_prime_dvd` |
| 引理 2.3 | `exists_prime_factorization` |
| 定理 2.4 | `infinitely_many_primes_three_mod_four` |
| 定理 3.1 | `irrational_sqrt_two` |
| 定理 3.2 | `irrational_sqrt_prime` |
| 定理 4.2 | `prime_factorization_perm`、`prime_factorization_unique_counts` |
| 定理 5.3 | `pow_pred_modEq_one` |
| 定理 5.4 | `prime_dvd_pow_sub_self` |
| 定理 6.1 | `infinitely_many_primes_one_mod_four` |
| 定理 6.2 | `infinitely_many_primes_one_mod_three` |
| 定理 7.1 | `cantor_no_surjective` |

## 附录 B：不依赖 Mathlib 的 Lean 证明工程笔记

1. **没有 `ring` / `linarith`**：乘法恒等式要显式用
   `Nat.mul_assoc / Nat.mul_comm / Nat.mul_left_comm` 重写，或写成 `calc` 链。
2. **`rw` 重写所有出现位置**：遇到 `a = n·(a/n) + a%n` 这类「一个变量在更复杂项里再次出现」的等式，
   直接 `rw` 会把 `a/n` 里的 `a` 也重写坏。正确做法是先 `have` 出中间等式，
   或者把复杂项 `generalize` 成原子再处理。
3. **`omega` 的边界**：能处理线性 Nat/Int（含对常数的 `/`, ``%），不能处理乘法、整除、幂；
   在含除法/取模的上下文里经常「找不到约束」，需要先 `have` 出线性事实。
4. **强归纳**：核心库用 `Nat.strongRecOn`：`refine Nat.strongRecOn n ?_`。
5. **列表与排列**：`List.Perm` 的构造子是 `nil / cons / swap / trans`；核心库没有
   `List.Perm.prod_eq`，需要自己证明（见 `Proofs.perm_prod_eq`）。

## 附录 C：验证方式

```powershell
git clone https://github.com/Serennity007/pure-ai-proofs.git
cd pure-ai-proofs
lake build                              # 全部模块
pwsh -ExecutionPolicy Bypass -File tools/verify.ps1
```

`verify.ps1` 会执行：`lake build`、扫描 `sorry/admit/native_decide/新 axiom`、
对 36 个主定理运行 `#print axioms`、并用 `leanchecker` 做独立内核重放。
全部输出保存在 `artifacts/verify.log`。CI 在每次 push 时于干净 runner 上自动重跑同样的检查。

---

## 结语：这份讲义「新」在哪里

数学内容全部是已知的经典结果（Euclid、Fermat、Dirichlet 特例、Cantor）。
它「新」的地方在于：每一条定理的证明都已经被机器逐句检查，读者可以信任结论，
而不必依赖作者或审稿人；并且所有形式化代码都可以在 GitHub 上复现、修改、扩展。

这与「新数学」（提出并证明前所未有的定理）是两件事——本讲义没有提出新定理。