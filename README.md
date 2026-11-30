# Pure AI Proofs · 纯 AI 生成的 Lean 4 机器验证数学证明

[![verify](https://github.com/Serennity007/pure-ai-proofs/actions/workflows/verify.yml/badge.svg)](https://github.com/Serennity007/pure-ai-proofs/actions/workflows/verify.yml)

> **本仓库 100% 由 AI agent 生成**：所有 Lean 4 证明（以及大部分说明文字）由 DeepSeek Harness 的
> 多 agent 流水线自动生成；人类只提供题目与验收标准（"必须机器验证、不许 sorry"）。
> 每个证明都经过 Lean 4.36 内核检查：`lake build` + `#print axioms` + `leanchecker`，CI 每次提交自动复验。
>
> 仓库地址：<https://github.com/Serennity007/pure-ai-proofs>

## 两个版本

- **v1.0.0**（2026-11-30 傍晚，约 25 分钟）：Euclid 引理 / 素数无穷 / 模 4 余 3 素数无穷 /
  √p 无理数 / 算术基本定理唯一性 / Cantor 对角线定理。**774 行，25 个主定理**。
- **v2.0.0**（2026-11-30 深夜，约 15 分钟）：新增
  **Fermat 小定理**（置换乘积证明 + 一般形式）、
  **无穷多素数 ≡ 1 (mod 4)**（Euler 判别法）、
  **无穷多素数 ≡ 1 (mod 3)**（x²+x+1 + 阶 3 论证），
  以及模同余框架与 FLT 所需的列表引理。**1707 行，36 个主定理**。

## 项目结构

```
pure-ai-proofs/
├── Proofs.lean                  # 库入口（import 全部 10 个模块）
├── lakefile.toml / lean-toolchain
├── Proofs/
│   ├── Basic.lean               # 素数、Euclid 引理、素因子、阶乘、列表乘积、分解存在性
│   ├── Congruence.lean          # 模同余 ModEq：加法/乘法/幂/减法/消去、与整除互推
│   ├── ListExtra.lean           # Perm 保乘积、nodup_map、perm_of_nodup、prod_map_mul
│   ├── Fermat.lean              # Fermat 小定理（置换乘积）+ 一般形式 p ∣ a^p - a
│   ├── PrimesOneMod4.lean       # 无穷多素数 ≡ 1 (mod 4)
│   ├── PrimesOneMod3.lean       # 无穷多素数 ≡ 1 (mod 3)
│   ├── Irrational.lean          # √p（p 素数）无理数，含 √2
│   ├── Euclid.lean              # 素数无穷、素数 ≡ 3 (mod 4) 无穷
│   ├── FTA.lean                 # 算术基本定理唯一性（Perm / count）
│   └── Cantor.lean              # Cantor 对角线定理（幂集不可满射）
├── tools/
│   ├── Dag.lean                 # 从 Lean Environment 自动提取 lemma 依赖 DAG
│   ├── render_dag.py            # DAG → PNG
│   └── verify.ps1               # 一键验证（build + 无 sorry 扫描 + axioms + leanchecker）
├── verify/Axioms.lean           # 36 个主定理的 #print axioms
├── artifacts/                   # lemma DAG（json/mmd/dot/png）+ verify.log
├── REPORT-zh.md                 # 中文详细报告
├── TEXTBOOK-zh.md               # 教材式讲义（从 Euclid 到 Fermat 小定理）
└── AGENT-BRIEF.md               # 并行 agent 协作规范
```

## 核心结果

- **Euclid 引理**：素数 p 整除 a·b ⇒ p ∣ a 或 p ∣ b（对 a+b 强归纳 / 无穷递降，不用 gcd/Bézout）。
- **素数无穷多**（Euclid）；**素数 ≡ 3 (mod 4) 无穷多**；**素数 ≡ 1 (mod 4) 无穷多**；**素数 ≡ 1 (mod 3) 无穷多**。
- **Fermat 小定理**：p 素数且 p ∤ a ⇒ a^(p−1) ≡ 1 (mod p)；一般形式 p ∣ a^p − a。
- **√p 无理数**（p 素数），含 √2：不存在 a、b ≠ 0 使 a² = p·b²。
- **算术基本定理**：分解存在 + 唯一性（素数分解列表乘积相等 ⇒ Perm；每个素数的 count 相同）。
- **Cantor 定理**：不存在 α → (α → Prop) 的满射；自然数幂集不可数。

## 构建与验证

需要 Lean 4.36.0（`lean-toolchain` 已 pin，用 elan 会自动安装）+ Python3（画 DAG 用）。

```powershell
lake build
lake env lean verify/Axioms.lean
pwsh -ExecutionPolicy Bypass -File tools/verify.ps1
lake env lean tools/Dag.lean
python tools/render_dag.py artifacts/lemma_dag.json artifacts/lemma_dag.png "lemma DAG"
```

## lemma DAG（自动提取）

`tools/Dag.lean` 直接在 Lean 环境中遍历每条定理的**证明项表达式树**，收集其中直接引用的本项目常量，
因此 DAG 是从机器验证的证明本身自动提取的，不是人工画的关系图：
**64 节点、133 条边、7 层**。产物在 `artifacts/` 下（json / mmd / dot / png）。

![lemma DAG](artifacts/lemma_dag.png)

## 教材式讲义

`TEXTBOOK-zh.md` 是一份配套的**可机器验证的初等数论讲义**：7 章正文、完整证明、Lean 对照与习题，
所有定理都对应仓库中已通过内核检查的形式化证明。

## 说明

- 全部代码仅依赖 Lean 4 核心库（Init/Std），无 Mathlib、无第三方 package。
- 每个主定理的 `#print axioms` 只出现 `propext` / `Classical.choice` / `Quot.sound`（Lean 标准公理），
  从不出现 `sorryAx`；CI 里还会用 `leanchecker` 做独立内核重放。
- 这些是经典定理的形式化，**不是新数学**；本项目的意义在于展示
  "Lean4 + Agent + lemma DAG" 流水线的可行性与验证成本，详见 `REPORT-zh.md`。
- v2 的 FLT 与两个 Dirichlet 特例是「新的形式化」而非「新的定理」——这一点在 REPORT 里明确区分。