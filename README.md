# Pure AI Proofs · 纯 AI 生成的 Lean 4 机器验证数学证明

[![verify](https://github.com/Serennity007/pure-ai-proofs/actions/workflows/verify.yml/badge.svg)](https://github.com/Serennity007/pure-ai-proofs/actions/workflows/verify.yml)

> **本仓库 100% 由 AI agent 生成**：所有 Lean 4 证明（以及大部分说明文字）由 DeepSeek Harness 的
> 多 agent 流水线自动生成；人类只提供题目与验收标准（"必须机器验证、不许 sorry"）。
> 每个证明都经过 Lean 4.36 内核检查：`lake build` + `#print axioms` + `leanchecker`，CI 每次提交自动复验。
>
> 仓库地址：<https://github.com/Serennity007/pure-ai-proofs>

## 项目内容：从 Euclid 到算术基本定理

这个项目用 **Lean 4 + Agent + lemma DAG** 的方式，从零开始（**不依赖 Mathlib**）形式化了一批经典数学定理，
所有证明由 Lean 4.36 内核机器验证（无 `sorry`、无额外公理）。

## 1. 项目结构

```
lean4-math-proofs/
├── Proofs.lean              # 库入口（import 所有模块）
├── lakefile.toml            # Lake 构建配置（仅依赖 Lean 核心库）
├── Proofs/
│   ├── Basic.lean           # 基础：素数定义、Euclid 引理、素因子存在性、阶乘、列表乘积、分解存在性
│   ├── Irrational.lean      # √p（p 素数）无理数，含 √2
│   ├── Euclid.lean          # 素数无穷（Euclid）、模 4 余 3 的素数无穷
│   ├── FTA.lean             # 算术基本定理唯一性（素数分解在 Perm 意义下唯一）
│   └── Cantor.lean          # Cantor 对角线定理（幂集不可满射）
├── tools/
│   ├── Dag.lean             # 从 Lean Environment 自动提取证明项依赖，生成 lemma DAG
│   ├── render_dag.py        # 把 DAG 渲染为 PNG
│   └── verify.ps1           # 一键验证脚本（构建 + 无 sorry 扫描 + #print axioms）
├── verify/Axioms.lean       # 所有主定理的 #print axioms 检查
├── artifacts/               # 生成的 lemma DAG（json/mmd/dot/png）与验证日志
├── REPORT-zh.md             # 中文报告（结论、方法、证据、局限）
└── AGENT-BRIEF.md           # 协作规范（并行 agent 使用）
```

## 2. 构建与验证

需要 Lean 4.36.0（本目录 `toolchain/` 下已放置 Windows 版）+ Python3（画 DAG 用）。

```powershell
$bin = "$PWD\toolchain\lean-4.36.0-windows\bin"
$env:PATH = "$bin;" + $env:PATH
lake build                                  # 构建全部模块
lake env lean verify\Axioms.lean            # 打印所有主定理依赖的公理
lake env lean tools\Dag.lean                # 重新生成 lemma DAG（json/mmd/dot）
python tools\render_dag.py artifacts\lemma_dag.json artifacts\lemma_dag.png "lemma DAG"
```

或直接运行 `powershell -ExecutionPolicy Bypass -File tools/verify.ps1`。

## 3. 定理清单

见 `REPORT-zh.md`。核心结果：

- **Euclid 引理**：素数 p 整除 a·b ⇒ p ∣ a 或 p ∣ b（对 a+b 强归纳 / 无穷递降，不依赖 gcd/Bézout）。
- **素数无穷**（Euclid）：∀ n, ∃ p ≥ n，p 素数。
- **模 4 余 3 的素数无穷**：∀ n, ∃ p ≥ n，p 素数且 p % 4 = 3（用 4·P−1 构造 + 唯一分解）。
- **√p 无理数**（p 素数），含 √2：不存在 a、b≠0 使 a² = p·b²（强归纳/无穷递降）。
- **算术基本定理（唯一性）**：两个素数分解列表乘积相等 ⇒ 两列表 Perm；等价地，每个素数的重数（count）相同。
- **Cantor 定理**：不存在 α → (α → Prop) 的满射；自然数幂集不可数。
- **分解存在性**：每个 n ≥ 2 可写成若干素数之积。

## 4. lemma DAG

`tools/Dag.lean` 直接在 Lean 环境中遍历每条定理的**证明项表达式树**，收集其中直接引用的本项目常量，
因此 DAG 是从机器验证的证明本身自动提取的，不是人工画的关系图。产物：
`artifacts/lemma_dag.json`、`lemma_dag.mmd`、`lemma_dag.dot`、`lemma_dag.png`。

## 5. 说明

- 全部代码仅依赖 Lean 4 核心库（Init/Std），无 Mathlib、无第三方 package。
- 每个主定理的 `#print axioms` 只出现 `propext` / `Classical.choice` / `Quot.sound`（Lean 标准公理），
  从不出现 `sorryAx`。
- 这些是经典定理的形式化，不是新数学；本项目的意义在于展示 "Lean4 + Agent + lemma DAG" 流水线的
  可行性与验证成本，详见 `REPORT-zh.md`。
