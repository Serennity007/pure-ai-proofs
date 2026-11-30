/-
  Proofs/Cantor.lean

  Cantor 对角线定理：不存在从 `α` 到其幂集 `α → Prop` 的满射。
  只用 Lean 4 核心库（Init/Std），不依赖 Mathlib，也不依赖 Proofs.Basic。
-/

namespace Proofs

/-- 一个命题不能与自身的否定等价。 -/
theorem not_iff_not_self (p : Prop) : ¬ (p ↔ ¬ p) := by
  intro h
  by_cases hp : p
  · exact (h.mp hp) hp
  · exact hp (h.mpr hp)

/-- Cantor 对角线定理：不存在 `α → (α → Prop)` 的满射。 -/
theorem cantor_no_surjective {α : Type} (f : α → (α → Prop)) :
    ¬ Function.Surjective f := by
  intro hf
  obtain ⟨a, ha⟩ := hf (fun x => ¬ f x x)
  have hsa : f a a = ¬ f a a := congrFun ha a
  exact not_iff_not_self (f a a) (Iff.of_eq hsa)

/-- 不存在从 `α` 到其幂集的满射（存在量词形式）。 -/
theorem cantor_no_surjective_exists {α : Type} :
    ¬ ∃ f : α → (α → Prop), Function.Surjective f := by
  intro h
  obtain ⟨f, hf⟩ := h
  exact cantor_no_surjective f hf

/-- Nat 的幂集不可数：不存在 `Nat → (Nat → Prop)` 的满射。 -/
theorem nat_powerset_uncountable :
    ¬ ∃ f : Nat → (Nat → Prop), Function.Surjective f := by
  intro h
  obtain ⟨f, hf⟩ := h
  exact cantor_no_surjective f hf

end Proofs
