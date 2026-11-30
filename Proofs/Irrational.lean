/-
  Proofs/Irrational.lean

  √p（p 为素数）是无理数：不存在正整数 a, b 使 a² = p·b²。
  证明用对 a 的强归纳（无穷递降）：
    p ∣ a² ⇒ p ∣ a，写 a = p·a'，代回得 a'² = p·b'²（b = p·b'），
    且 0 < a' < a，与 a 的最小性矛盾。

  只依赖 Lean 4 核心库与 Proofs.Basic。
-/

import Proofs.Basic

open Proofs

namespace Proofs

/-- 辅助等式：(p * x) * (p * x) = p * (p * (x * x))。 -/
theorem mul_self_mul_self (p x : Nat) : (p * x) * (p * x) = p * (p * (x * x)) := by
  rw [Nat.mul_assoc p x (p * x)]
  rw [← Nat.mul_assoc x p x]
  rw [Nat.mul_comm x p]
  rw [Nat.mul_assoc p x x]

/-- 素数 p 的平方根是无理数：若 b ≠ 0，则 a * a ≠ p * (b * b)。 -/
theorem irrational_sqrt_prime {p : Nat} (hp : Prime p) :
    ∀ a b : Nat, b ≠ 0 → a * a ≠ p * (b * b) := by
  intro a
  refine Nat.strongRecOn (motive := fun n => ∀ b : Nat, b ≠ 0 → n * n ≠ p * (b * b)) a ?_
  intro a ih b hb h
  -- 基本正性
  have hp0 : 0 < p := hp.pos
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb
  have hbb0 : 0 < b * b := Nat.mul_pos hb0 hb0
  have hpb0 : 0 < p * (b * b) := Nat.mul_pos hp0 hbb0
  -- a ≠ 0，否则 p * (b * b) = 0
  have ha_ne : a ≠ 0 := by
    intro ha
    have h0 : p * (b * b) = 0 := by
      rw [← h, ha, Nat.zero_mul]
    exact Nat.ne_of_gt hpb0 h0
  -- p ∣ a * a，故 p ∣ a
  have hdvd : p ∣ a * a := ⟨b * b, h⟩
  have hpa : p ∣ a := prime_dvd_of_dvd_mul_self hp hdvd
  rcases hpa with ⟨a', ha'⟩
  -- a' ≠ 0，从而 0 < a'
  have ha'_ne : a' ≠ 0 := by
    intro h0
    apply ha_ne
    rw [ha', h0, Nat.mul_zero]
  have ha'0 : 0 < a' := Nat.pos_of_ne_zero ha'_ne
  -- a' < a
  have ha'lt : a' < a := by
    have h1 : a' < 2 * a' := by omega
    have h2 : 2 * a' ≤ a := by
      rw [ha']
      exact Nat.mul_le_mul_right a' hp.two_le
    exact Nat.lt_of_lt_of_le h1 h2
  -- 代回：p * (a' * a') = b * b
  rw [ha', mul_self_mul_self p a'] at h
  have h5 : p * (a' * a') = b * b := Nat.mul_left_cancel hp0 h
  -- p ∣ b * b，故 p ∣ b
  have hdvdbb : p ∣ b * b := ⟨a' * a', h5.symm⟩
  have hpb : p ∣ b := prime_dvd_of_dvd_mul_self hp hdvdbb
  rcases hpb with ⟨b', hb'⟩
  -- b' ≠ 0
  have hb'_ne : b' ≠ 0 := by
    intro h0
    apply hb
    rw [hb', h0, Nat.mul_zero]
  -- 得到更小的反例：a' * a' = p * (b' * b')
  have h7 : a' * a' = p * (b' * b') := by
    have h6 : p * (a' * a') = p * (p * (b' * b')) := by
      rw [hb', mul_self_mul_self p b'] at h5
      exact h5
    exact Nat.mul_left_cancel hp0 h6
  exact ih a' ha'lt b' hb'_ne h7

/-- √2 是无理数：若 b ≠ 0，则 a * a ≠ 2 * (b * b)。 -/
theorem irrational_sqrt_two : ∀ a b : Nat, b ≠ 0 → a * a ≠ 2 * (b * b) :=
  irrational_sqrt_prime prime_two

end Proofs
