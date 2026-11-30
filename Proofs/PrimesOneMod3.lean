/-
  Proofs/PrimesOneMod3.lean

  模 3 余 1 的素数无穷多。

  对任意 n，取 P 为所有不超过 n 且模 3 余 1 的正整数之积，令 x = 3 * P，
  N = x² + x + 1。则 N ≡ 1 (mod 3) 且 N 为奇数，故 N 的任一素因子 q 满足 q ≠ 2, 3，
  从而 q ≥ 5。又 q ∤ x（否则由 q ∣ x 与 q ∣ N 推出 q ∣ 1）。
  由 q ∣ N 可得 x³ ≡ 1 (mod q)，而 Fermat 小定理给出 x^(q-1) ≡ 1 (mod q)。
  写 q - 1 = 3t + r（r < 3），则 x^r ≡ 1 (mod q)。若 r = 1，则 x ≡ 1，代入得
  N ≡ 3 (mod q)，于是 q ∣ 3，矛盾；若 r = 2，则 x² ≡ 1，结合 x³ ≡ 1 得 x ≡ 1，同矛盾。
  故 r = 0，即 3 ∣ q - 1，从而 q ≡ 1 (mod 3)。最后 q > n，否则 q 出现在乘积 P 中，
  q ∣ P，q ∣ x，矛盾。
-/

import Proofs.Basic
import Proofs.Congruence
import Proofs.Fermat

open Proofs

namespace Proofs

/-! ## 辅助引理 -/

/-- 若 q ∣ x² + x + 1 且 q ∣ x，则 q ∣ 1；故 q ≥ 2 时不可能。 -/
private theorem not_dvd_x_of_dvd_x_mul_x_add_x_add_one {q x : Nat}
    (hqN : q ∣ x * x + x + 1) (hqx : q ∣ x) (hq2 : 2 ≤ q) : False := by
  have hxx : q ∣ x * x := dvd_mul_of_dvd_left hqx x
  have hsum : q ∣ x * x + x := Nat.dvd_add hxx hqx
  have h1 : q ∣ (x * x + x + 1) - (x * x + x) := Nat.dvd_sub hqN hsum
  have h2 : (x * x + x + 1) - (x * x + x) = 1 :=
    Nat.add_sub_cancel_left (x * x + x) 1
  rw [h2] at h1
  have hle : q ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) h1
  omega

/-- 展开：(x² + x + 1) * x = x³ + x² + x。 -/
private theorem sq_add_x_add_one_mul_x (x : Nat) :
    (x * x + x + 1) * x = x * x * x + x * x + x := by
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]

/-- 减法恒等式：(x³ + x² + x) - (x² + x + 1) = x³ - 1。 -/
private theorem cube_add_sq_add_x_sub (x : Nat) :
    (x * x * x + x * x + x) - (x * x + x + 1) = x * x * x - 1 := by
  rw [Nat.add_assoc (x * x * x) (x * x) x]
  rw [Nat.add_comm (x * x + x) 1]
  exact Nat.add_sub_add_right (x * x * x) (x * x + x) 1

/-- 若 q ∣ x² + x + 1 且 1 ≤ x，则 x³ ≡ 1 (mod q)。 -/
private theorem cube_modEq_one {q x : Nat} (hx1 : 1 ≤ x)
    (hqN : q ∣ x * x + x + 1) : ModEq (x * x * x) 1 q := by
  have hNx : q ∣ (x * x + x + 1) * x := dvd_mul_of_dvd_left hqN x
  have hNx' : q ∣ x * x * x + x * x + x := by
    rwa [sq_add_x_add_one_mul_x x] at hNx
  have hsub : q ∣ (x * x * x + x * x + x) - (x * x + x + 1) :=
    Nat.dvd_sub hNx' hqN
  rw [cube_add_sq_add_x_sub x] at hsub
  have hx3pos : 1 ≤ x * x * x := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul hx1 hx1) hx1
    simpa using h
  exact modEq_of_dvd hx3pos hsub

/-- 模 3 的余数只能是 0、1、2。 -/
private theorem mod_three_eq_zero_or_one_or_two (m : Nat) :
    m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
  have hlt : m % 3 < 3 := Nat.mod_lt m (by decide : 0 < 3)
  omega

/-! ## 主定理 -/

theorem infinitely_many_primes_one_mod_three :
    ∀ n : Nat, ∃ p : Nat, n ≤ p ∧ Prime p ∧ p % 3 = 1 := by
  intro n
  let l : List Nat := (List.range (n + 1)).filter (fun m => decide (m % 3 = 1))
  let P : Nat := l.prod
  let x : Nat := 3 * P
  let N : Nat := x * x + x + 1
  -- 1. P ≥ 1
  have hP1 : 1 ≤ P := by
    have hPle : 1 ≤ l.prod := by
      apply prod_one_le
      intro m hm
      have hm0 : m ∈ (List.range (n + 1)).filter (fun m => decide (m % 3 = 1)) := hm
      have hm3 : m % 3 = 1 := of_decide_eq_true (List.mem_filter.mp hm0).2
      have hne : m ≠ 0 := by
        intro h0
        rw [h0] at hm3
        exact absurd hm3 (by decide)
      exact Nat.one_le_iff_ne_zero.mpr hne
    exact hPle
  -- 2. 3 ≤ x 与 2 ≤ N
  have hx3 : 3 ≤ x := by
    show 3 ≤ 3 * P
    calc 3 = 3 * 1 := (Nat.mul_one 3).symm
      _ ≤ 3 * P := Nat.mul_le_mul_left 3 hP1
  have hx1 : 1 ≤ x := by omega
  have hN2 : 2 ≤ N := by
    have h1 : 2 ≤ x + 1 := by omega
    have h2 : x + 1 ≤ x * x + x + 1 := by
      rw [Nat.add_assoc]
      exact Nat.le_add_left (x + 1) (x * x)
    show 2 ≤ x * x + x + 1
    omega
  -- 3. N % 3 = 1
  have h3dvd_x : 3 ∣ x := Nat.dvd_mul_right 3 P
  have hxmod3 : x % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd_x
  have hxxmod3 : (x * x) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h3dvd_x x)
  have hNmod3 : N % 3 = 1 := by
    show (x * x + x + 1) % 3 = 1
    calc (x * x + x + 1) % 3
        = ((x * x + x) % 3 + 1 % 3) % 3 := Nat.add_mod (x * x + x) 1 3
      _ = (((x * x) % 3 + x % 3) % 3 + 1 % 3) % 3 := by
            rw [Nat.add_mod (x * x) x 3]
      _ = 1 := by
            rw [hxxmod3, hxmod3]
  -- N 为奇数
  have hNodd : N % 2 = 1 := by
    show (x * x + x + 1) % 2 = 1
    have hgen : (x * x + x + 1) % 2
        = ((((x % 2) * (x % 2)) % 2 + x % 2) % 2 + 1 % 2) % 2 := by
      calc (x * x + x + 1) % 2
          = ((x * x + x) % 2 + 1 % 2) % 2 := Nat.add_mod (x * x + x) 1 2
        _ = (((x * x) % 2 + x % 2) % 2 + 1 % 2) % 2 := by
              rw [Nat.add_mod (x * x) x 2]
        _ = ((((x % 2) * (x % 2)) % 2 + x % 2) % 2 + 1 % 2) % 2 := by
              rw [Nat.mul_mod x x 2]
    rw [hgen]
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> rw [h2] <;> decide
  -- 4. 取素因子 q
  rcases exists_prime_dvd N hN2 with ⟨q, hq, hqN⟩
  have hN0 : ModEq N 0 q := modEq_zero_iff_dvd.mpr hqN
  have hqne2 : q ≠ 2 := by
    intro hq2
    have h2dvd : 2 ∣ N := by
      have hqN' : q ∣ N := hqN
      rw [hq2] at hqN'
      exact hqN'
    have h2mod : N % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    rw [h2mod] at hNodd
    exact Nat.zero_ne_one hNodd
  have hqne3 : q ≠ 3 := by
    intro hq3'
    have h3dvd : 3 ∣ N := by
      have hqN' : q ∣ N := hqN
      rw [hq3'] at hqN'
      exact hqN'
    have h3mod : N % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
    rw [h3mod] at hNmod3
    exact Nat.zero_ne_one hNmod3
  have hq5 : 5 ≤ q := by
    have hq2' : 2 ≤ q := hq.two_le
    have h3le : 3 ≤ q :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hq2' (fun h => hqne2 h.symm))
    have h4le : 4 ≤ q :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h3le (fun h => hqne3 h.symm))
    have hqne4 : q ≠ 4 := by
      intro h4eq
      have h2d : 2 ∣ q := by
        rw [h4eq]
        exact ⟨2, by decide⟩
      rcases hq.2 2 h2d with h21 | h2q
      · exact absurd h21 (by decide)
      · rw [h4eq] at h2q
        exact absurd h2q (by decide)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h4le (fun h => hqne4 h.symm))
  -- 5. q ∤ x
  have hqnx : ¬ q ∣ x := by
    intro hqx
    exact not_dvd_x_of_dvd_x_mul_x_add_x_add_one hqN hqx hq.two_le
  -- 6. x³ ≡ 1 (mod q)
  have hcube : ModEq (x * x * x) 1 q := cube_modEq_one hx1 hqN
  have hcube3 : ModEq (x ^ 3) 1 q := by
    have hx3eq : x ^ 3 = x * x * x := by
      rw [Nat.pow_succ, Nat.pow_two]
    rw [hx3eq]
    exact hcube
  -- 7. Fermat 小定理与余数分析
  have hflt : ModEq (x ^ (q - 1)) 1 q := pow_pred_modEq_one hq hqnx
  have hqrt : q - 1 = 3 * ((q - 1) / 3) + (q - 1) % 3 :=
    (Nat.div_add_mod (q - 1) 3).symm
  have hpow_eq : x ^ (q - 1) = (x ^ 3) ^ ((q - 1) / 3) * x ^ ((q - 1) % 3) := by
    calc x ^ (q - 1)
        = x ^ (3 * ((q - 1) / 3) + (q - 1) % 3) :=
            congrArg (fun m => x ^ m) hqrt
      _ = x ^ (3 * ((q - 1) / 3)) * x ^ ((q - 1) % 3) :=
            Nat.pow_add x (3 * ((q - 1) / 3)) ((q - 1) % 3)
      _ = (x ^ 3) ^ ((q - 1) / 3) * x ^ ((q - 1) % 3) := by
            rw [Nat.pow_mul x 3 ((q - 1) / 3)]
  have hxr : ModEq (x ^ ((q - 1) % 3)) 1 q := by
    have hstep : ModEq ((x ^ 3) ^ ((q - 1) / 3) * x ^ ((q - 1) % 3))
        (x ^ ((q - 1) % 3)) q := by
      have h1 : ModEq ((x ^ 3) ^ ((q - 1) / 3) * x ^ ((q - 1) % 3))
          ((1 ^ ((q - 1) / 3)) * x ^ ((q - 1) % 3)) q :=
        modEq_mul (modEq_pow hcube3 ((q - 1) / 3)) (modEq_refl _ q)
      have h2 : (1 : Nat) ^ ((q - 1) / 3) * x ^ ((q - 1) % 3)
          = x ^ ((q - 1) % 3) := by
        rw [Nat.one_pow, Nat.one_mul]
      rw [h2] at h1
      exact h1
    have h1 : ModEq (x ^ (q - 1))
        ((x ^ 3) ^ ((q - 1) / 3) * x ^ ((q - 1) % 3)) q := by
      rw [hpow_eq]
      exact modEq_refl _ q
    have h2 : ModEq (x ^ (q - 1)) (x ^ ((q - 1) % 3)) q := modEq_trans h1 hstep
    exact modEq_trans (modEq_symm h2) hflt
  -- r = 1 时的矛盾：x ≡ 1 (mod q) ⇒ q ∣ 3
  have hcontra : ModEq x 1 q → False := by
    intro hx1q
    have hxx : ModEq (x * x) (1 * 1) q := modEq_mul hx1q hx1q
    have hsum : ModEq (x * x + x) (1 * 1 + 1) q := modEq_add hxx hx1q
    have hN3 : ModEq N (1 * 1 + 1 + 1) q := by
      show ModEq (x * x + x + 1) (1 * 1 + 1 + 1) q
      exact modEq_add hsum (modEq_refl 1 q)
    have h30 : ModEq (1 * 1 + 1 + 1) 0 q := modEq_trans (modEq_symm hN3) hN0
    have h3dvd : q ∣ 1 * 1 + 1 + 1 := modEq_zero_iff_dvd.mp h30
    have h3dvd' : q ∣ 3 := by simpa using h3dvd
    have hqle3 : q ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) h3dvd'
    exact absurd (Nat.le_trans hq5 hqle3) (by decide : ¬ (5 ≤ 3))
  -- r 只能是 0
  have hr0 : (q - 1) % 3 = 0 := by
    rcases mod_three_eq_zero_or_one_or_two (q - 1) with h0 | h1 | h2
    · exact h0
    · exfalso
      have hx1q : ModEq x 1 q := by
        have h := hxr
        rw [h1] at h
        simpa using h
      exact hcontra hx1q
    · exfalso
      have h := hxr
      rw [h2] at h
      have hsq : ModEq (x * x) 1 q := by
        rw [Nat.pow_two x] at h
        exact h
      have hmul : ModEq (x * (x * x)) (x * 1) q :=
        modEq_mul (modEq_refl x q) hsq
      have hA : x * (x * x) = x * x * x := (Nat.mul_assoc x x x).symm
      have hB : x * 1 = x := Nat.mul_one x
      rw [hA, hB] at hmul
      have hx3x : ModEq (x * x * x) x q := hmul
      exact hcontra (modEq_trans (modEq_symm hx3x) hcube)
  -- 8. 3 ∣ q - 1 与 q % 3 = 1
  have h3dvd_qsub : 3 ∣ q - 1 := Nat.dvd_of_mod_eq_zero hr0
  have hq3 : q % 3 = 1 := by
    have hq1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hq.two_le
    have h := modEq_of_dvd (a := q) (b := 1) (n := 3) hq1 h3dvd_qsub
    show q % 3 = 1
    simpa [ModEq] using h
  -- 9. q > n
  refine ⟨q, ?_, hq, hq3⟩
  by_cases hqn : q ≤ n
  · exfalso
    have hqmem : q ∈ l := by
      have hqin : q ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_iff.mpr hqn)
      have hqdec : decide (q % 3 = 1) = true := decide_eq_true_iff.mpr hq3
      exact List.mem_filter.mpr ⟨hqin, hqdec⟩
    have hqP : q ∣ P := dvd_prod_of_mem hqmem
    have hqx : q ∣ x := dvd_mul_of_dvd_right hqP 3
    exact not_dvd_x_of_dvd_x_mul_x_add_x_add_one hqN hqx hq.two_le
  · exact Nat.le_of_lt (Nat.lt_of_not_le hqn)

end Proofs

