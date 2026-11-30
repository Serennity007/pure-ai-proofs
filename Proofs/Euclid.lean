/-
  Proofs/Euclid.lean

  欧几里得定理（仅依赖核心库与 Proofs/Basic）：
  * `infinitely_many_primes`：素数无穷多（经典 Euclid 构造 n! + 1）。
  * `infinitely_many_primes_three_mod_four`：模 4 余 3 的素数无穷多。
-/

import Proofs.Basic

open Proofs

namespace Proofs

/-! ## 辅助引理 -/

/-- 若 a ≡ 3 (mod 4)，则 a > 0。 -/
private theorem euclid_pos_of_mod_four_eq_three {a : Nat} (h : a % 4 = 3) : 0 < a := by
  have hdm : 4 * (a / 4) + a % 4 = a := Nat.div_add_mod a 4
  omega

/-- 若 a 是奇数（a % 2 = 1）且 a % 4 ≠ 1，则 a % 4 = 3。 -/
private theorem euclid_mod_four_eq_three {a : Nat} (h2 : a % 2 = 1) (hne : a % 4 ≠ 1) :
    a % 4 = 3 := by
  have ha : a = 2 * (a / 2) + 1 := by
    have h := Nat.div_add_mod a 2
    omega
  have hb : (a / 2) % 2 = 0 ∨ (a / 2) % 2 = 1 := Nat.mod_two_eq_zero_or_one (a / 2)
  rcases hb with hb0 | hb1
  · exfalso
    have hbval : a / 2 = 2 * ((a / 2) / 2) := by
      have h := Nat.div_add_mod (a / 2) 2
      omega
    have haeq : a = 4 * ((a / 2) / 2) + 1 := by omega
    have hr : a % 4 = 1 := by
      rw [haeq, Nat.add_comm]
      rw [Nat.add_mul_mod_self_left]
    exact hne hr
  · have hbval : a / 2 = 2 * ((a / 2) / 2) + 1 := by
      have h := Nat.div_add_mod (a / 2) 2
      omega
    have haeq : a = 4 * ((a / 2) / 2) + 3 := by omega
    rw [haeq, Nat.add_comm]
    rw [Nat.add_mul_mod_self_left]

/-- 奇数模 4 只能是 1 或 3。 -/
private theorem euclid_mod_four_one_or_three {a : Nat} (h2 : a % 2 = 1) :
    a % 4 = 1 ∨ a % 4 = 3 := by
  by_cases h : a % 4 = 1
  · exact Or.inl h
  · exact Or.inr (euclid_mod_four_eq_three h2 h)

/-! ## 素数无穷多 -/

/-- 对任意 n，存在大于等于 n 的素数（Euclid 经典证明）。 -/
theorem infinitely_many_primes : ∀ n : Nat, ∃ p : Nat, n ≤ p ∧ Prime p := by
  intro n
  have hN2 : 2 ≤ fact n + 1 := by
    have h1 : 1 ≤ fact n := one_le_fact
    omega
  rcases exists_prime_dvd (fact n + 1) hN2 with ⟨p, hp, hpdvd⟩
  refine ⟨p, ?_, hp⟩
  by_cases hle : p ≤ n
  · exfalso
    have hp0 : 0 < p := hp.pos
    have hpfact : p ∣ fact n := dvd_fact hp0 hle
    have hsub : p ∣ (fact n + 1) - fact n := Nat.dvd_sub hpdvd hpfact
    have hone : (fact n + 1) - fact n = 1 := Nat.add_sub_cancel_left (fact n) 1
    rw [hone] at hsub
    have hp1 : p = 1 := Nat.dvd_one.mp hsub
    have hp2 : 2 ≤ p := hp.two_le
    omega
  · omega

/-! ## 模 4 余 3 的素数无穷多 -/

/-- 对任意 n，存在大于等于 n 且模 4 余 3 的素数。

构造 P 为所有不超过 n 且模 4 余 3 的正整数之积，令 N = 4 * P - 1。
N ≡ 3 (mod 4)，故其任一奇素数因子模 4 余 1 或 3；若全余 1 则乘积余 1，矛盾，
所以分解中必有模 4 余 3 的素因子 q。若 q ≤ n，则 q 出现在 P 的乘积中，
从而 q ∣ P，又 q ∣ N，故 q ∣ 1，与 q 是素数矛盾。于是 q > n。 -/
theorem infinitely_many_primes_three_mod_four :
    ∀ n : Nat, ∃ p : Nat, n ≤ p ∧ Prime p ∧ p % 4 = 3 := by
  intro n
  let l : List Nat := (List.range (n + 1)).filter (fun m => decide (m % 4 = 3))
  let P : Nat := l.prod
  have hP1 : 1 ≤ P := by
    show 1 ≤ l.prod
    apply prod_one_le
    intro m hm
    have hm' : m ∈ List.range (n + 1) ∧ decide (m % 4 = 3) = true := List.mem_filter.mp hm
    have hm3 : m % 4 = 3 := of_decide_eq_true hm'.2
    have hpos : 0 < m := euclid_pos_of_mod_four_eq_three hm3
    omega
  have hN2 : 2 ≤ 4 * P - 1 := by omega
  have hNmod : (4 * P - 1) % 4 = 3 := by
    have heq : 4 * P - 1 = 3 + 4 * (P - 1) := by omega
    rw [heq]
    rw [Nat.add_mul_mod_self_left]
  have hNm2 : (4 * P - 1) % 2 = 1 := by
    have h' : (4 * P - 1) % 4 % 2 = (4 * P - 1) % 2 :=
      Nat.mod_mul_right_mod (4 * P - 1) 2 2
    rw [hNmod] at h'
    rw [← h']
  rcases exists_prime_factorization (4 * P - 1) hN2 with ⟨m0, hm0prime, hm0prod⟩
  have hex : ∃ q, q ∈ m0 ∧ q % 4 = 3 := by
    rcases Classical.em (∀ q, q ∈ m0 → q % 4 = 1) with hall | hhall
    · exfalso
      have hmod1 : m0.prod % 4 = 1 := prod_mod_four_one hall
      rw [hm0prod] at hmod1
      omega
    · have hexq : ∃ q, q ∈ m0 ∧ q % 4 ≠ 1 := by
        apply Classical.byContradiction
        intro hne
        apply hhall
        intro q hq
        apply Classical.byContradiction
        intro hq1
        exact hne ⟨q, hq, hq1⟩
      rcases hexq with ⟨q, hqmem, hq4ne⟩
      have hqN : q ∣ 4 * P - 1 := by
        have h := dvd_prod_of_mem hqmem
        rwa [hm0prod] at h
      have hqodd : q % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
        · exfalso
          have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero h0
          have h2N : 2 ∣ 4 * P - 1 := Nat.dvd_trans h2q hqN
          have hzero : (4 * P - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2N
          omega
        · exact h1
      rcases euclid_mod_four_one_or_three hqodd with h1 | h3
      · exact absurd h1 hq4ne
      · exact ⟨q, hqmem, h3⟩
  rcases hex with ⟨q, hqmem, hq4⟩
  have hqprime : Prime q := hm0prime q hqmem
  have hqN : q ∣ 4 * P - 1 := by
    have h := dvd_prod_of_mem hqmem
    rwa [hm0prod] at h
  refine ⟨q, ?_, hqprime, hq4⟩
  by_cases hqn : q ≤ n
  · exfalso
    have hqrange : q ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
    have hqdec : decide (q % 4 = 3) = true := decide_eq_true_iff.mpr hq4
    have hql : q ∈ l := List.mem_filter.mpr ⟨hqrange, hqdec⟩
    have hqP : q ∣ P := dvd_prod_of_mem hql
    have hq4P : q ∣ 4 * P := dvd_mul_of_dvd_right hqP 4
    have hd1 : q ∣ 1 := by
      have h := Nat.dvd_sub hq4P hqN
      have hone : 4 * P - (4 * P - 1) = 1 := by omega
      rwa [hone] at h
    have hq1 : q = 1 := Nat.dvd_one.mp hd1
    exact hqprime.ne_one hq1
  · omega

end Proofs
