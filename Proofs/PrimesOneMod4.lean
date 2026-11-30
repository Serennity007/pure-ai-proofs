import Proofs.Basic
import Proofs.Congruence
import Proofs.Fermat

open Proofs

namespace Proofs

/-! # 无穷多素数 ≡ 1 (mod 4)

Euler 判别法的初等版本。

对任意 n，令 P 为所有不超过 n 且 ≡ 1 (mod 4) 的正整数之积，令 N = (2P)² + 1。
取 N 的素因子 q。q 一定是奇素数，且 (2P)² ≡ q - 1 ≡ -1 (mod q)。
由 Fermat 小定理，(2P)^(q-1) ≡ 1 (mod q)，即 ((2P)²)^((q-1)/2) ≡ 1，
于是 (-1)^((q-1)/2) ≡ 1 (mod q)。这迫使 (q-1)/2 为偶数，故 q ≡ 1 (mod 4)。
最后 q > n：否则 q 出现在乘积 P 中，从而 q ∣ 2P，与 q ∣ N 及 2 ∤ N 矛盾。
-/

/-- 对 q ≥ 2：(q-1)*(q-1) = q*(q-2) + 1。 -/
private theorem mod4_pred_mul_pred {q : Nat} (hq : 2 ≤ q) :
    (q - 1) * (q - 1) = q * (q - 2) + 1 := by
  have h1 : q - 2 + 1 = q - 1 := by omega
  have h2 : (q - 1) + 1 = q := by omega
  calc (q - 1) * (q - 1)
      = (q - 1) * ((q - 2) + 1) := by rw [h1]
    _ = (q - 1) * (q - 2) + (q - 1) * 1 := by rw [Nat.mul_add]
    _ = (q - 1) * (q - 2) + ((q - 2) + 1) := by rw [Nat.mul_one, h1]
    _ = ((q - 1) * (q - 2) + (q - 2)) + 1 := by omega
    _ = ((q - 1) + 1) * (q - 2) + 1 := by rw [Nat.add_mul, Nat.one_mul]
    _ = q * (q - 2) + 1 := by rw [h2]

/-- 若 q ≥ 2 且 q ∣ y + 1，则 y ≡ q - 1 (mod q)。 -/
private theorem mod4_modEq_pred_of_dvd_succ {y q : Nat} (hq : 2 ≤ q) (h : q ∣ y + 1) :
    ModEq y (q - 1) q := by
  have hq1 : 1 ≤ q := by omega
  have hkey : (y + 1) % q = ((q - 1) + 1) % q := by
    rw [Nat.sub_add_cancel hq1, Nat.mod_self]
    exact Nat.mod_eq_zero_of_dvd h
  exact modEq_cancel_add_right hkey

/-- 对 q ≥ 2：(q-1)² ≡ 1 (mod q)。 -/
private theorem mod4_pred_sq_modEq {q : Nat} (hq : 2 ≤ q) :
    ModEq ((q - 1) * (q - 1)) 1 q := by
  unfold ModEq
  rw [mod4_pred_mul_pred hq, Nat.mul_add_mod_self_left]

/-- **无穷多素数 ≡ 1 (mod 4)**（Euler 判别法初等版本）。 -/
theorem infinitely_many_primes_one_mod_four :
    ∀ n : Nat, ∃ p : Nat, n ≤ p ∧ Prime p ∧ p % 4 = 1 := by
  intro n
  let l : List Nat := (List.range (n + 1)).filter (fun m => decide (m % 4 = 1))
  let P : Nat := l.prod
  let N : Nat := (2 * P) * (2 * P) + 1
  -- 列表中每个元素都 ≡ 1 (mod 4)
  have hmem4 : ∀ a, a ∈ l → a % 4 = 1 := by
    intro a ha
    have ha' : a ∈ (List.range (n + 1)).filter (fun m => decide (m % 4 = 1)) := ha
    rw [List.mem_filter] at ha'
    exact of_decide_eq_true ha'.2
  -- P ≥ 1
  have hP1 : 1 ≤ P := by
    show 1 ≤ l.prod
    exact prod_one_le (fun a ha => by
      have h4 : a % 4 = 1 := hmem4 a ha
      have hd := Nat.div_add_mod a 4
      rw [h4] at hd
      omega)
  -- N ≥ 2
  have hN2 : 2 ≤ N := by
    show 2 ≤ (2 * P) * (2 * P) + 1
    have h2P : 2 ≤ 2 * P := by omega
    have h4 : 4 ≤ (2 * P) * (2 * P) := by
      have h := Nat.mul_le_mul h2P h2P
      simpa using h
    omega
  -- 2 ∣ (2P)²
  have hsqdvd2 : 2 ∣ (2 * P) * (2 * P) := ⟨P * (2 * P), by rw [Nat.mul_assoc]⟩
  -- N - (2P)² = 1
  have hNsub : N - (2 * P) * (2 * P) = 1 := by
    show (2 * P) * (2 * P) + 1 - (2 * P) * (2 * P) = 1
    rw [Nat.add_sub_cancel_left]
  -- 2 ∤ N
  have h2notdvdN : ¬ 2 ∣ N := by
    intro hd
    have hsub : 2 ∣ N - (2 * P) * (2 * P) := Nat.dvd_sub hd hsqdvd2
    rw [hNsub] at hsub
    have hle1 : 2 ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) hsub
    omega
  -- 取 N 的素因子 q
  obtain ⟨q, hq, hqN⟩ := exists_prime_dvd N hN2
  have hq_ne2 : q ≠ 2 := by
    intro h
    exact h2notdvdN (h ▸ hqN)
  have hq3 : 3 ≤ q := by
    have h2 : 2 ≤ q := hq.two_le
    have hlt : 2 < q := Nat.lt_of_le_of_ne h2 (fun h => hq_ne2 h.symm)
    omega
  -- q ∤ 2P
  have hq_not_dvd_2P : ¬ q ∣ 2 * P := by
    intro hd
    have hsq : q ∣ (2 * P) * (2 * P) := dvd_mul_of_dvd_left hd (2 * P)
    have hsub : q ∣ N - (2 * P) * (2 * P) := Nat.dvd_sub hqN hsq
    rw [hNsub] at hsub
    have hle1 : q ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) hsub
    omega
  -- Fermat 小定理
  have hflt : ModEq ((2 * P) ^ (q - 1)) 1 q := pow_pred_modEq_one hq hq_not_dvd_2P
  -- q 是奇数
  have hqodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · exfalso
      have hd : 2 ∣ q := Nat.dvd_of_mod_eq_zero h
      rcases hq.2 2 hd with h1 | h1
      · omega
      · exact hq_ne2 h1.symm
    · exact h
  have h2dvd_qm1 : 2 ∣ q - 1 := by
    have h := Nat.div_add_mod q 2
    rw [hqodd] at h
    refine ⟨q / 2, ?_⟩
    omega
  let k : Nat := (q - 1) / 2
  have hq1eq : q - 1 = 2 * k := by
    show q - 1 = 2 * ((q - 1) / 2)
    exact (Nat.mul_div_cancel' h2dvd_qm1).symm
  -- (2P)² ≡ q - 1 (mod q)
  have hsq_modEq : ModEq ((2 * P) * (2 * P)) (q - 1) q := by
    apply mod4_modEq_pred_of_dvd_succ hq.two_le
    show q ∣ (2 * P) * (2 * P) + 1
    exact hqN
  -- ((2P)²)^k = (2P)^(q-1)
  have hpow_eq : ((2 * P) * (2 * P)) ^ k = (2 * P) ^ (q - 1) := by
    rw [← Nat.pow_two, ← Nat.pow_mul, ← hq1eq]
  have hsqk : ModEq (((2 * P) * (2 * P)) ^ k) ((q - 1) ^ k) q := modEq_pow hsq_modEq k
  have hqm1k1 : ModEq ((q - 1) ^ k) 1 q := by
    have hcong : ModEq ((2 * P) ^ (q - 1)) ((q - 1) ^ k) q := by
      rw [← hpow_eq]
      exact hsqk
    exact modEq_trans (modEq_symm hcong) hflt
  -- (q-1)² ≡ 1 (mod q)
  have hsq1 : ModEq ((q - 1) * (q - 1)) 1 q := mod4_pred_sq_modEq hq.two_le
  -- k 必为偶数
  by_cases hkeven : k % 2 = 0
  · -- k = 2t，于是 q - 1 = 4t，故 q ≡ 1 (mod 4)
    have h2dvd_k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hkeven
    let t : Nat := k / 2
    have hk2 : k = 2 * t := by
      show k = 2 * (k / 2)
      exact (Nat.mul_div_cancel' h2dvd_k).symm
    have hq1_4 : q - 1 = 4 * t := by
      rw [hq1eq, hk2]
      show 2 * (2 * t) = 4 * t
      rw [← Nat.mul_assoc]
    have h4dvd : 4 ∣ q - 1 := ⟨t, hq1_4⟩
    have hq4 : q % 4 = 1 := by
      have h := modEq_of_dvd (show 1 ≤ q by omega) h4dvd
      unfold ModEq at h
      have h1 : 1 % 4 = 1 := by decide
      rw [h1] at h
      exact h
    -- q > n
    have hq_gt_n : n < q := by
      have hnotle : ¬ q ≤ n := by
        intro hqn
        have hmem : q ∈ l := by
          show q ∈ (List.range (n + 1)).filter (fun m => decide (m % 4 = 1))
          rw [List.mem_filter]
          exact ⟨by rw [List.mem_range]; omega, decide_eq_true_eq.mpr hq4⟩
        have hqP : q ∣ P := by
          show q ∣ l.prod
          exact dvd_prod_of_mem hmem
        exact hq_not_dvd_2P (dvd_mul_of_dvd_right hqP 2)
      omega
    exact ⟨q, by omega, hq, hq4⟩
  · -- k 为奇数：导出矛盾，于是 (q-1)/2 必为偶数
    exfalso
    have hkodd : k % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · exact absurd h hkeven
      · exact h
    let t : Nat := k / 2
    have hk2 : k = 2 * t + 1 := by
      have h := Nat.div_add_mod k 2
      rw [hkodd] at h
      show k = 2 * (k / 2) + 1
      exact h.symm
    -- (q-1)^k = ((q-1)²)^t * (q-1)
    have hkexp : (q - 1) ^ k = ((q - 1) * (q - 1)) ^ t * (q - 1) := by
      rw [hk2, Nat.pow_add, Nat.pow_one, Nat.pow_mul, Nat.pow_two]
    have h1 : ModEq (((q - 1) * (q - 1)) ^ t) 1 q := by
      have h := modEq_pow hsq1 t
      simpa using h
    have h2 : ModEq ((((q - 1) * (q - 1)) ^ t) * (q - 1)) (1 * (q - 1)) q :=
      modEq_mul h1 (modEq_refl (q - 1) q)
    have hqm1 : ModEq ((q - 1) ^ k) (q - 1) q := by
      rw [hkexp]
      rwa [Nat.one_mul] at h2
    have heq1 : ModEq (q - 1) 1 q := modEq_trans (modEq_symm hqm1) hqm1k1
    have hd : q ∣ (q - 1) - 1 := dvd_of_modEq heq1
    have hd2 : q ∣ q - 2 := by
      have h : (q - 1) - 1 = q - 2 := by omega
      rwa [h] at hd
    have hzero : q - 2 = 0 := Nat.eq_zero_of_dvd_of_lt hd2 (by omega)
    omega

end Proofs
