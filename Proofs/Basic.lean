/-
  Proofs/Basic.lean

  从零开始的基础数论引理。只依赖 Lean 4 核心库（Init/Std），不依赖 Mathlib。

  内容：
  * 素数定义与基本性质
  * Euclid 引理（素数整除乘积 ⇒ 整除某个因子）
  * 每个 n ≥ 2 都有素因子
  * 阶乘及其基本性质
  * 列表乘积的若干引理
  * 算术基本定理的「存在性」部分：每个 n ≥ 2 都有素数分解
-/

namespace Proofs

/-! ## 素数 -/

/-- Prime p：p 是素数，即 2 ≤ p 且 p 的因子只有 1 和 p。 -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem Prime.two_le {p : Nat} (hp : Prime p) : 2 ≤ p := hp.1

theorem Prime.pos {p : Nat} (hp : Prime p) : 0 < p :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1

theorem Prime.ne_zero {p : Nat} (hp : Prime p) : p ≠ 0 := by
  intro h
  have h0 : 0 < p := hp.pos
  rw [h] at h0
  exact Nat.lt_irrefl 0 h0

theorem Prime.ne_one {p : Nat} (hp : Prime p) : p ≠ 1 := by
  intro h
  have h2 : 2 ≤ p := hp.1
  rw [h] at h2
  omega

/-- 2 是素数。 -/
theorem prime_two : Prime 2 := by
  constructor
  · exact Nat.le_refl 2
  · intro d hd
    have hle : d ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 2)
    omega

/-! ## 整除与乘法的基本引理 -/

theorem dvd_mul_of_dvd_left {a b : Nat} (h : a ∣ b) (c : Nat) : a ∣ b * c := by
  rcases h with ⟨k, hk⟩
  exact ⟨k * c, by rw [hk, Nat.mul_assoc]⟩

theorem dvd_mul_of_dvd_right {a b : Nat} (h : a ∣ b) (c : Nat) : a ∣ c * b := by
  rcases h with ⟨k, hk⟩
  exact ⟨c * k, by rw [hk, Nat.mul_left_comm]⟩

/-- 带余除法的乘积形式：x * y = d * (x / d * y) + (x % d) * y。 -/
theorem mul_eq_div_mul_add_mod (x y d : Nat) : x * y = d * (x / d * y) + (x % d) * y := by
  rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod]

theorem two_le_of_ne_zero_ne_one {a : Nat} (h0 : a ≠ 0) (h1 : a ≠ 1) : 2 ≤ a := by
  have h0a : 0 < a := Nat.pos_of_ne_zero h0
  have h1a : 1 ≤ a := (Nat.succ_le_iff (m := 0) (n := a)).mpr h0a
  have h1ne : 1 ≠ a := fun h => h1 h.symm
  have h1lt : 1 < a := Nat.lt_of_le_of_ne h1a h1ne
  omega

/-! ## Euclid 引理 -/

/-- Euclid 引理：若 p 是素数且 p ∣ a * b，则 p ∣ a 或 p ∣ b。

证明：对 a + b 做强归纳（无穷递降）。设 a、b 都不被 p 整除而 a * b 被 p 整除，
取 a + b 最小的反例。若 p ≤ a，写 a = p * (a / p) + a % p；若 a % p = 0 则 p ∣ a，矛盾；
否则 p ∣ (a % p) * b 且 (a % p) + b < a + b，与最小性矛盾。
若 a < p，则对称地用 p = a * (p / a) + p % a 把第一因子换成 p % a < a，
同样得到更小的反例。 -/
theorem prime_dvd_mul {p : Nat} (hp : Prime p) : ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b := by
  intro a b h
  have hp0 : 0 < p := hp.pos
  have key : ∀ n : Nat, ∀ a b : Nat, a + b = n → p ∣ a * b → p ∣ a ∨ p ∣ b := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih a b hab hdiv
    by_cases ha0 : a = 0
    · left; rw [ha0]; exact Nat.dvd_zero p
    by_cases hb0 : b = 0
    · right; rw [hb0]; exact Nat.dvd_zero p
    by_cases hpa : p ≤ a
    · have haeq : p * (a / p) + a % p = a := Nat.div_add_mod a p
      by_cases hr0 : a % p = 0
      · left
        have hd : a = p * (a / p) := by
          calc a = p * (a / p) + a % p := haeq.symm
          _ = p * (a / p) + 0 := by rw [hr0]
          _ = p * (a / p) := Nat.add_zero _
        exact ⟨a / p, hd⟩
      · have hrpos : 0 < a % p := Nat.pos_of_ne_zero hr0
        have hrlt : a % p < p := Nat.mod_lt a hp0
        have hra : a % p < a := Nat.lt_of_lt_of_le hrlt hpa
        have hltn : a % p + b < n := by
          have h1 : a % p + b < a + b := Nat.add_lt_add_right hra b
          rwa [hab] at h1
        have heq : a * b = p * (a / p * b) + (a % p) * b := mul_eq_div_mul_add_mod a b p
        have h2 : p ∣ p * (a / p * b) := Nat.dvd_mul_right p (a / p * b)
        have hdiv' : p ∣ p * (a / p * b) + (a % p) * b := by rw [← heq]; exact hdiv
        have hdivr : p ∣ (a % p) * b := (Nat.dvd_add_iff_right h2).mpr hdiv'
        rcases ih (a % p + b) hltn (a % p) b rfl hdivr with hpr | hpb
        · exfalso
          have hle : p ≤ a % p := Nat.le_of_dvd hrpos hpr
          omega
        · exact Or.inr hpb
    · have halt : a < p := Nat.lt_of_not_le hpa
      by_cases ha1 : a = 1
      · right
        have hb : p ∣ b := by simpa [ha1, Nat.one_mul] using hdiv
        exact hb
      · have ha2 : 2 ≤ a := two_le_of_ne_zero_ne_one ha0 ha1
        have ha0' : 0 < a := Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2
        have hnadvd : ¬ a ∣ p := by
          intro hd
          rcases hp.2 a hd with h1 | h2
          · exact ha1 h1
          · omega
        have hdivmod : a * (p / a) + p % a = p := Nat.div_add_mod p a
        have hrne : p % a ≠ 0 := by
          intro h0
          apply hnadvd
          have hpq : a * (p / a) = p := by
            calc a * (p / a) = a * (p / a) + p % a := by rw [h0, Nat.add_zero]
            _ = p := hdivmod
          exact ⟨p / a, hpq.symm⟩
        have hrpos : 0 < p % a := Nat.pos_of_ne_zero hrne
        have hralt : p % a < a := Nat.mod_lt p ha0'
        have hltn : p % a + b < n := by
          have h1 : p % a + b < a + b := Nat.add_lt_add_right hralt b
          rwa [hab] at h1
        have heq : p * b = a * (p / a * b) + (p % a) * b := mul_eq_div_mul_add_mod p b a
        have h1 : p ∣ p * b := Nat.dvd_mul_right p b
        have hd : p ∣ (a * b) * (p / a) := dvd_mul_of_dvd_left hdiv (p / a)
        have h2 : p ∣ a * (p / a * b) := by
          rw [show (a * b) * (p / a) = a * (p / a * b) by
            rw [Nat.mul_assoc, Nat.mul_comm b (p / a)]] at hd
          exact hd
        have hdiv' : p ∣ a * (p / a * b) + (p % a) * b := by rw [← heq]; exact h1
        have hdivr : p ∣ (p % a) * b := (Nat.dvd_add_iff_right h2).mpr hdiv'
        rcases ih (p % a + b) hltn (p % a) b rfl hdivr with hpr | hpb
        · exfalso
          have hle : p ≤ p % a := Nat.le_of_dvd hrpos hpr
          omega
        · exact Or.inr hpb
  exact key (a + b) a b rfl h

/-- Euclid 引理的平方形式：素数整除 a² ⇒ 整除 a。 -/
theorem prime_dvd_of_dvd_mul_self {p a : Nat} (hp : Prime p) (h : p ∣ a * a) : p ∣ a := by
  rcases prime_dvd_mul hp a a h with h1 | h2
  · exact h1
  · exact h2

/-- 每个 n ≥ 2 都有素因子。 -/
theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p, Prime p ∧ p ∣ n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih h2
  by_cases hn : Prime n
  · exact ⟨n, hn, Nat.dvd_refl n⟩
  · by_cases hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
    · rcases hex with ⟨d, hdvd, hd1, hdn⟩
      have hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hnpos
      have hd2 : 2 ≤ d := two_le_of_ne_zero_ne_one (Nat.pos_iff_ne_zero.mp hdpos) hd1
      have hdle : d ≤ n := Nat.le_of_dvd hnpos hdvd
      have hdlt : d < n := Nat.lt_of_le_of_ne hdle hdn
      rcases ih d hdlt hd2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdvd⟩
    · exfalso
      apply hn
      refine ⟨h2, ?_⟩
      intro d hdvd
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exfalso
          apply hex
          exact ⟨d, hdvd, hd1, hdn⟩

/-! ## 阶乘 -/

/-- 阶乘。 -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
      show 0 < (n + 1) * fact n
      exact Nat.mul_pos (Nat.succ_pos n) ih

theorem one_le_fact {n : Nat} : 1 ≤ fact n := fact_pos n

/-- 若 0 < m ≤ n，则 m ∣ n!。 -/
theorem dvd_fact : ∀ {m n : Nat}, 0 < m → m ≤ n → m ∣ fact n := by
  intro m n
  induction n with
  | zero =>
      intro hm hle
      exfalso
      omega
  | succ n ih =>
      intro hm hle
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · have hle' : m ≤ n := by omega
        have hd : m ∣ fact n := ih hm hle'
        show m ∣ (n + 1) * fact n
        exact dvd_mul_of_dvd_right hd (n + 1)
      · have hmeq : m = n + 1 := by omega
        show m ∣ (n + 1) * fact n
        rw [hmeq]
        exact Nat.dvd_mul_right (n + 1) (fact n)

/-! ## 列表乘积 -/

/-- 列表中的每个元素都整除该列表的乘积。 -/
theorem dvd_prod_of_mem : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ∣ l.prod
  | [], a, h => by
      simp at h
  | b :: l, a, h => by
      rw [List.prod_cons]
      rcases List.mem_cons.mp h with h1 | h1
      · rcases h1 with rfl
        exact Nat.dvd_mul_right a l.prod
      · exact dvd_mul_of_dvd_right (dvd_prod_of_mem h1) b

/-- 若列表每个元素 ≥ 1，则乘积 ≥ 1。 -/
theorem prod_one_le : ∀ {l : List Nat}, (∀ a, a ∈ l → 1 ≤ a) → 1 ≤ l.prod
  | [], _ => by decide
  | b :: l, h => by
      rw [List.prod_cons]
      have hb : 1 ≤ b := h b List.mem_cons_self
      have hl : 1 ≤ l.prod := prod_one_le (fun a ha => h a (List.mem_cons_of_mem b ha))
      have h : 1 * 1 ≤ b * l.prod := Nat.mul_le_mul hb hl
      simpa using h

/-- 若列表每个元素 ≡ 1 (mod 4)，则乘积 ≡ 1 (mod 4)。 -/
theorem prod_mod_four_one : ∀ {l : List Nat}, (∀ a, a ∈ l → a % 4 = 1) → l.prod % 4 = 1
  | [], _ => by decide
  | b :: l, h => by
      rw [List.prod_cons, Nat.mul_mod]
      have hb : b % 4 = 1 := h b List.mem_cons_self
      have hl : l.prod % 4 = 1 := prod_mod_four_one (fun a ha => h a (List.mem_cons_of_mem b ha))
      rw [hb, hl]

/-! ## 算术基本定理：存在性 -/

/-- 每个 n ≥ 2 都可以写成若干素数之积。 -/
theorem exists_prime_factorization : ∀ n : Nat, 2 ≤ n →
    ∃ l : List Nat, (∀ p, p ∈ l → Prime p) ∧ l.prod = n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih h2
  by_cases hn : Prime n
  · refine ⟨[n], ?_, ?_⟩
    · intro p hp
      have hp' : p = n := List.mem_singleton.mp hp
      rw [hp']
      exact hn
    · simp
  · by_cases hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
    · rcases hex with ⟨d, hdvd, hd1, hdn⟩
      have hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hnpos
      have hd2 : 2 ≤ d := two_le_of_ne_zero_ne_one (Nat.pos_iff_ne_zero.mp hdpos) hd1
      have hdle : d ≤ n := Nat.le_of_dvd hnpos hdvd
      have hdlt : d < n := Nat.lt_of_le_of_ne hdle hdn
      have hmlt : n / d < n := Nat.div_lt_self hnpos (by omega)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hm_ne0 : n / d ≠ 0 := by
        intro h0
        rw [h0, Nat.mul_zero] at hmul
        omega
      have hm_ne1 : n / d ≠ 1 := by
        intro h1
        rw [h1, Nat.mul_one] at hmul
        omega
      have hm2 : 2 ≤ n / d := two_le_of_ne_zero_ne_one hm_ne0 hm_ne1
      rcases ih d hdlt hd2 with ⟨l1, hl1, hp1⟩
      rcases ih (n / d) hmlt hm2 with ⟨l2, hl2, hp2⟩
      refine ⟨l1 ++ l2, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hl1 p h1
        · exact hl2 p h2
      · rw [List.prod_append, hp1, hp2]
        exact hmul
    · exfalso
      apply hn
      refine ⟨h2, ?_⟩
      intro d hdvd
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exfalso
          apply hex
          exact ⟨d, hdvd, hd1, hdn⟩

end Proofs
