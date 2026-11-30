import Proofs.Basic

open Proofs

namespace Proofs

/-! ## 辅助引理 -/

/-- 乘积中交换前两个因子：a * (b * c) = b * (a * c)。 -/
private theorem mul_swap_left (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm a b]

/-! ## 基本定理的唯一性 -/

/-- 若 q ∈ l，则 l.prod = q * (l.erase q).prod。 -/
private theorem prod_erase_of_mem_aux :
    ∀ (l : List Nat) (q : Nat), q ∈ l → l.prod = q * (l.erase q).prod := by
  intro l
  induction l with
  | nil =>
      intro q h
      exact absurd h List.not_mem_nil
  | cons b l ih =>
      intro q h
      by_cases hbq : b = q
      · subst hbq
        rw [List.erase_cons_head, List.prod_cons]
      · have hql : q ∈ l := by
          rcases List.mem_cons.mp h with h1 | h1
          · exact absurd h1.symm hbq
          · exact h1
        have hbeq : ¬((b == q) = true) := by
          intro hh
          exact hbq (beq_iff_eq.mp hh)
        rw [List.erase_cons_tail (a := q) (b := b) (l := l) hbeq, List.prod_cons, ih q hql]
        exact mul_swap_left b q (l.erase q).prod

/-- 若 q ∈ l，则 l.prod = q * (l.erase q).prod。 -/
theorem prod_erase_of_mem {l : List Nat} {q : Nat} (h : q ∈ l) :
    l.prod = q * (l.erase q).prod :=
  prod_erase_of_mem_aux l q h

/-- 若素数 p 整除列表乘积（列表元素全为素数），则 p 属于该列表。 -/
private theorem prime_dvd_prod_imp_mem_aux (p : Nat) (hp : Prime p) :
    ∀ (l : List Nat), (∀ q, q ∈ l → Prime q) → p ∣ l.prod → p ∈ l := by
  intro l
  induction l with
  | nil =>
      intro hprime hdvd
      exfalso
      have hle : p ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) (by simpa using hdvd)
      have h2 : 2 ≤ p := hp.two_le
      omega
  | cons b l ih =>
      intro hprime hdvd
      rw [List.prod_cons] at hdvd
      rcases prime_dvd_mul hp b l.prod hdvd with hb | hl
      · rcases (hprime b List.mem_cons_self).2 p hb with hp1 | hpb
        · exact absurd hp1 hp.ne_one
        · rw [hpb]
          exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (ih (fun q hq => hprime q (List.mem_cons_of_mem b hq)) hl)

/-- 若素数 p 整除列表乘积（列表元素全为素数），则 p 属于该列表。 -/
theorem prime_dvd_prod_imp_mem {p : Nat} (hp : Prime p) :
    ∀ {l : List Nat}, (∀ q, q ∈ l → Prime q) → p ∣ l.prod → p ∈ l :=
  fun {l} hprime hdvd => prime_dvd_prod_imp_mem_aux p hp l hprime hdvd

/-- q :: l.erase q 是 l 的一个排列。 -/
private theorem perm_cons_erase_aux :
    ∀ (l : List Nat) (q : Nat), q ∈ l → (q :: l.erase q).Perm l := by
  intro l
  induction l with
  | nil =>
      intro q h
      exact absurd h List.not_mem_nil
  | cons b l ih =>
      intro q h
      by_cases hbq : b = q
      · subst hbq
        rw [List.erase_cons_head]
      · have hql : q ∈ l := by
          rcases List.mem_cons.mp h with h1 | h1
          · exact absurd h1.symm hbq
          · exact h1
        have hbeq : ¬((b == q) = true) := by
          intro hh
          exact hbq (beq_iff_eq.mp hh)
        rw [List.erase_cons_tail (a := q) (b := b) (l := l) hbeq]
        exact List.Perm.trans (List.Perm.swap b q (l.erase q))
          (List.Perm.cons b (ih q hql))

/-- q :: l.erase q 是 l 的一个排列。 -/
theorem perm_cons_erase {l : List Nat} {q : Nat} (h : q ∈ l) :
    (q :: l.erase q).Perm l :=
  perm_cons_erase_aux l q h

/-- 非空素数列表的乘积至少为 2。 -/
private theorem prod_nonempty_prime_ge_two_aux :
    ∀ (l : List Nat), (∀ q, q ∈ l → Prime q) → l ≠ [] → 2 ≤ l.prod := by
  intro l
  induction l with
  | nil =>
      intro hprime hne
      exact absurd rfl hne
  | cons b l ih =>
      intro hprime _
      rw [List.prod_cons]
      have hb : 2 ≤ b := (hprime b List.mem_cons_self).two_le
      have h1 : 1 ≤ l.prod := prod_one_le (fun a ha => by
        have h := (hprime a (List.mem_cons_of_mem b ha)).two_le
        omega)
      have hm := Nat.mul_le_mul hb h1
      simpa using hm

/-- 非空素数列表的乘积至少为 2。 -/
theorem prod_nonempty_prime_ge_two :
    ∀ {l : List Nat}, (∀ q, q ∈ l → Prime q) → l ≠ [] → 2 ≤ l.prod :=
  fun {l} hprime hne => prod_nonempty_prime_ge_two_aux l hprime hne

/-- 算术基本定理的唯一性：两个素数分解若乘积相等，则只差一个排列。 -/
private theorem prime_factorization_perm_aux :
    ∀ (k : Nat) (l m : List Nat), l.length = k →
      (∀ p, p ∈ l → Prime p) → (∀ p, p ∈ m → Prime p) →
      l.prod = m.prod → l.Perm m := by
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih l m hlen hl hm hprod
  cases l with
  | nil =>
      cases m with
      | nil => exact List.Perm.nil
      | cons c m' =>
          exfalso
          have h2 : 2 ≤ (c :: m').prod :=
            prod_nonempty_prime_ge_two hm (List.cons_ne_nil c m')
          have h1 : (c :: m').prod = 1 := by simpa using hprod.symm
          omega
  | cons b l' =>
      cases m with
      | nil =>
          exfalso
          have h2 : 2 ≤ (b :: l').prod :=
            prod_nonempty_prime_ge_two hl (List.cons_ne_nil b l')
          have h1 : (b :: l').prod = 1 := by simpa using hprod
          omega
      | cons c m' =>
          have hb : Prime b := hl b List.mem_cons_self
          have hbdvd : b ∣ (c :: m').prod := by
            have h1 : b ∣ (b :: l').prod :=
              dvd_prod_of_mem (l := b :: l') (a := b) List.mem_cons_self
            rwa [hprod] at h1
          have hbmem : b ∈ c :: m' := prime_dvd_prod_imp_mem hb hm hbdvd
          have heq : l'.prod = ((c :: m').erase b).prod := by
            have hA : b * l'.prod = (c :: m').prod := by
              rw [← List.prod_cons]
              exact hprod
            have hB : (c :: m').prod = b * ((c :: m').erase b).prod :=
              prod_erase_of_mem hbmem
            exact Nat.mul_left_cancel hb.pos (hA.trans hB)
          have hlt : l'.length < k := by
            rw [← hlen]
            simp
          have hl' : ∀ p, p ∈ l' → Prime p :=
            fun p hp => hl p (List.mem_cons_of_mem b hp)
          have hm' : ∀ p, p ∈ (c :: m').erase b → Prime p :=
            fun p hp => hm p (List.mem_of_mem_erase hp)
          have hperm : l'.Perm ((c :: m').erase b) :=
            ih l'.length hlt l' ((c :: m').erase b) rfl hl' hm' heq
          exact List.Perm.trans (List.Perm.cons b hperm) (perm_cons_erase hbmem)

/-- 算术基本定理的唯一性：两个素数分解若乘积相等，则只差一个排列。 -/
theorem prime_factorization_perm {l m : List Nat}
    (hl : ∀ p, p ∈ l → Prime p) (hm : ∀ p, p ∈ m → Prime p)
    (h : l.prod = m.prod) : l.Perm m :=
  prime_factorization_perm_aux l.length l m rfl hl hm h

/-- 算术基本定理的唯一性（计数形式）：每个素数在两个分解中出现次数相同。 -/
theorem prime_factorization_unique_counts {l m : List Nat}
    (hl : ∀ p, p ∈ l → Prime p) (hm : ∀ p, p ∈ m → Prime p)
    (h : l.prod = m.prod) : ∀ p : Nat, Prime p → l.count p = m.count p :=
  fun p _ => List.Perm.count_eq (prime_factorization_perm hl hm h) p

end Proofs
