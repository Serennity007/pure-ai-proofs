/-
  Proofs/ListExtra.lean

  Fermat 小定理（置换乘积）证明所需的列表引理，只依赖 Lean 4 核心库（无 Mathlib）。

  内容：
  * Perm 保持乘积
  * 单射 + Nodup ⇒ map 后 Nodup
  * 两个 Nodup 列表、长度相同、元素互相包含 ⇒ Perm
  * map (a * ·) 的乘积公式
  * [1..n] 的 Nodup / 成员 / 长度刻画
-/

import Proofs.Basic

namespace Proofs

/-! ## Perm 保持乘积 -/

/-- Perm 保乘积 -/
theorem perm_prod_eq {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.prod = l₂.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
      simp only [List.prod_cons]
      rw [ih]
  | swap x y l =>
      show y * (x * l.prod) = x * (y * l.prod)
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm y x]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-! ## 单射 + Nodup ⇒ map 后 Nodup -/

private theorem nodup_map_aux (f : Nat → Nat) (l : List Nat) :
    (∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) → l.Nodup → (l.map f).Nodup := by
  induction l with
  | nil => intro _ _; exact List.nodup_nil
  | cons x l' ih =>
      intro hinj hl
      have hxnot : x ∉ l' := (List.nodup_cons.mp hl).1
      have hl' : l'.Nodup := (List.nodup_cons.mp hl).2
      have ih' : (l'.map f).Nodup :=
        ih (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)) hl'
      show (f x :: l'.map f).Nodup
      refine List.nodup_cons.mpr ⟨?_, ih'⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      have hxy : x = y :=
        hinj x (List.mem_cons_self) y (List.mem_cons_of_mem x hy) hfy.symm
      exact hxnot (hxy ▸ hy)

/-- 单射 + Nodup ⇒ map 后 Nodup -/
theorem nodup_map {l : List Nat} {f : Nat → Nat}
    (hinj : ∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y)
    (hl : l.Nodup) : (l.map f).Nodup :=
  nodup_map_aux f l hinj hl

/-! ## 两个 Nodup 列表、长度相同、元素互相包含 ⇒ Perm -/

private theorem perm_of_nodup_aux (l : List Nat) :
    ∀ (m : List Nat), l.Nodup → m.Nodup → l.length = m.length →
      (∀ x, x ∈ l → x ∈ m) → l.Perm m := by
  induction l with
  | nil =>
      intro m _ _ hlen _
      have hm0 : m = [] := List.eq_nil_of_length_eq_zero hlen.symm
      exact hm0.symm ▸ List.Perm.nil
  | cons x l' ih =>
      intro m hl hm hlen hmem
      have hxmem : x ∈ m := hmem x List.mem_cons_self
      rcases List.mem_iff_append.mp hxmem with ⟨m₁, m₂, hm_eq⟩
      have hperm : m.Perm (x :: (m₁ ++ m₂)) := by
        rw [hm_eq]
        exact List.perm_middle
      have hnodup_cons : (x :: (m₁ ++ m₂)).Nodup := hperm.nodup hm
      have hnodup_mid : (m₁ ++ m₂).Nodup := (List.nodup_cons.mp hnodup_cons).2
      have hlen' : l'.length = (m₁ ++ m₂).length := by
        rw [hm_eq] at hlen
        simp only [List.length_cons, List.length_append] at hlen ⊢
        omega
      have hmem' : ∀ y, y ∈ l' → y ∈ m₁ ++ m₂ := by
        intro y hy
        have hy_m : y ∈ m := hmem y (List.mem_cons_of_mem x hy)
        rw [hm_eq] at hy_m
        rcases List.mem_append.mp hy_m with h1 | h2
        · exact List.mem_append_left m₂ h1
        · rcases List.mem_cons.mp h2 with hxy | h2
          · exfalso
            have hxnot : x ∉ l' := (List.nodup_cons.mp hl).1
            exact hxnot (hxy ▸ hy)
          · exact List.mem_append_right m₁ h2
      have ih' : l'.Perm (m₁ ++ m₂) :=
        ih (m₁ ++ m₂) (List.nodup_cons.mp hl).2 hnodup_mid hlen' hmem'
      exact (List.Perm.cons x ih').trans hperm.symm

/-- 两个 Nodup 列表、长度相同、元素互相包含 ⇒ Perm -/
theorem perm_of_nodup {l m : List Nat} (hl : l.Nodup) (hm : m.Nodup)
    (hlen : l.length = m.length) (hmem : ∀ x, x ∈ l → x ∈ m) : l.Perm m :=
  perm_of_nodup_aux l m hl hm hlen hmem

/-! ## map (a * ·) 的乘积 -/

/-- (map (a * ·) l).prod = a^l.length * l.prod -/
theorem prod_map_mul (l : List Nat) (a : Nat) :
    (l.map (fun x => a * x)).prod = a ^ l.length * l.prod := by
  induction l with
  | nil => simp
  | cons x l' ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.length_cons]
      rw [Nat.pow_succ]
      calc (a * x) * (a ^ l'.length * l'.prod)
          = a * (x * (a ^ l'.length * l'.prod)) := by rw [Nat.mul_assoc]
        _ = a * (a ^ l'.length * (x * l'.prod)) := by
              rw [Nat.mul_left_comm x (a ^ l'.length) l'.prod]
        _ = a * a ^ l'.length * (x * l'.prod) := by rw [← Nat.mul_assoc]
        _ = a ^ l'.length * a * (x * l'.prod) := by
              rw [Nat.mul_comm a (a ^ l'.length)]

/-! ## [1..n] 的列表 -/

/-- [1..n] 的 Nodup 形式 -/
theorem nodup_map_succ_range (n : Nat) :
    ((List.range n).map (fun k => k + 1)).Nodup := by
  refine nodup_map ?_ List.nodup_range
  intro x hx y hy hxy
  rw [List.mem_range] at hx hy
  omega

/-- 成员刻画：k ∈ map (·+1) (range n) ↔ 1 ≤ k ∧ k ≤ n -/
theorem mem_map_succ_range {k n : Nat} :
    k ∈ (List.range n).map (fun i => i + 1) ↔ 1 ≤ k ∧ k ≤ n := by
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, hik⟩
    rw [List.mem_range] at hi
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨k - 1, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · omega

/-- 长度 -/
theorem length_map_succ_range (n : Nat) :
    ((List.range n).map (fun k => k + 1)).length = n := by
  rw [List.length_map, List.length_range]

end Proofs
