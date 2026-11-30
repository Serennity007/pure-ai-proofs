import Proofs.Basic

open Proofs

namespace Proofs

/-! # 模同余（Nat）

为 Fermat 小定理准备的最小同余框架，不依赖 Mathlib。 -/

/-- `ModEq a b n`：a 与 b 模 n 同余。 -/
def ModEq (a b n : Nat) : Prop := a % n = b % n

theorem modEq_refl (a n : Nat) : ModEq a a n := rfl

theorem modEq_symm {a b n : Nat} (h : ModEq a b n) : ModEq b a n := h.symm

theorem modEq_trans {a b c n : Nat} (h1 : ModEq a b n) (h2 : ModEq b c n) : ModEq a c n :=
  h1.trans h2

theorem modEq_mod (a n : Nat) : ModEq (a % n) a n := by
  unfold ModEq
  rw [Nat.mod_mod]

theorem modEq_zero_iff_dvd {a n : Nat} : ModEq a 0 n ↔ n ∣ a := by
  constructor
  · intro h
    unfold ModEq at h
    exact Nat.dvd_of_mod_eq_zero (by simpa using h)
  · intro h
    unfold ModEq
    simpa using Nat.mod_eq_zero_of_dvd h

/-- 若 b ≤ a 且 n ∣ a - b，则 a ≡ b (mod n)。 -/
theorem modEq_of_dvd {a b n : Nat} (hba : b ≤ a) (hd : n ∣ a - b) : ModEq a b n := by
  unfold ModEq
  have ha : a = b + (a - b) := (Nat.add_sub_cancel' hba).symm
  rw [ha, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]

/-- 若 a ≡ b (mod n) 且 b ≤ a 且 n > 0，则 n ∣ a - b。 -/
theorem dvd_of_modEq {a b n : Nat} (h : ModEq a b n) : n ∣ a - b := by
  have ha : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
  have hb : b = n * (b / n) + b % n := (Nat.div_add_mod b n).symm
  have hca : a % n ≤ b := by
    rw [h]
    exact Nat.mod_le b n
  have h1 : a - b = (a - a % n) - (b - a % n) := (Nat.sub_sub_sub_cancel_right hca).symm
  have h2 : a - a % n = n * (a / n) := Nat.sub_eq_of_eq_add ha
  have hb' : b = n * (b / n) + a % n := by
    calc b = n * (b / n) + b % n := hb
    _ = n * (b / n) + a % n := by rw [← h]
  have h3 : b - a % n = n * (b / n) := Nat.sub_eq_of_eq_add hb'
  refine ⟨a / n - b / n, ?_⟩
  rw [h1, h2, h3, ← Nat.mul_sub_left_distrib]

theorem modEq_add {a a' b b' n : Nat} (h1 : ModEq a a' n) (h2 : ModEq b b' n) :
    ModEq (a + b) (a' + b') n := by
  unfold ModEq at *
  calc (a + b) % n = (a % n + b % n) % n := Nat.add_mod a b n
  _ = (a' % n + b' % n) % n := by rw [h1, h2]
  _ = (a' + b') % n := (Nat.add_mod a' b' n).symm

theorem modEq_mul {a a' b b' n : Nat} (h1 : ModEq a a' n) (h2 : ModEq b b' n) :
    ModEq (a * b) (a' * b') n := by
  unfold ModEq at *
  calc (a * b) % n = (a % n * (b % n)) % n := Nat.mul_mod a b n
  _ = (a' % n * (b' % n)) % n := by rw [h1, h2]
  _ = (a' * b') % n := (Nat.mul_mod a' b' n).symm

theorem modEq_pow {a b n : Nat} (h : ModEq a b n) : ∀ k, ModEq (a ^ k) (b ^ k) n
  | 0 => by
      unfold ModEq
      rw [Nat.pow_zero, Nat.pow_zero]
  | k + 1 => by
      show ModEq (a ^ k * a) (b ^ k * b) n
      exact modEq_mul (modEq_pow h k) h

/-- 模 n 的乘积同余：逐点同余 ⇒ 乘积同余。 -/
theorem modEq_prod_map {l : List Nat} {f g : Nat → Nat} {n : Nat}
    (h : ∀ x, x ∈ l → ModEq (f x) (g x) n) :
    ModEq (l.map f).prod (l.map g).prod n := by
  induction l with
  | nil =>
      show ModEq 1 1 n
      exact modEq_refl 1 n
  | cons x l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
      exact modEq_mul (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- 两个数都小于 n 且模 n 同余 ⇒ 相等。 -/
theorem modEq_lt {a b n : Nat} (h : ModEq a b n) (ha : a < n) (hb : b < n) : a = b := by
  unfold ModEq at h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

/-- 加法同余的右消去：`(x + r) % n = (y + r) % n ⇒ x % n = y % n`。 -/
theorem modEq_cancel_add_right {x y r n : Nat} (h : (x + r) % n = (y + r) % n) :
    x % n = y % n := by
  rcases Nat.lt_or_ge x y with hlt | hge
  · have hxy : x ≤ y := Nat.le_of_lt hlt
    have hd : n ∣ y - x := by
      have h' : ModEq (y + r) (x + r) n := h.symm
      have hd' := dvd_of_modEq h'
      rwa [Nat.add_sub_add_right] at hd'
    exact (modEq_of_dvd hxy hd).symm
  · have hyx : y ≤ x := hge
    have hd : n ∣ x - y := by
      have hd' := dvd_of_modEq h
      rwa [Nat.add_sub_add_right] at hd'
    exact modEq_of_dvd hyx hd

/-- 减法保持同余。 -/
theorem modEq_sub {a a' b b' n : Nat} (h1 : ModEq a a' n) (h2 : ModEq b b' n)
    (hba : b ≤ a) (hba' : b' ≤ a') : ModEq (a - b) (a' - b') n := by
  unfold ModEq at *
  have ha : a = (a - b) + b := (Nat.sub_add_cancel hba).symm
  have ha' : a' = (a' - b') + b' := (Nat.sub_add_cancel hba').symm
  have key : ((a - b) + b) % n = ((a' - b') + b') % n := by
    rw [← ha, ← ha', h1]
  have key2 : ((a - b) % n + b % n) % n = ((a' - b') % n + b' % n) % n := by
    rw [← Nat.add_mod, ← Nat.add_mod]
    exact key
  rw [← h2] at key2
  have key3 : ((a - b) % n) % n = ((a' - b') % n) % n := modEq_cancel_add_right key2
  rw [Nat.mod_mod, Nat.mod_mod] at key3
  exact key3

end Proofs
