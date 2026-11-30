import Proofs.Basic
import Proofs.Congruence
import Proofs.ListExtra

open Proofs

namespace Proofs

/-! # Fermat 小定理

如果 p 是素数且 p ∤ a，则 a^(p-1) ≡ 1 (mod p)。

证明思路（置换乘积）：
令 L = [1, 2, ..., p-1]。映射 k ↦ (a*k) % p 在 L 上是单射（因为 p ∤ a 且 p 是素数），
所以 L.map f 是 L 的一个排列；于是两者乘积相同：
  ∏ ((a*k) % p) = ∏ k = (p-1)!.
而每一项 (a*k) % p ≡ a*k (mod p)，所以
  (p-1)! ≡ a^(p-1) * (p-1)! (mod p).
又 p ∤ (p-1)!，由 Euclid 引理约去 (p-1)!，得 a^(p-1) ≡ 1 (mod p)。
-/

/-- 若素数 p 整除列表乘积，则 p 整除其中某个元素。 -/
theorem prime_dvd_prod_imp_dvd_mem {p : Nat} (hp : Prime p) :
    ∀ {l : List Nat}, p ∣ l.prod → ∃ x, x ∈ l ∧ p ∣ x := by
  intro l
  induction l with
  | nil =>
      intro h
      exfalso
      rw [List.prod_nil] at h
      have hle : p ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) h
      have h2 : 2 ≤ p := hp.two_le
      omega
  | cons x l ih =>
      intro h
      rw [List.prod_cons] at h
      rcases prime_dvd_mul hp x l.prod h with hx | hl
      · exact ⟨x, List.mem_cons_self, hx⟩
      · rcases ih hl with ⟨y, hy, hpy⟩
        exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩

/-- p 素数时，p 不整除 (p-1)!（列表形式 [1,...,p-1] 的乘积）。 -/
theorem prime_not_dvd_prod_range_succ {p : Nat} (hp : Prime p) :
    ¬ p ∣ ((List.range (p - 1)).map (fun k => k + 1)).prod := by
  intro h
  rcases prime_dvd_prod_imp_dvd_mem hp h with ⟨x, hx, hpx⟩
  rw [List.mem_map] at hx
  rcases hx with ⟨k, hk, hkx⟩
  rw [← hkx] at hpx
  have hklt : k < p - 1 := List.mem_range.mp hk
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have hlt : k + 1 < p := by omega
  have hle : p ≤ k + 1 := Nat.le_of_dvd hpos hpx
  omega

/-- **Fermat 小定理**（互素形式）：p 素数，p ∤ a ⇒ a^(p-1) ≡ 1 (mod p)。 -/
theorem pow_pred_modEq_one {p a : Nat} (hp : Prime p) (hpa : ¬ p ∣ a) :
    ModEq (a ^ (p - 1)) 1 p := by
  have hp0 : 0 < p := hp.pos
  have ha0 : a ≠ 0 := by
    intro h0
    apply hpa
    rw [h0]
    exact Nat.dvd_zero p
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
  let L : List Nat := (List.range (p - 1)).map (fun k => k + 1)
  have hLlen : L.length = p - 1 := by
    show ((List.range (p - 1)).map (fun k => k + 1)).length = p - 1
    rw [List.length_map, List.length_range]
  have hLnodup : L.Nodup := by
    show ((List.range (p - 1)).map (fun k => k + 1)).Nodup
    exact nodup_map_succ_range (p - 1)
  have hLmem : ∀ k, k ∈ L ↔ 1 ≤ k ∧ k ≤ p - 1 := by
    intro k
    show k ∈ (List.range (p - 1)).map (fun i => i + 1) ↔ 1 ≤ k ∧ k ≤ p - 1
    exact mem_map_succ_range
  let f : Nat → Nat := fun k => (a * k) % p
  have hf_mem : ∀ k, k ∈ L → f k ∈ L := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := (hLmem k).mp hk
    show (a * k) % p ∈ L
    have hrlt : (a * k) % p < p := Nat.mod_lt _ hp0
    have hrne : (a * k) % p ≠ 0 := by
      intro hzero
      have hdvd : p ∣ a * k := Nat.dvd_of_mod_eq_zero hzero
      rcases prime_dvd_mul hp a k hdvd with hpa' | hpk
      · exact hpa hpa'
      · have hklt : k < p := by omega
        have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_lt hpk hklt
        omega
    have hr1 : 1 ≤ (a * k) % p := Nat.one_le_iff_ne_zero.mpr hrne
    exact (hLmem _).mpr ⟨hr1, by omega⟩
  have hf_inj : ∀ x, x ∈ L → ∀ y, y ∈ L → f x = f y → x = y := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := (hLmem x).mp hx
    obtain ⟨hy1, hy2⟩ := (hLmem y).mp hy
    have hmod : ModEq (a * x) (a * y) p := hxy
    rcases Nat.lt_or_ge x y with hlt | hge
    · -- x < y
      have hxy' : x ≤ y := Nat.le_of_lt hlt
      have hd : p ∣ a * (y - x) := by
        have h := dvd_of_modEq (modEq_symm hmod)
        rwa [← Nat.mul_sub_left_distrib] at h
      rcases prime_dvd_mul hp a (y - x) hd with hpa' | hyx
      · exact absurd hpa' hpa
      · have hlt' : y - x < p := by omega
        have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hyx hlt'
        omega
    · -- y ≤ x
      have hd : p ∣ a * (x - y) := by
        have h := dvd_of_modEq hmod
        rwa [← Nat.mul_sub_left_distrib] at h
      rcases prime_dvd_mul hp a (x - y) hd with hpa' | hxy'
      · exact absurd hpa' hpa
      · have hlt' : x - y < p := by omega
        have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hxy' hlt'
        omega
  have hmapnodup : (L.map f).Nodup := nodup_map hf_inj hLnodup
  have hmap_mem : ∀ x, x ∈ L.map f → x ∈ L := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨k, hk, hkx⟩
    rw [← hkx]
    exact hf_mem k hk
  have hperm : (L.map f).Perm L :=
    perm_of_nodup hmapnodup hLnodup (by rw [List.length_map, hLlen]) hmap_mem
  have hprod1 : (L.map f).prod = L.prod := perm_prod_eq hperm
  have hprod2 : (L.map (fun k => a * k)).prod = a ^ L.length * L.prod := prod_map_mul L a
  have hcong : ModEq (L.map f).prod (a ^ (p - 1) * L.prod) p := by
    have h1 : ModEq (L.map f).prod (L.map (fun k => a * k)).prod p :=
      modEq_prod_map (fun x _ => by
        show ((a * x) % p) % p = (a * x) % p
        rw [Nat.mod_mod])
    rw [hprod2, hLlen] at h1
    exact h1
  have hmain : ModEq L.prod (a ^ (p - 1) * L.prod) p :=
    modEq_trans (modEq_symm (show ModEq (L.map f).prod L.prod p from by
      unfold ModEq
      rw [hprod1])) hcong
  have hsplit : a ^ (p - 1) * L.prod = L.prod + (a ^ (p - 1) - 1) * L.prod := by
    have hle : 1 ≤ a ^ (p - 1) := Nat.one_le_pow (p - 1) a (by omega)
    have hx : a ^ (p - 1) - 1 + 1 = a ^ (p - 1) := Nat.sub_add_cancel hle
    calc a ^ (p - 1) * L.prod = (a ^ (p - 1) - 1 + 1) * L.prod := by rw [hx]
    _ = (a ^ (p - 1) - 1) * L.prod + 1 * L.prod := Nat.add_mul _ _ _
    _ = (a ^ (p - 1) - 1) * L.prod + L.prod := by rw [Nat.one_mul]
    _ = L.prod + (a ^ (p - 1) - 1) * L.prod := Nat.add_comm _ _
  have hX : p ∣ (a ^ (p - 1) - 1) * L.prod := by
    rw [hsplit] at hmain
    have hsub : ModEq ((L.prod + (a ^ (p - 1) - 1) * L.prod) - L.prod)
        (L.prod - L.prod) p :=
      modEq_sub (modEq_symm hmain) (modEq_refl L.prod p) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left, Nat.sub_self] at hsub
    exact modEq_zero_iff_dvd.mp hsub
  rcases prime_dvd_mul hp (a ^ (p - 1) - 1) L.prod hX with hd | hbad
  · exact modEq_of_dvd (Nat.one_le_pow (p - 1) a (by omega)) hd
  · exact absurd hbad (prime_not_dvd_prod_range_succ hp)

/-- **Fermat 小定理**（一般形式）：p 素数 ⇒ p ∣ a^p - a。 -/
theorem prime_dvd_pow_sub_self {p a : Nat} (hp : Prime p) : p ∣ a ^ p - a := by
  have hp1 : p = 1 + (p - 1) := by
    have h := Nat.sub_add_cancel (Nat.succ_le_of_lt hp.pos)
    calc p = (p - 1) + 1 := h.symm
    _ = 1 + (p - 1) := Nat.add_comm _ _
  have hp2 : p = (p - 1) + 1 := (Nat.sub_add_cancel (Nat.succ_le_of_lt hp.pos)).symm
  by_cases hpa : p ∣ a
  · have hpow : a ^ p = a * a ^ (p - 1) := by
      calc a ^ p = a ^ (1 + (p - 1)) := congrArg (fun e => a ^ e) hp1
      _ = a ^ 1 * a ^ (p - 1) := Nat.pow_add a 1 (p - 1)
      _ = a * a ^ (p - 1) := by rw [Nat.pow_one]
    have hd : p ∣ a ^ p := by
      rw [hpow]
      exact dvd_mul_of_dvd_left hpa (a ^ (p - 1))
    exact Nat.dvd_sub hd hpa
  · have hflt : ModEq (a ^ (p - 1)) 1 p := pow_pred_modEq_one hp hpa
    have hmul := modEq_mul hflt (modEq_refl a p)
    have hpow : a ^ p = a ^ (p - 1) * a := by
      calc a ^ p = a ^ ((p - 1) + 1) := congrArg (fun e => a ^ e) hp2
      _ = a ^ (p - 1) * a ^ 1 := Nat.pow_add a (p - 1) 1
      _ = a ^ (p - 1) * a := by rw [Nat.pow_one]
    have ha : ModEq (a ^ p) a p := by
      rw [hpow]
      simpa using hmul
    exact dvd_of_modEq ha

end Proofs
