import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic

namespace Lagneau

/-- The two polynomials have no common root, even without a characteristic restriction. -/
theorem no_common_root {R : Type*} [CommRing R] [Nontrivial R] {x : R}
    (h₄ : x ^ 2 + 1 = 0) (h₆ : x ^ 2 - x + 1 = 0) : False := by
  have h : x ^ 2 - x + 1 = (x ^ 2 + 1) - x := by ring
  rw [h, h₄, zero_sub, neg_eq_zero] at h₆
  simp [h₆] at h₄

open Polynomial

private theorem cyclotomic_four (R : Type*) [CommRing R] :
    cyclotomic 4 R = X ^ 2 + 1 := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := R) (n := 1) Nat.prime_two
  simpa [Finset.sum_range_succ, add_comm] using h

private theorem natCast_four_ne_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (4 : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).1 hz
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
  have heq : p = 4 := by omega
  exact (by decide : ¬ Nat.Prime 4) (heq ▸ Fact.out)

private theorem natCast_six_ne_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (6 : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).1 hz
  have hm : p ∣ 2 ∨ p ∣ 3 := (Fact.out : p.Prime).dvd_mul.mp (by simpa using hd)
  rcases hm with hm | hm
  · have := Nat.le_of_dvd (by decide : 0 < 2) hm
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) hm
    omega

theorem polynomial_four_iff_primitive {p : ℕ} [Fact p.Prime] (hp : 3 < p) (x : ZMod p) :
    x ^ 2 + 1 = 0 ↔ IsPrimitiveRoot x 4 := by
  let _ : NeZero (↑(4 : ℕ) : ZMod p) := ⟨natCast_four_ne_zero hp⟩
  have h := isRoot_cyclotomic_iff (n := 4) (R := ZMod p) (μ := x)
  simpa [IsRoot.def, cyclotomic_four] using h

theorem polynomial_six_iff_primitive {p : ℕ} [Fact p.Prime] (hp : 3 < p) (x : ZMod p) :
    x ^ 2 - x + 1 = 0 ↔ IsPrimitiveRoot x 6 := by
  let _ : NeZero (↑(6 : ℕ) : ZMod p) := ⟨natCast_six_ne_zero hp⟩
  have h := isRoot_cyclotomic_iff (n := 6) (R := ZMod p) (μ := x)
  simpa [IsRoot.def, cyclotomic_six] using h

private theorem card_primitiveRoots_zmod {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0 < d) :
    (primitiveRoots d (ZMod p)).card = if d ∣ p - 1 then d.totient else 0 := by
  classical
  by_cases hdiv : d ∣ p - 1
  · rw [ite_eq_left hdiv]
    have hu : d ∣ Fintype.card (ZMod p)ˣ := by rwa [ZMod.card_units]
    have hcard := IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) hu
    have hne : (Finset.univ.filter fun u : (ZMod p)ˣ => orderOf u = d).Nonempty :=
      Finset.card_pos.mp (hcard.symm ▸ Nat.totient_pos.mpr hd)
    obtain ⟨u, hu⟩ := hne
    have horder : orderOf (u : ZMod p) = d :=
      orderOf_units.trans (Finset.mem_filter.mp hu).2
    exact (IsPrimitiveRoot.iff_orderOf.mpr horder).card_primitiveRoots
  · rw [ite_eq_right hdiv]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hroot := (mem_primitiveRoots hd).mp hx
    have hx0 : x ≠ 0 := by
      intro hzero
      have hpow := hroot.pow_eq_one
      rw [hzero, zero_pow hd.ne'] at hpow
      exact zero_ne_one hpow
    let u := Units.mk0 x hx0
    have horder : orderOf u = d :=
      orderOf_units.symm.trans (IsPrimitiveRoot.iff_orderOf.mp hroot)
    exact hdiv (horder ▸ ZMod.orderOf_units_dvd_card_sub_one u)

noncomputable def firstRoots (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter fun x => x ^ 2 + 1 = 0

noncomputable def secondRoots (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter fun x => x ^ 2 - x + 1 = 0

theorem firstRoots_card {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (firstRoots p).card = if 4 ∣ p - 1 then 2 else 0 := by
  have h : firstRoots p = primitiveRoots 4 (ZMod p) := by
    ext x
    simp [firstRoots, mem_primitiveRoots (by decide : 0 < 4), polynomial_four_iff_primitive hp]
  rw [h, card_primitiveRoots_zmod (by decide : 0 < 4)]
  rfl

theorem secondRoots_card {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (secondRoots p).card = if 6 ∣ p - 1 then 2 else 0 := by
  have h : secondRoots p = primitiveRoots 6 (ZMod p) := by
    ext x
    simp [secondRoots, mem_primitiveRoots (by decide : 0 < 6), polynomial_six_iff_primitive hp]
  rw [h, card_primitiveRoots_zmod (by decide : 0 < 6)]
  rfl

theorem roots_disjoint (p : ℕ) [Fact p.Prime] : Disjoint (firstRoots p) (secondRoots p) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact no_common_root (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

theorem union_card {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (firstRoots p ∪ secondRoots p).card =
      (if 4 ∣ p - 1 then 2 else 0) + (if 6 ∣ p - 1 then 2 else 0) := by
  rw [Finset.card_union_of_disjoint (roots_disjoint p), firstRoots_card hp, secondRoots_card hp]

theorem union_card_mod_twelve {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (firstRoots p ∪ secondRoots p).card =
      (if p % 12 = 1 then 4 else if p % 12 = 5 ∨ p % 12 = 7 then 2 else 0) := by
  have h₂ : p % 2 ≠ 0 := by
    intro h
    have hdiv := (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h₃ : p % 3 ≠ 0 := by
    intro h
    have hdiv := (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hclass : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rw [union_card hp]
  simp only [Nat.dvd_iff_mod_eq_zero]
  rcases hclass with h | h | h | h
  · have h₄ : (p - 1) % 4 = 0 := by omega
    have h₆ : (p - 1) % 6 = 0 := by omega
    simp [h, h₄, h₆]
  · have h₄ : (p - 1) % 4 = 0 := by omega
    have h₆ : (p - 1) % 6 ≠ 0 := by omega
    simp [h, h₄, h₆]
  · have h₄ : (p - 1) % 4 ≠ 0 := by omega
    have h₆ : (p - 1) % 6 = 0 := by omega
    simp [h, h₄, h₆]
  · have h₄ : (p - 1) % 4 ≠ 0 := by omega
    have h₆ : (p - 1) % 6 ≠ 0 := by omega
    simp [h, h₄, h₆]


/-- The truncated natural subtraction in A396060 agrees with the
polynomial after reducing modulo p, including at m = 0. -/
theorem nat_mem_roots_iff_dvd {p m : ℕ} [Fact p.Prime] :
    (m : ZMod p) ∈ firstRoots p ∪ secondRoots p ↔
      p ∣ (m ^ 2 + 1) ∨ p ∣ (m ^ 2 - m + 1) := by
  have hm : m ≤ m ^ 2 := by
    cases m with
    | zero => simp
    | succ m => nlinarith
  have h₄ : ((m ^ 2 + 1 : ℕ) : ZMod p) = (m : ZMod p) ^ 2 + 1 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  have h₆ : ((m ^ 2 - m + 1 : ℕ) : ZMod p) = (m : ZMod p) ^ 2 - m + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hm, Nat.cast_pow, Nat.cast_one]
  rw [Finset.mem_union]
  simp only [firstRoots, secondRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← h₄, ← h₆, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]

theorem roots_card_two : (firstRoots 2 ∪ secondRoots 2).card = 1 := by decide +kernel

theorem roots_card_three : (firstRoots 3 ∪ secondRoots 3).card = 1 := by decide +kernel

#print axioms no_common_root
#print axioms union_card_mod_twelve
#print axioms nat_mem_roots_iff_dvd

end Lagneau
