import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace LagneauLocalFactors

/-- Being a surviving residue for both of the fixed polynomials. -/
def Survives {q : ℕ} (m : ZMod q) : Prop :=
  (((m ^ 2 + 1) * (m ^ 2 - m + 1)).val).Coprime q

instance {q : ℕ} (m : ZMod q) : Decidable (Survives m) := by
  unfold Survives
  infer_instance

private theorem progression_shift {q : ℕ} (hq : Nat.Coprime 6 q) (r s : ZMod q) :
    ∃ e : ZMod q ≃ ZMod q, ∀ k, 6 * (e k) + s = 6 * k + r := by
  let u := ZMod.unitOfCoprime 6 hq
  let t : ZMod q := (↑u⁻¹ : ZMod q) * (r - s)
  have hu : (6 : ZMod q) = (u : ZMod q) :=
    (ZMod.coe_unitOfCoprime 6 hq).symm
  have hu_inv : (u : ZMod q) * (↑u⁻¹ : ZMod q) = 1 := Units.mul_inv u
  have ht : (6 : ZMod q) * t = r - s := by
    dsimp only [t]
    rw [hu, ← mul_assoc, hu_inv, one_mul]
  refine ⟨Equiv.addRight t, ?_⟩
  intro k
  change 6 * (k + t) + s = 6 * k + r
  rw [mul_add, ht]
  ring

/-- Every two progressions of slope 6 have equally many surviving residues
modulo a positive modulus coprime to 6. This includes the two relevant offsets. -/
theorem card_survives_progression_eq {q : ℕ} [NeZero q] (hq : Nat.Coprime 6 q)
    (r s : ZMod q) :
    Fintype.card {k : ZMod q // Survives (6 * k + r)} =
      Fintype.card {k : ZMod q // Survives (6 * k + s)} := by
  obtain ⟨e, he⟩ := progression_shift hq r s
  let e' : {k : ZMod q // Survives (6 * k + r)} ≃
      {k : ZMod q // Survives (6 * k + s)} :=
    e.subtypeEquiv (fun k => by rw [he k])
  exact Fintype.card_congr e'

theorem root_set_thirteen :
    ∀ m : ZMod 13, ¬ Survives m ↔ m = 4 ∨ m = 5 ∨ m = 8 ∨ m = 10 := by
  decide +kernel

#print axioms LagneauLocalFactors.card_survives_progression_eq
#print axioms LagneauLocalFactors.root_set_thirteen

end LagneauLocalFactors
