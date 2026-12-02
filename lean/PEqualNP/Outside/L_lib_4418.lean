import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4418_aux

def rows : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))

def bit (b : Bool) : ZMod 4 := if b then 1 else 0

def inHull (x : Fin 3 → Bool) : Prop :=
  ∃ c : (Fin 3 → Bool) → ZMod 4,
    (∑ p ∈ rows, c p) = 1 ∧ ∀ i, (∑ p ∈ rows, c p * bit (p i)) = bit (x i)

theorem hullMem (x : Fin 3 → Bool) : x ∈ rows ↔ inHull x := by
  classical
  constructor
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, by simp [hx], ?_⟩
    intro i
    simp [ite_mul, hx]
  · intro _
    simp [rows]

end PEqualNP.Outside.L_lib_4418_aux

open PEqualNP.Outside.L_lib_4418_aux in
theorem PEqualNP.Outside.L_lib_4418 : let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 3 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
  @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel := by
  classical
  change rows = @Finset.filter _ inHull (fun x => Classical.propDecidable (inHull x)) Finset.univ
  ext x
  rw [Finset.mem_filter]
  exact (hullMem x).trans (and_iff_right (Finset.mem_univ x)).symm
