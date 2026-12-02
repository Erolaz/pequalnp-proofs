import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4437_aux

def code (p : Fin 4 → Bool) : ℕ :=
  ∑ i : Fin 4, if p i = true then 2 ^ (i : ℕ) else 0

def rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter fun p => code p ∈ ({1, 2, 4, 11, 13, 14} : Finset ℕ) ↔ (1 : ℕ) = 1

def bit (b : Bool) : ZMod 4 := if b then 1 else 0

def weight (i : Fin 4) : ZMod 4 :=
  ([3, 3, 3, 1] : List (ZMod 4)).getD i.val 0

def linearValue (p : Fin 4 → Bool) : ZMod 4 :=
  ∑ i, weight i * bit (p i)

def InHull (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod 4, (∑ p ∈ rel, c p) = 1 ∧
    ∀ i, (∑ p ∈ rel, c p * bit (p i)) = bit (x i)

theorem classified : ∀ x : Fin 4 → Bool, x ∈ rel ↔ linearValue x = 3 := by
  decide +kernel

theorem mem_hull (x : Fin 4 → Bool) : x ∈ rel ↔ InHull x := by
  classical
  constructor
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, by simp [hx], ?_⟩
    intro i
    simp [ite_mul, hx]
  · rintro ⟨c, hsum, hcoords⟩
    apply (classified x).mpr
    calc
      linearValue x = ∑ i, weight i * (∑ p ∈ rel, c p * bit (p i)) := by
        unfold linearValue
        simp_rw [hcoords]
      _ = ∑ i, ∑ p ∈ rel, weight i * (c p * bit (p i)) := by
        simp_rw [Finset.mul_sum]
      _ = ∑ p ∈ rel, ∑ i, weight i * (c p * bit (p i)) := by
        rw [Finset.sum_comm]
      _ = ∑ p ∈ rel, c p * linearValue p := by
        apply Finset.sum_congr rfl
        intro p _
        unfold linearValue
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ p ∈ rel, c p * 3 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(classified p).mp hp]
      _ = 3 := by rw [← Finset.sum_mul, hsum, one_mul]

end PEqualNP.Outside.L_lib_4437_aux

open PEqualNP.Outside.L_lib_4437_aux in
theorem PEqualNP.Outside.L_lib_4437 : let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel := by
  classical
  change rel = @Finset.filter _ InHull (fun p => Classical.propDecidable (InHull p)) Finset.univ
  ext x
  rw [Finset.mem_filter]
  exact (mem_hull x).trans (and_iff_right (Finset.mem_univ x)).symm
