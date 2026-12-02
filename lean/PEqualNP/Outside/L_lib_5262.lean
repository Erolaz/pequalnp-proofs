import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5262_aux

def code (p : Fin 6 → Bool) : ℕ :=
  ∑ i : Fin 6, if p i then 2 ^ (i : ℕ) else 0

def rows : Finset (Fin 6 → Bool) :=
  Finset.univ.filter fun p => code p ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset ℕ)

def bit (b : Bool) : ZMod 4 := if b then 1 else 0

def part (i j : Fin 6) (flag : Bool) : Finset (Fin 6 → Bool) :=
  rows.filter fun p => (p i == p j) == flag

def data (i j : Fin 6) : Bool × ℕ × List (ℕ × ℕ) :=
  match i.val, j.val with
  | 0, 1 => (false, 21, [(1, 1), (41, 3), (61, 1)])
  | 0, 2 => (false, 14, [(1, 1), (51, 3), (60, 3), (62, 2)])
  | 0, 3 => (false, 14, [(1, 1), (51, 3), (60, 3), (62, 2)])
  | 0, 4 => (false, 20, [(1, 1), (41, 3), (60, 1)])
  | 0, 5 => (true, 14, [(0, 1), (51, 3), (61, 3), (63, 2)])
  | 1, 2 => (false, 13, [(2, 1), (51, 3), (60, 3), (61, 2)])
  | 1, 3 => (false, 13, [(2, 1), (51, 3), (60, 3), (61, 2)])
  | 1, 4 => (true, 13, [(0, 1), (51, 3), (62, 3), (63, 2)])
  | 1, 5 => (false, 23, [(2, 1), (41, 3), (60, 3), (61, 2)])
  | 2, 3 => (true, 13, [(0, 1), (51, 3), (62, 3), (63, 2)])
  | 2, 4 => (true, 20, [(0, 1), (41, 3), (61, 1)])
  | 2, 5 => (true, 24, [(0, 1), (37, 3), (61, 1)])
  | 3, 4 => (true, 24, [(0, 1), (37, 3), (61, 1)])
  | 3, 5 => (true, 20, [(0, 1), (41, 3), (61, 1)])
  | 4, 5 => (true, 13, [(0, 1), (51, 3), (62, 3), (63, 2)])
  | _, _ => (false, 0, [])

def candidate (m : ℕ) : Fin 6 → Bool := fun k => m.testBit k.val

def coeff (ds : List (ℕ × ℕ)) (p : Fin 6 → Bool) : ZMod 4 :=
  ((ds.find? fun pair => pair.1 == code p).map Prod.snd).getD 0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem obstruction : ∀ i j : Fin 6, i < j →
    let w := data i j
    let x := candidate w.2.1
    let c := coeff w.2.2
    let S := part i j w.1
    x ∉ S ∧ (∑ p ∈ S, c p) = 1 ∧
      ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k) := by
  decide +kernel

end PEqualNP.Outside.L_lib_5262_aux

open PEqualNP.Outside.L_lib_5262_aux in
theorem PEqualNP.Outside.L_lib_5262 : ¬ (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) := by
  rintro ⟨i, j, hlt, all⟩
  let w := data i j
  let x := candidate w.2.1
  let c := coeff w.2.2
  obtain ⟨hout, hsum, hcoords⟩ := obstruction i j hlt
  exact hout ((all w.1 x).mpr ⟨c, hsum, hcoords⟩)
