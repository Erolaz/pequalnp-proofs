import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7369_aux

-- The digits of each number give the eight colors, starting with vertex zero.
-- Repetition implements the integer multiplicities in the family.
private def encoded : List ℕ :=
  [4962, 4962, 4962, 4962, 5691, 5691, 5691, 5691, 5205, 5205, 5205, 5205,
    5286, 5286, 5286, 5286, 5313, 5313, 5313, 5313, 5295, 5295, 5295, 5295,
    2775, 2775, 2775, 2775, 3783, 3783, 3783, 3783, 4908, 4908, 4908, 4908,
    4908, 4827, 4827, 4827, 4827, 4827, 5727, 5727, 5727, 5727, 5727, 5619,
    5619, 5619, 5619, 5619, 2613, 2613, 2613, 2613, 2613, 3828, 3828, 3828,
    3828, 3828, 2811, 2811, 2811, 2811, 2811, 3837, 3837, 3837, 3837, 3837,
    4665, 4665, 4998, 4998, 5646, 5646, 4809, 4809, 4071, 4071, 2721, 2721,
    3855, 3855, 3945, 3945, 4674, 4674, 4674, 4674, 3936, 3936, 3936, 3936,
    4917, 4917, 4917, 4647, 4647, 4647, 2478, 2478, 2478, 4098, 4098, 4098,
    2487, 2487, 2487, 2622, 2622, 2622, 2703, 2703, 2703, 3918, 3918, 3918,
    4890, 4890, 2640, 2640, 2730, 2730, 4080, 4080]

def family (k : Fin 128) (i : ZMod 8) : Fin 3 :=
  ⟨encoded.getD k.val 0 / 3 ^ i.val % 3, Nat.mod_lt _ (by decide)⟩

end PEqualNP.Outside.L_lib_7369_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_7369 :
  ∃ (n : ℕ) (cs : Fin n → ZMod 8 → Fin 3),
  0 < n ∧
  (∀ k : Fin n, ∀ i : ZMod 8, cs k i ≠ cs k (i + 1)) ∧
  (∀ i : ZMod 8,
    (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
  (∀ i j : ZMod 8, i ≠ j →
    (Finset.univ : Finset (Fin n)).sum (fun k =>
      (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
      (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0) := by
  refine ⟨128, PEqualNP.Outside.L_lib_7369_aux.family, by decide, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
