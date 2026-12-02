import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7388_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem singleColor (c : ZMod 5 → Fin 3) (h : ∀ i, c i ≠ c (i+1)) :
    (∑ i : ZMod 5, if c (i-1) = c (i+1) then (1 : ℤ) else -1) = -1 := by
  revert c
  decide +kernel

end PEqualNP.Outside.L_lib_7388_aux

theorem PEqualNP.Outside.L_lib_7388 : (¬ (∃ (n : ℕ) (cs : Fin n → ZMod 5 → Fin 3),
  0 < n ∧
  (∀ k : Fin n, ∀ i : ZMod 5, cs k i ≠ cs k (i + 1)) ∧
  (∀ i : ZMod 5,
    (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
  (∀ i j : ZMod 5, i ≠ j →
    (Finset.univ : Finset (Fin n)).sum (fun k =>
      (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
      (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0))) := by
  rintro ⟨n, cs, hn, hp, hm, _⟩
  have ht : (∑ i : ZMod 5, ∑ k : Fin n,
      if cs k (i-1) = cs k (i+1) then (1 : ℤ) else -1) = 0 := by
    simp only [hm, Finset.sum_const_zero]
  rw [Finset.sum_comm] at ht
  simp_rw [fun k => PEqualNP.Outside.L_lib_7388_aux.singleColor (cs k) (hp k)] at ht
  simp at ht
  omega
