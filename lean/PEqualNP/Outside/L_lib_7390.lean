import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7390_aux

private def mark (c : ZMod 7 → Fin 3) (i : ZMod 7) : ℤ :=
  if c (i - 1) = c (i + 1) then 1 else -1

private def corr (c : ZMod 7 → Fin 3) (d : ZMod 7) : ℤ :=
  ∑ i, mark c i * mark c (i + d)

private def total (c : ZMod 7 → Fin 3) : ℤ := ∑ i, mark c i

private theorem sum_total {n : ℕ} (cs : Fin n → ZMod 7 → Fin 3)
    (h : ∀ i, (∑ k, mark (cs k) i) = 0) : (∑ k, total (cs k)) = 0 := by
  unfold total
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certificate :
    ∀ c : ZMod 7 → Fin 3, (∀ i, c i ≠ c (i + 1)) →
      -3 * total c - 2 * corr c 2 - corr c 3 = 4 := by
  decide +kernel

private theorem sum_corr {n : ℕ} (cs : Fin n → ZMod 7 → Fin 3)
    (h : ∀ i j, i ≠ j → (∑ k, mark (cs k) i * mark (cs k) j) = 0)
    (d : ZMod 7) (hd : d ≠ 0) : (∑ k, corr (cs k) d) = 0 := by
  unfold corr
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun i _ => h i (i + d) (fun he => hd (by simpa using he.symm)))

end PEqualNP.Outside.L_lib_7390_aux

open PEqualNP.Outside.L_lib_7390_aux in
theorem PEqualNP.Outside.L_lib_7390 :
  ¬ (∃ (n : ℕ) (cs : Fin n → ZMod 7 → Fin 3),
    0 < n ∧
    (∀ k : Fin n, ∀ i : ZMod 7, cs k i ≠ cs k (i + 1)) ∧
    (∀ i : ZMod 7,
      (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
    (∀ i j : ZMod 7, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k =>
        (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
        (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)) := by
  rintro ⟨n, cs, hn, proper, means, pairwise⟩
  have corrTwo := sum_corr cs pairwise 2 (by decide)
  have corrThree := sum_corr cs pairwise 3 (by decide)
  have firstMoment := sum_total cs means
  have hz : (∑ k : Fin n, (4 : ℤ)) = 0 := by
    calc
      _ = ∑ k : Fin n, (-3 * total (cs k) - 2 * corr (cs k) 2 - corr (cs k) 3) := by
        exact Finset.sum_congr rfl fun k _ => (certificate (cs k) (proper k)).symm
      _ = 0 := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,
          firstMoment, corrTwo, corrThree, mul_zero, sub_zero]
  simp at hz
  omega
