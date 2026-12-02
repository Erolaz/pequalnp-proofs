import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_149_aux

private def bits (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private theorem split (n : ℕ) : bits n = n % 2 + bits (n / 2) := by
  by_cases h : n = 0
  · subst n; simp [bits]
  · unfold bits
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero h), List.sum_cons]

private theorem inc (n : ℕ) : bits (n + 1) ≤ bits n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [split (n + 1), split n]
    by_cases hmod : n % 2 = 0
    · have hq : (n + 1) / 2 = n / 2 := by omega
      have hr : (n + 1) % 2 = 1 := by omega
      rw [hq, hr, hmod]
      omega
    · have hq : (n + 1) / 2 = n / 2 + 1 := by omega
      have hr : (n + 1) % 2 = 0 := by omega
      rw [hq, hr]
      have h := ih (n / 2) (by omega)
      omega

private theorem addPower (n k : ℕ) : bits (n + 2 ^ k) ≤ bits n + 1 := by
  induction k generalizing n with
  | zero => simpa using inc n
  | succ k ih =>
    rw [pow_succ, split (n + 2 ^ k * 2), split n]
    have hq : (n + 2 ^ k * 2) / 2 = n / 2 + 2 ^ k := by omega
    have hr : (n + 2 ^ k * 2) % 2 = n % 2 := by omega
    rw [hq, hr]
    have h := ih (n / 2)
    omega

private theorem addScaled (n a k : ℕ) : bits (n + a * 2 ^ k) ≤ bits n + a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, ← add_assoc]
    have h := addPower (n + a * 2 ^ k) k
    omega

theorem claim (n : ℕ) (α : Fin n → ℕ) :
    (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧
      2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n := by
  classical
  constructor
  · have aux (s : Finset (Fin n)) : bits (∑ j ∈ s, α j * 2 ^ (j : ℕ)) ≤ ∑ j ∈ s, α j := by
      induction s using Finset.induction_on with
      | empty => simp [bits]
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (α j * 2 ^ (j : ℕ))]
        exact (addScaled _ _ _).trans (by omega)
    exact aux Finset.univ
  · rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    calc
      2 * (α j * 2 ^ (j : ℕ)) = α j * 2 ^ ((j : ℕ) + 1) := by rw [pow_succ]; ring
      _ ≤ α j * 2 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) j.isLt)

end PEqualNP.Outside.L_gct_149_aux

theorem PEqualNP.Outside.L_gct_149 : (∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n) :=
  PEqualNP.Outside.L_gct_149_aux.claim
