import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_147_aux

open Polynomial

private noncomputable def u : Polynomial ℤ := -C 57 + C 912 * X ^ 5 - C 969 * X ^ 6 + C 969 * X ^ 16 - C 912 * X ^ 17 + C 57 * X ^ 22
private noncomputable def v : Polynomial ℤ := C 272 * X - C 374 * X ^ 2 + C 646 * X ^ 10 - C 646 * X ^ 12 + C 374 * X ^ 20 - C 272 * X ^ 21

private noncomputable def qPlus : Polynomial ℤ :=
  57 +
  355 * X +
  1144 * X ^ 2 +
  2464 * X ^ 3 +
  3949 * X ^ 4 +
  4951 * X ^ 5 +
  4951 * X ^ 6 +
  3949 * X ^ 7 +
  2464 * X ^ 8 +
  1144 * X ^ 9 +
  355 * X ^ 10 +
  57 * X ^ 11

private noncomputable def qMinus : Polynomial ℤ :=
  57 +
  557 * X +
  1841 * X ^ 2 +
  4205 * X ^ 3 +
  7900 * X ^ 4 +
  12220 * X ^ 5 +
  16471 * X ^ 6 +
  19971 * X ^ 7 +
  22050 * X ^ 8 +
  22050 * X ^ 9 +
  19971 * X ^ 10 +
  16471 * X ^ 11 +
  12220 * X ^ 12 +
  7900 * X ^ 13 +
  4205 * X ^ 14 +
  1841 * X ^ 15 +
  557 * X ^ 16 +
  57 * X ^ 17

private theorem plus_factor : u + v = (X - 1) ^ 11 * qPlus := by
  simp only [u, v, qPlus, map_ofNat]
  ring

private theorem minus_factor : u - v = (X - 1) ^ 5 * qMinus := by
  simp only [u, v, qMinus, map_ofNat]
  ring

theorem exact_factor : (X - 1 : Polynomial ℤ) ^ 16 ∣ u ^ 2 - v ^ 2 ∧
    ¬ (X - 1 : Polynomial ℤ) ^ 17 ∣ u ^ 2 - v ^ 2 := by
  set p : Polynomial ℤ := X - 1 with hp
  have hfactor : u ^ 2 - v ^ 2 = p ^ 16 * (qPlus * qMinus) := by
    calc
      u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
      _ = (p ^ 11 * qPlus) * (p ^ 5 * qMinus) := by rw [hp, plus_factor, minus_factor]
      _ = p ^ 16 * (qPlus * qMinus) := by ring
  refine ⟨⟨qPlus * qMinus, hfactor⟩, ?_⟩
  rintro ⟨r, hr⟩
  have h0 : p ≠ 0 := by
    rw [hp]
    simpa using (X_sub_C_ne_zero (1 : ℤ))
  have hquot : qPlus * qMinus = p * r := by
    apply mul_left_cancel₀ (pow_ne_zero 16 h0)
    rw [← hfactor, hr, show (17 : ℕ) = 16 + 1 by decide, pow_succ, mul_assoc]
  have he := congrArg (eval (1 : ℤ)) hquot
  norm_num [qPlus, qMinus, hp] at he

end PEqualNP.Outside.L_gct_147_aux

theorem PEqualNP.Outside.L_gct_147 : ((Polynomial.X - 1 : Polynomial ℤ) ^ 16 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 ∧ ¬ (Polynomial.X - 1 : Polynomial ℤ) ^ 17 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2) := by
  exact PEqualNP.Outside.L_gct_147_aux.exact_factor
