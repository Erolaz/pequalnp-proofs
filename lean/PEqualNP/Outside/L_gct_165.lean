import Mathlib.Algebra.MvPolynomial.Funext
import PEqualNP.Defs

open MvPolynomial

theorem PEqualNP.Outside.L_gct_165 : (∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ), (∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S), ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3) := by
  intro d q l ident S _ _ ε u
  let P := MvPolynomial (Option (Fin d)) ℂ
  let lhs : P := ∑ j : Fin q,
    (X none + ∑ k : Fin d, C (l k (0, j)) * X (some k)) *
    (X none + ∑ k : Fin d, C (l k (1, j)) * X (some k)) *
    (X none + ∑ k : Fin d, C (l k (2, j)) * X (some k))
  let rhs : P := (q : P) * X none ^ 3
  have equal : lhs = rhs := by
    apply MvPolynomial.funext
    intro x
    have commute (k : Fin d) (i : Fin 3) (j : Fin q) :
        l k (i, j) * x (some k) = x (some k) * l k (i, j) := mul_comm _ _
    simpa [lhs, rhs, commute] using ident (x none) (fun k => x (some k))
  let values : Option (Fin d) → S := fun t => t.elim ε u
  have mapped := congrArg (MvPolynomial.aeval values) equal
  simpa [lhs, rhs, values] using mapped
