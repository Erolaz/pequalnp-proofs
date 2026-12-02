import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7395

open MvPolynomial

variable {R : Type} [CommRing R] {n : ℕ}

private abbrev V (n : ℕ) := Fin n

private def vars (xs : List (V n)) : (V n) →₀ ℕ :=
  (↑xs : Multiset (V n)).toFinsupp

private noncomputable def term (xs : List (V n)) (r : R) : MvPolynomial (V n) R :=
  monomial (vars xs) r

private lemma varsAppend (xs ys : List (V n)) : vars (xs ++ ys) = vars xs + vars ys := by
  change Multiset.toFinsupp ((↑xs : Multiset (V n)) + (↑ys : Multiset (V n))) = _
  exact Multiset.toFinsupp_add _ _

private lemma varsNonzero (xs : List (V n)) (h : xs ≠ []) : (0 : (V n) →₀ ℕ) ≠ vars xs := by
  intro he
  have he' : Multiset.toFinsupp (0 : Multiset (V n)) = Multiset.toFinsupp (↑xs) := he
  have hz : (0 : Multiset (V n)) = ↑xs := Multiset.toFinsupp.injective he'
  apply h
  simpa using (congrArg Multiset.card hz).symm

private lemma termNil (r : R) : term (n:=n) [] r = C r := rfl

private lemma termMul (xs ys : List (V n)) (r s : R) :
    term xs r * term ys s = term (xs ++ ys) (r * s) := by
  simp [term, monomial_mul_monomial, varsAppend]

private lemma termX (i : V n) : term [i] (1 : R) = X i := by
  simp [term, vars, X]

private lemma termCoeff (xs ys : List (V n)) (r : R) :
    (term xs r).coeff (vars ys) = if (↑xs : Multiset (V n)) = ↑ys then r else 0 := by
  simp [term, vars]

private lemma termCoeffOtherDegree (xs ys : List (V n)) (r : R) (h : xs.length ≠ ys.length) :
    (term xs r).coeff (vars ys) = 0 := by
  rw [termCoeff, ite_eq_right]
  intro he
  apply h
  simpa using congrArg Multiset.card he

private lemma constVanish (xs : List (V n)) (r : R) (h : xs ≠ []) :
    (C r : MvPolynomial (V n) R).coeff (vars xs) = 0 := by
  rw [← termNil]
  apply termCoeffOtherDegree
  intro he
  exact h (List.eq_nil_of_length_eq_zero he.symm)

private lemma constCoeff (r : R) : (C r : MvPolynomial (V n) R).coeff (vars []) = r := by
  rw [← termNil, termCoeff]
  simp

private def EdgeOK (adj : V n → V n → Bool) (a b : V n) : Prop :=
  a.val < b.val ∧ adj a b = true

private instance (adj : V n → V n → Bool) (a b : V n) : Decidable (EdgeOK adj a b) := by
  unfold EdgeOK
  infer_instance

private noncomputable def edgeSum {T : Type*} [AddCommMonoid T]
    (adj : V n → V n → Bool) (f : V n → V n → T) : T :=
  ∑ a, ∑ b, if EdgeOK adj a b then f a b else 0

private noncomputable def quad (a b : V n) (r : R) : MvPolynomial (V n) R :=
  term [a,a] r + term [a,b] r + term [b,b] r

private noncomputable def cubic (a b w : V n) (r : R) : MvPolynomial (V n) R :=
  term [a,a,w] r + term [a,b,w] r + term [b,b,w] r

private lemma quadExpand (a b : V n) (r : R) :
    C r * (X a ^ (2 : ℕ) + X a * X b + X b ^ (2 : ℕ)) = quad a b r := by
  simp only [quad, pow_two, mul_add, ← termX, ← termNil, termMul, mul_one]
  rfl

private lemma cubicExpand (a b w : V n) (r : R) :
    (C r * X w) * (X a ^ (2 : ℕ) + X a * X b + X b ^ (2 : ℕ)) = cubic a b w r := by
  rw [mul_right_comm, quadExpand]
  simp only [quad, cubic, add_mul, ← termX, termMul, mul_one]
  rfl

private lemma qExpand (v : V n) (r : R) :
    C r * X v ^ (3 : ℕ) = term [v,v,v] r := by
  simp only [pow_succ, pow_zero, one_mul, ← termX, ← termNil, mul_one, termMul]
  rfl

private noncomputable def quadPoly (adj : V n → V n → Bool) (c : V n → V n → R) :
    MvPolynomial (V n) R := edgeSum adj fun a b => quad a b (c a b)

private noncomputable def originalPoly (two : Bool) (adj : V n → V n → Bool)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R) :
    MvPolynomial (V n) R :=
  (edgeSum adj fun a b =>
    (C (c a b) + ∑ w, C (d a b w) * X w) *
    (if two then X a ^ (2 : ℕ) + X a * X b + X b ^ (2 : ℕ) - 1
     else X a ^ (2 : ℕ) + X a * X b + X b ^ (2 : ℕ))) +
  ∑ v, C (q v) * (if two then X v ^ (3 : ℕ) - X v else X v ^ (3 : ℕ) - 1)

private lemma coeffEdgeSum (adj : V n → V n → Bool) (f : V n → V n → MvPolynomial (V n) R)
    (s : (V n) →₀ ℕ) :
    (edgeSum adj f).coeff s = edgeSum adj (fun a b => (f a b).coeff s) := by
  unfold edgeSum
  simp only [coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : EdgeOK adj a b <;> simp [h]

private lemma quadraticsOnly (adj : V n → V n → Bool)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R)
    (two : Bool) (u v : V n) :
    (originalPoly two adj c d q).coeff (vars [u,v]) =
      (quadPoly adj c).coeff (vars [u,v]) := by
  cases two <;>
    simp [originalPoly, mul_sub, add_mul, Finset.sum_mul, quadExpand, cubicExpand, qExpand] <;>
    simp [quadPoly, coeffEdgeSum, ← termX, cubic, termCoeffOtherDegree, varsNonzero]

private lemma memTwo {a b x : V n} :
    x ∈ ([a,b] : Multiset (V n)) ↔ x = a ∨ x = b := by simp

private lemma orderedPairMatch {a b u v : V n}
    (hab : a.val < b.val) (huv : u.val < v.val) :
    ([a,b] : Multiset (V n)) = ([u,v] : Multiset (V n)) ↔ a = u ∧ b = v := by
  constructor
  · intro he
    have ha : a = u ∨ a = v := memTwo.mp (he ▸ memTwo.mpr (Or.inl rfl))
    have hb : b = u ∨ b = v := memTwo.mp (he ▸ memTwo.mpr (Or.inr rfl))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact ⟨rfl,rfl⟩ | omega
  · rintro ⟨rfl,rfl⟩
    rfl

private lemma samePairNotOrdered {a u v : V n} (huv : u.val < v.val) :
    ([a,a] : Multiset (V n)) ≠ ([u,v] : Multiset (V n)) := by
  intro he
  have ha : u = a ∨ u = a := memTwo.mp (he.symm ▸ memTwo.mpr (Or.inl rfl))
  have hb : v = a ∨ v = a := memTwo.mp (he.symm ▸ memTwo.mpr (Or.inr rfl))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

private lemma quadCoeffOrdered (adj : V n → V n → Bool) (c : V n → V n → R)
    {u v : V n} (he : EdgeOK adj u v) :
    (quadPoly adj c).coeff (vars [u,v]) = c u v := by
  rw [quadPoly, coeffEdgeSum, edgeSum]
  calc
    _ = ∑ a : V n, ∑ b : V n, if a = u ∧ b = v then c a b else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : EdgeOK adj a b
      · simp [h, quad, termCoeff, samePairNotOrdered he.1, orderedPairMatch h.1 he.1]
      · have hn : ¬ (a = u ∧ b = v) := by
          rintro ⟨rfl,rfl⟩
          exact h he
        simp [h, hn]
    _ = c u v := by simp [ite_and, Finset.sum_ite_eq']

private lemma extractC (two : Bool) (adj : V n → V n → Bool)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R) (lam : R)
    (h : originalPoly two adj c d q = C lam) :
    ∀ a b, EdgeOK adj a b → c a b = 0 := by
  intro a b hab
  have h0 := congrArg (fun p : MvPolynomial (V n) R => p.coeff (vars [a,b])) h
  rw [quadraticsOnly, quadCoeffOrdered adj c hab, constVanish _ _ (by simp)] at h0
  exact h0

end PEqualNP.Outside.L_lib_7395

open PEqualNP.Outside.L_lib_7395 in
theorem PEqualNP.Outside.L_lib_7395 : ∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  ∀ (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R),
    let X (v : Fin n) : MvPolynomial (Fin n) R := MvPolynomial.X v
    let C (r : R) : MvPolynomial (Fin n) R := MvPolynomial.C r
    let F1 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - (1 : MvPolynomial (Fin n) R)))
    let F2 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ) - (1 : MvPolynomial (Fin n) R))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - X v))
    (F1 = C lam →
      ∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) ∧
    (F2 = C lam →
      ∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) := by
  intro R inst n adj _ _ c d q lam
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h u v huv ha
    exact extractC false adj c d q lam h u v ⟨huv,ha⟩
  · intro h u v huv ha
    exact extractC true adj c d q lam h u v ⟨huv,ha⟩

