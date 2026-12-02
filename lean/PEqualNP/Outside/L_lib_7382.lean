import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7382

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

private lemma coeffAdd (p q : MvPolynomial (V n) R) (m : (V n) →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  simp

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

private noncomputable def cubicPoly (adj : V n → V n → Bool)
    (d : V n → V n → V n → R) (q : V n → R) : MvPolynomial (V n) R :=
  (edgeSum adj fun a b => ∑ w, cubic a b w (d a b w)) + ∑ v, term [v,v,v] (q v)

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

private lemma cubicsOnly (adj : V n → V n → Bool)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R)
    (two : Bool) (u v w : V n) :
    (originalPoly two adj c d q).coeff (vars [u,v,w]) =
      (cubicPoly adj d q).coeff (vars [u,v,w]) := by
  cases two <;>
    simp [originalPoly, mul_sub, add_mul, Finset.sum_mul, quadExpand, cubicExpand, qExpand] <;>
    simp [cubicPoly, coeffEdgeSum, ← termX, quad, termCoeffOtherDegree, varsNonzero]

private lemma memTwo {a b x : V n} :
    x ∈ ([a,b] : Multiset (V n)) ↔ x = a ∨ x = b := by simp

private lemma memThree {a b c x : V n} :
    x ∈ ([a,b,c] : Multiset (V n)) ↔ x = a ∨ x = b ∨ x = c := by simp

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

private lemma pairReorder {a b u v : V n} :
    ([a,b] : Multiset (V n)) = ([u,v] : Multiset (V n)) ↔
      (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  constructor
  · intro h
    have ha : a = u ∨ a = v := memTwo.mp (h ▸ memTwo.mpr (Or.inl rfl))
    rcases ha with rfl | rfl
    · left
      exact ⟨rfl, by simpa [Multiset.cons_inj_right] using h⟩
    · right
      rw [show ([u,a] : Multiset (V n)) = ([a,u] : Multiset (V n)) from Multiset.cons_swap u a (0 : Multiset (V n))] at h
      exact ⟨rfl, by simpa [Multiset.cons_inj_right] using h⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact Multiset.cons_swap a b (0 : Multiset (V n))

private lemma tripleReorder {a b c u v w : V n} :
    ([a,b,c] : Multiset (V n)) = ([u,v,w] : Multiset (V n)) ↔
      (a = u ∧ ((b = v ∧ c = w) ∨ (b = w ∧ c = v))) ∨
      (a = v ∧ ((b = u ∧ c = w) ∨ (b = w ∧ c = u))) ∨
      (a = w ∧ ((b = u ∧ c = v) ∨ (b = v ∧ c = u))) := by
  constructor
  · intro h
    have ha : a = u ∨ a = v ∨ a = w := memThree.mp (h ▸ memThree.mpr (Or.inl rfl))
    rcases ha with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, pairReorder.mp ((Multiset.cons_inj_right _).mp h)⟩
    · rw [show ([u,a,w] : Multiset (V n)) = ([a,u,w] : Multiset (V n)) from
        Multiset.cons_swap u a ({w} : Multiset (V n))] at h
      exact Or.inr (Or.inl ⟨rfl, pairReorder.mp ((Multiset.cons_inj_right _).mp h)⟩)
    · rw [show ([u,v,a] : Multiset (V n)) = ([a,u,v] : Multiset (V n)) from
        calc
          _ = ([u,a,v] : Multiset (V n)) := congrArg (u ::ₘ ·) (Multiset.cons_swap v a (0 : Multiset (V n)))
          _ = _ := Multiset.cons_swap u a ({v} : Multiset (V n))] at h
      exact Or.inr (Or.inr ⟨rfl, pairReorder.mp ((Multiset.cons_inj_right _).mp h)⟩)
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact (Multiset.cons_inj_right _).mpr (pairReorder.mpr h)
    · rw [show ([u,a,w] : Multiset (V n)) = ([a,u,w] : Multiset (V n)) from Multiset.cons_swap u a ({w} : Multiset (V n))]
      exact (Multiset.cons_inj_right _).mpr (pairReorder.mpr h)
    · rw [show ([u,v,a] : Multiset (V n)) = ([a,u,v] : Multiset (V n)) from
        calc
          _ = ([u,a,v] : Multiset (V n)) := congrArg (u ::ₘ ·) (Multiset.cons_swap v a (0 : Multiset (V n)))
          _ = _ := Multiset.cons_swap u a ({v} : Multiset (V n))]
      exact (Multiset.cons_inj_right _).mpr (pairReorder.mpr h)

private lemma squareFreeRepeat {a t u v w : V n} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) : ([a,a,t] : Multiset (V n)) ≠ ([u,v,w] : Multiset (V n)) := by
  intro h
  rcases tripleReorder.mp h with ⟨rfl,⟨he,_⟩ | ⟨he,_⟩⟩ |
    ⟨rfl,⟨he,_⟩ | ⟨he,_⟩⟩ | ⟨rfl,⟨he,_⟩ | ⟨he,_⟩⟩
  all_goals first | exact huv he | exact huw he | exact hvw he |
    exact huv he.symm | exact huw he.symm | exact hvw he.symm

private lemma squareMixedRepeat {a t v w : V n} (hvw : v ≠ w) :
    ([a,a,t] : Multiset (V n)) = ([v,v,w] : Multiset (V n)) ↔ a = v ∧ t = w := by
  rw [tripleReorder]
  constructor
  · rintro (⟨he,⟨_,ht⟩ | ⟨hw,_⟩⟩ | ⟨he,⟨_,ht⟩ | ⟨hw,_⟩⟩ |
      ⟨hw,⟨he,_⟩ | ⟨he,_⟩⟩)
    all_goals first | exact ⟨he,ht⟩ | exact False.elim (hvw (he.symm.trans hw))
  · rintro ⟨rfl,rfl⟩
    exact Or.inl ⟨rfl, Or.inl ⟨rfl,rfl⟩⟩

private lemma cubeRepeat {a t v : V n} :
    ([a,a,t] : Multiset (V n)) = ([v,v,v] : Multiset (V n)) ↔ a = v ∧ t = v := by
  rw [tripleReorder]
  simp

private lemma crossNoMixed {adj : V n → V n → Bool}
    (sym : ∀ a b, adj a b = adj b a)
    {a b t v w : V n} (e : EdgeOK adj a b) (hvw : adj v w = false) :
    ([a,b,t] : Multiset (V n)) ≠ ([v,v,w] : Multiset (V n)) := by
  intro h
  rcases tripleReorder.mp h with ⟨rfl,⟨rfl,_⟩ | ⟨rfl,_⟩⟩ |
    ⟨rfl,⟨rfl,_⟩ | ⟨rfl,_⟩⟩ | ⟨rfl,⟨rfl,_⟩ | ⟨rfl,_⟩⟩
  all_goals first | exact (Nat.lt_irrefl _ e.1) |
      exact Bool.false_ne_true (hvw.symm.trans e.2) |
      exact Bool.false_ne_true (hvw.symm.trans ((sym _ _).trans e.2))

private lemma coeffCubicEdge (adj : V n → V n → Bool)
    (d : V n → V n → V n → R) (q : V n → R) (u v w : V n) :
    (cubicPoly adj d q).coeff (vars [u,v,w]) =
      (edgeSum adj fun a b => ∑ t, (cubic a b t (d a b t)).coeff (vars [u,v,w])) +
        ∑ t, (term [t,t,t] (q t)).coeff (vars [u,v,w]) := by
  simp [cubicPoly, coeffEdgeSum]

private lemma squareFreeCross {adj : V n → V n → Bool}
    (sym : ∀ a b, adj a b = adj b a)
    {a b t u v w : V n} (e : EdgeOK adj a b) (huv : u.val < v.val)
    (huw : adj u w = false) (hvw : adj v w = false) :
    ([a,b,t] : Multiset (V n)) = ([u,v,w] : Multiset (V n)) ↔ a = u ∧ b = v ∧ t = w := by
  constructor
  · intro h
    rcases tripleReorder.mp h with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
      ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    all_goals first | exact ⟨rfl,rfl,rfl⟩ |
      exact False.elim (Nat.lt_asymm huv e.1) |
      exact False.elim (Bool.false_ne_true (huw.symm.trans e.2)) |
      exact False.elim (Bool.false_ne_true (hvw.symm.trans e.2)) |
      exact False.elim (Bool.false_ne_true (huw.symm.trans ((sym _ _).trans e.2))) |
      exact False.elim (Bool.false_ne_true (hvw.symm.trans ((sym _ _).trans e.2)))
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private lemma extractSquareFree (adj : V n → V n → Bool)
    (sym : ∀ a b, adj a b = adj b a)
    (d : V n → V n → V n → R) (q : V n → R)
    {u v w : V n} (e : EdgeOK adj u v) (hwu : w ≠ u) (hwv : w ≠ v)
    (huw : adj u w = false) (hvw : adj v w = false) :
    (cubicPoly adj d q).coeff (vars [u,v,w]) = d u v w := by
  have huv : u ≠ v := fun h => (Nat.ne_of_lt e.1) (congrArg Fin.val h)
  rw [coeffCubicEdge]
  simp only [termCoeff, squareFreeRepeat huv hwu.symm hwv.symm, ite_false,
    Finset.sum_const_zero, add_zero]
  unfold edgeSum
  calc
    _ = ∑ a, ∑ b, ∑ t, if a = u ∧ b = v ∧ t = w then d a b t else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : EdgeOK adj a b
      · simp [h, cubic, termCoeff, squareFreeRepeat huv hwu.symm hwv.symm,
          squareFreeCross sym h e.1 huw hvw]
      · have hn : ∀ t, ¬ (a = u ∧ b = v ∧ t = w) := by
          rintro t ⟨rfl,rfl,_⟩
          exact h e
        simp [h, hn]
    _ = _ := by simp [ite_and, Finset.sum_ite_eq']

private noncomputable def incident (adj : V n → V n → Bool) (f : V n → V n → R)
    (v : V n) : R :=
  ∑ a, if EdgeOK adj a v then f a v else if EdgeOK adj v a then f v a else 0

private lemma edgeSumIncident (adj : V n → V n → Bool)
    (f : V n → V n → R) (v : V n) :
    edgeSum adj (fun a b => (if a = v then f a b else 0) + (if b = v then f a b else 0)) =
      incident adj f v := by
  unfold edgeSum incident
  calc
    _ = ∑ a, ∑ b, ((if a = v ∧ EdgeOK adj a b then f a b else 0) +
        (if b = v ∧ EdgeOK adj a b then f a b else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : EdgeOK adj a b <;> simp [h]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_comm (f := fun a b => if a = v then if EdgeOK adj a b then f a b else 0 else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : EdgeOK adj a v
      · have h' : ¬ EdgeOK adj v a := fun e => Nat.lt_asymm h.1 e.1
        simp [h,h']
      · simp [h]

private lemma extractMixedNonedge (adj : V n → V n → Bool)
    (sym : ∀ a b, adj a b = adj b a)
    (d : V n → V n → V n → R) (q : V n → R)
    {v w : V n} (hv : v ≠ w) (h : adj v w = false) :
    (cubicPoly adj d q).coeff (vars [v,v,w]) =
      incident adj (fun a b => d a b w) v := by
  rw [coeffCubicEdge]
  have hcube : ∀ t : V n, ¬ (t = v ∧ t = w) := by
    rintro t ⟨rfl,ht⟩
    exact hv ht
  simp only [termCoeff, squareMixedRepeat hv, hcube, ite_false, Finset.sum_const_zero, add_zero]
  rw [← edgeSumIncident]
  unfold edgeSum
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases e : EdgeOK adj a b
  · simp [e, cubic, termCoeff, squareMixedRepeat hv, crossNoMixed sym e h, ite_and,
      Finset.sum_add_distrib, Finset.sum_ite_eq']
  · simp [e]

private lemma cubicCoeffVanish (two : Bool) (adj : V n → V n → Bool)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R) (lam : R)
    (h : originalPoly two adj c d q = C lam) (u v w : V n) :
    (cubicPoly adj d q).coeff (vars [u,v,w]) = 0 := by
  have hc := congrArg (fun p : MvPolynomial (V n) R => p.coeff (vars [u,v,w])) h
  rw [cubicsOnly, constVanish _ _ (by simp)] at hc
  exact hc

private lemma extractOffEnds (two : Bool) (adj : V n → V n → Bool)
    (sym : ∀ a b, adj a b = adj b a)
    (tri : ∀ a b c, adj a b = true → adj b c = true → adj a c = false)
    (no4 : ∀ a b₁ b₂ c, a ≠ c → adj a b₁ = true → adj b₁ c = true →
      adj a b₂ = true → adj b₂ c = true → b₁ = b₂)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R) (lam : R)
    (h : originalPoly two adj c d q = C lam) :
    ∀ u v w, EdgeOK adj u v → w ≠ u → w ≠ v → d u v w = 0 := by
  have vanish := cubicCoeffVanish two adj c d q lam h
  -- A squarefree monomial isolates the coefficient when neither endpoint neighbors w.
  have far : ∀ {u v w}, EdgeOK adj u v → w ≠ u → w ≠ v →
      adj u w = false → adj v w = false → d u v w = 0 := by
    intro u v w e hwu hwv huw hvw
    rw [← extractSquareFree adj sym d q e hwu hwv huw hvw]
    exact vanish u v w
  -- The mixed coefficient sums over neighbors of v. Only z can also neighbor w.
  have near (v z w : V n) (hv : v ≠ w) (hzw : adj z w = true)
      (hvz : adj v z = true) (hvw : adj v w = false) :
      (if EdgeOK adj z v then d z v w else if EdgeOK adj v z then d v z w else 0) = 0 := by
    have hm := vanish v v w
    rw [extractMixedNonedge adj sym d q hv hvw, incident] at hm
    have hz : (∑ a, if EdgeOK adj a v then d a v w else if EdgeOK adj v a then d v a w else 0) =
        if EdgeOK adj z v then d z v w else if EdgeOK adj v z then d v z w else 0 := by
      rw [Finset.sum_eq_single z]
      · intro a _ ha
        have hn (hav : adj v a = true) : adj a w = false := by
          cases he : adj a w
          · rfl
          · exact False.elim (ha (no4 v z a w hv hvz hzw hav he).symm)
        by_cases e : EdgeOK adj a v
        · rw [ite_eq_left e]
          have hav : adj v a = true := (sym v a).trans e.2
          have haw : a ≠ w := by
            intro eq
            exact Bool.false_ne_true (hvw.symm.trans (eq ▸ hav))
          exact far e haw.symm hv.symm (hn hav) hvw
        · rw [ite_eq_right e]
          by_cases e' : EdgeOK adj v a
          · rw [ite_eq_left e']
            have haw : a ≠ w := by
              intro eq
              exact Bool.false_ne_true (hvw.symm.trans (eq ▸ e'.2))
            exact far e' hv.symm haw.symm hvw (hn e'.2)
          · simp [e']
      · simp
    rw [hz] at hm
    exact hm
  intro u v w e hwu hwv
  by_cases huw : adj u w = true
  · have evu : adj v u = true := (sym v u).trans e.2
    have hvw := tri v u w evu huw
    simpa [e] using near v u w hwv.symm huw evu hvw
  · have huw' : adj u w = false := Bool.eq_false_of_not_eq_true huw
    by_cases hvw : adj v w = true
    · have hnot : ¬ EdgeOK adj v u := fun h => Nat.lt_asymm e.1 h.1
      simpa [e,hnot] using near u v w hwu.symm hvw e.2 huw'
    · exact far e hwu hwv huw' (Bool.eq_false_of_not_eq_true hvw)

private lemma mixedCrossRepeat {a b u v : V n} (huv : u ≠ v) :
    ([a,b,a] : Multiset (V n)) = ([u,u,v] : Multiset (V n)) ↔ a = u ∧ b = v := by
  rw [show ([a,b,a] : Multiset (V n)) = ([a,a,b] : Multiset (V n)) from
    congrArg (a ::ₘ ·) (Multiset.cons_swap b a (0 : Multiset (V n)))]
  exact squareMixedRepeat huv

private lemma mixedCrossTail {a b u v : V n} (huv : u ≠ v) :
    ([a,b,b] : Multiset (V n)) = ([u,u,v] : Multiset (V n)) ↔ b = u ∧ a = v := by
  rw [show ([a,b,b] : Multiset (V n)) = ([b,b,a] : Multiset (V n)) from
    calc
      _ = ([b,a,b] : Multiset (V n)) := Multiset.cons_swap a b ({b} : Multiset (V n))
      _ = _ := congrArg (b ::ₘ ·) (Multiset.cons_swap a b (0 : Multiset (V n)))]
  exact squareMixedRepeat huv

private lemma vertexCubeCross {a b t v : V n} (hab : a ≠ b) :
    ([a,b,t] : Multiset (V n)) ≠ ([v,v,v] : Multiset (V n)) := by
  intro hc
  rw [tripleReorder] at hc
  have hc' : a = v ∧ b = v ∧ t = v := by simpa using hc
  exact hab (hc'.1.trans hc'.2.1.symm)

private lemma sumOnlyEnds (f : V n → R) {a b : V n} (hab : a ≠ b)
    (h : ∀ t, t ≠ a → t ≠ b → f t = 0) : (∑ t, f t) = f a + f b := by
  calc
    _ = ∑ t, ((if t = a then f a else 0) + (if t = b then f b else 0)) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases hta : t = a
      · subst t
        simp [hab]
      · by_cases htb : t = b
        · subst t
          simp [hab.symm]
        · simp [hta, htb, h t hta htb]
    _ = _ := by simp [Finset.sum_add_distrib]

private lemma endpointCoeff (adj : V n → V n → Bool)
    (d : V n → V n → V n → R) (q : V n → R)
    (off : ∀ a b t, EdgeOK adj a b → t ≠ a → t ≠ b → d a b t = 0)
    {u v : V n} (e : EdgeOK adj u v) :
    (cubicPoly adj d q).coeff (vars [u,u,v]) = d u v u + d u v v := by
  have huv : u ≠ v := fun h => (Nat.ne_of_lt e.1) (congrArg Fin.val h)
  rw [coeffCubicEdge]
  have hcube : ∀ t : V n, ¬ (t = u ∧ t = v) := by
    rintro t ⟨rfl,ht⟩
    exact huv ht
  simp only [termCoeff, squareMixedRepeat huv, hcube, ite_false, Finset.sum_const_zero, add_zero]
  unfold edgeSum
  calc
    _ = ∑ a, ∑ b, if a = u ∧ b = v then d a b a + d a b b else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases he : EdgeOK adj a b
      · have hab : a ≠ b := fun h => (Nat.ne_of_lt he.1) (congrArg Fin.val h)
        have hrev : ¬ (b = u ∧ a = v) := by
          rintro ⟨rfl,rfl⟩
          exact Nat.lt_asymm e.1 he.1
        simp only [ite_eq_left he]
        rw [sumOnlyEnds _ hab]
        · simp only [cubic, coeffAdd, termCoeff, squareMixedRepeat huv,
            mixedCrossRepeat huv, mixedCrossTail huv, hcube, hrev, ite_false, zero_add, add_zero]
          split_ifs <;> simp
        · intro t hta htb
          simp [off a b t he hta htb, cubic, term]
      · have hn : ¬ (a = u ∧ b = v) := by
          rintro ⟨rfl,rfl⟩
          exact he e
        simp [he, hn]
    _ = _ := by simp [ite_and, Finset.sum_ite_eq']

private lemma vertexCubeCoeff (adj : V n → V n → Bool)
    (d : V n → V n → V n → R) (q : V n → R) (v : V n) :
    (cubicPoly adj d q).coeff (vars [v,v,v]) =
      incident adj (fun a b => d a b v) v + q v := by
  rw [coeffCubicEdge]
  simp only [termCoeff, cubeRepeat, and_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← edgeSumIncident]
  congr 1
  unfold edgeSum
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases e : EdgeOK adj a b
  · have hab : a ≠ b := fun h => (Nat.ne_of_lt e.1) (congrArg Fin.val h)
    simp only [e, ite_eq_left, cubic, coeffAdd, termCoeff, cubeRepeat,
      vertexCubeCross hab, ite_false, add_zero, ite_and, Finset.sum_add_distrib]
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb]
  · simp [e]

private lemma evalF1 (adj : V n → V n → Bool)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R) :
    eval (fun _ => 0) (originalPoly false adj c d q) = -(∑ v, q v) := by
  simp only [originalPoly, Bool.false_eq_true, ite_false, map_add, map_sum,
    map_mul, map_pow, map_sub, map_one, eval_C, eval_X, zero_pow (by decide : (3 : ℕ) ≠ 0),
    edgeSum, zero_sub, mul_neg_one, Finset.sum_neg_distrib]
  suffices (∑ a, ∑ b, eval (fun _ : V n => (0 : R))
      (if EdgeOK adj a b then (C (c a b) + ∑ w, C (d a b w) * X w) *
        (X a ^ 2 + X a * X b + X b ^ 2) else 0)) = 0 by rw [this, zero_add]
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    by_cases e : EdgeOK adj a b <;> simp [e]

private lemma evalF2 (adj : V n → V n → Bool)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R) :
    eval (fun _ => 0) (originalPoly true adj c d q) = -(edgeSum adj c) := by
  simp only [originalPoly, ite_true, map_add, map_sum, map_mul, map_pow, map_sub,
    eval_C, eval_X, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
    sub_self, edgeSum]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases e : EdgeOK adj a b <;> simp [e]

private lemma edgeSumVanish (adj : V n → V n → Bool) (c : V n → V n → R)
    (hc : ∀ a b, EdgeOK adj a b → c a b = 0) : edgeSum adj c = 0 := by
  unfold edgeSum
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    by_cases h : EdgeOK adj a b <;> simp [h, hc]

private lemma noConstant₂ (adj : V n → V n → Bool)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R)
    (lam : R) (h : originalPoly true adj c d q = C lam) :
    lam = 0 ∧ ∀ u v, EdgeOK adj u v → c u v = 0 := by
  have hc := extractC true adj c d q lam h
  have h0 := congrArg (eval (fun _ => 0)) h
  rw [evalF2, edgeSumVanish adj c hc, neg_zero, eval_C] at h0
  exact ⟨h0.symm,hc⟩

private lemma sumIncident (adj : V n → V n → Bool) (d : V n → V n → V n → R) :
    (∑ v, incident adj (fun a b => d a b v) v) =
      edgeSum adj (fun a b => d a b a + d a b b) := by
  unfold incident edgeSum
  calc
    _ = ∑ v, ∑ u, ((if EdgeOK adj u v then d u v v else 0) +
        (if EdgeOK adj v u then d v u v else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      by_cases huv : EdgeOK adj u v
      · have hvu : ¬ EdgeOK adj v u := by
          intro hvu
          exact Nat.lt_asymm huv.1 hvu.1
        simp [huv, hvu]
      · simp [huv]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun v u => if EdgeOK adj u v then d u v v else 0), add_comm]
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : EdgeOK adj u v <;> simp [h]

private lemma noConstant₁ (adj : V n → V n → Bool)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R)
    (lam : R) (h : originalPoly false adj c d q = C lam)
    (he : ∀ a b, EdgeOK adj a b → d a b a + d a b b = 0)
    (hv : ∀ v, q v + incident adj (fun a b => d a b v) v = 0) : lam = 0 := by
  have hb : (∑ v, (q v + incident adj (fun a b => d a b v) v)) = 0 :=
    Finset.sum_eq_zero fun v _ => hv v
  rw [Finset.sum_add_distrib, sumIncident, edgeSumVanish adj _ he, add_zero] at hb
  have h0 := congrArg (eval (fun _ => 0)) h
  rw [evalF1, hb, neg_zero, eval_C] at h0
  exact h0.symm

private lemma consequences (two : Bool) (adj : V n → V n → Bool)
    (sym : ∀ a b, adj a b = adj b a)
    (tri : ∀ a b c, adj a b = true → adj b c = true → adj a c = false)
    (no4 : ∀ a b₁ b₂ c, a ≠ c → adj a b₁ = true → adj b₁ c = true →
      adj a b₂ = true → adj b₂ c = true → b₁ = b₂)
    (c : V n → V n → R) (d : V n → V n → V n → R) (q : V n → R) (lam : R) :
    (originalPoly two adj c d q = C lam →
      lam = 0 ∧
      (∀ a b, a.val < b.val → adj a b = true → c a b = 0) ∧
      (∀ a b t, a.val < b.val → adj a b = true → t ≠ a → t ≠ b → d a b t = 0) ∧
      (∀ a b, a.val < b.val → adj a b = true → d a b a + d a b b = 0) ∧
      (∀ v, q v + incident adj (fun a b => d a b v) v = 0)) ∧
    ((1 : R) ≠ 0 → originalPoly two adj c d q ≠ 1) := by
  have main (r : R) (h : originalPoly two adj c d q = C r) :
      r = 0 ∧
      (∀ a b, EdgeOK adj a b → c a b = 0) ∧
      (∀ a b t, EdgeOK adj a b → t ≠ a → t ≠ b → d a b t = 0) ∧
      (∀ a b, EdgeOK adj a b → d a b a + d a b b = 0) ∧
      (∀ v, q v + incident adj (fun a b => d a b v) v = 0) := by
    have hc := extractC two adj c d q r h
    have off := extractOffEnds two adj sym tri no4 c d q r h
    have vanish := cubicCoeffVanish two adj c d q r h
    have he (a b) (e : EdgeOK adj a b) : d a b a + d a b b = 0 := by
      rw [← endpointCoeff adj d q off e]
      exact vanish a a b
    have hv (v) : q v + incident adj (fun a b => d a b v) v = 0 := by
      rw [add_comm, ← vertexCubeCoeff adj d q v]
      exact vanish v v v
    refine ⟨?_,hc,off,he,hv⟩
    cases two
    · exact noConstant₁ adj c d q r h he hv
    · exact (noConstant₂ adj c d q r h).1
  constructor
  · intro h
    obtain ⟨hl,hc,ho,he,hv⟩ := main lam h
    exact ⟨hl, fun a b ha hb => hc a b ⟨ha,hb⟩,
      fun a b t ha hb => ho a b t ⟨ha,hb⟩, fun a b ha hb => he a b ⟨ha,hb⟩, hv⟩
  · intro h01 h
    exact h01 (main 1 (by simpa using h)).1

end PEqualNP.Outside.L_lib_7382

open PEqualNP.Outside.L_lib_7382 in
theorem PEqualNP.Outside.L_lib_7382 : (∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  ∀ (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R),
    let X (v : Fin n) : MvPolynomial (Fin n) R := MvPolynomial.X v
    let C (r : R) : MvPolynomial (Fin n) R := MvPolynomial.C r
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
    (F2 = C lam →
      lam = (0 : R) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R))) ∧
    ((1 : R) ≠ (0 : R) → F2 ≠ (1 : MvPolynomial (Fin n) R))) ∧
(∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  (∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false) →
  (∀ a b1 b2 c0 : Fin n, a ≠ c0 → adj a b1 = true → adj b1 c0 = true →
    adj a b2 = true → adj b2 c0 = true → b1 = b2) →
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
    ((F1 = C lam →
      lam = (0 : R) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) ∧
      (∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R)) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → d u v u + d u v v = (0 : R)) ∧
      (∀ v : Fin n, q v +
        (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          if u.val < v.val ∧ adj u v = true then d u v v
          else if v.val < u.val ∧ adj v u = true then d v u v
          else (0 : R)) = (0 : R))) ∧
     ((1 : R) ≠ (0 : R) → F1 ≠ (1 : MvPolynomial (Fin n) R))) ∧
    ((F2 = C lam →
      lam = (0 : R) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) ∧
      (∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R)) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → d u v u + d u v v = (0 : R)) ∧
      (∀ v : Fin n, q v +
        (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          if u.val < v.val ∧ adj u v = true then d u v v
          else if v.val < u.val ∧ adj v u = true then d v u v
          else (0 : R)) = (0 : R))) ∧
     ((1 : R) ≠ (0 : R) → F2 ≠ (1 : MvPolynomial (Fin n) R)))) := by
  constructor
  · intro R inst n adj _ _ c d q lam
    dsimp only
    constructor
    · intro h
      obtain ⟨hl,hc⟩ := noConstant₂ adj c d q lam h
      exact ⟨hl, fun a b ha hb => hc a b ⟨ha,hb⟩⟩
    · intro h01 h
      change originalPoly true adj c d q = 1 at h
      exact h01 (noConstant₂ adj c d q 1 (by simpa using h)).1
  · intro R inst n adj _ sym tri no4 c d q lam
    dsimp only
    exact ⟨consequences false adj sym tri no4 c d q lam,
      consequences true adj sym tri no4 c d q lam⟩
