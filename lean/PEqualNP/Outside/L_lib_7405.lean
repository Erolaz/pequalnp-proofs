import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7405_aux

def sign (x : Bool) : ℚ := if x then 1 else -1

theorem sign_not (x : Bool) : sign (!x) = -(sign x) := by
  cases x <;> simp [sign]

theorem sign_sq (x : Bool) : sign x * sign x = 1 := by
  cases x <;> simp [sign]

def flipFunc {m : ℕ} (e : Fin m) (s : Fin m → Bool) : Fin m → Bool :=
  Function.update s e (!(s e))

theorem flipFuncTwice {m : ℕ} (e : Fin m) (s : Fin m → Bool) :
    flipFunc e (flipFunc e s) = s := by
  funext j
  by_cases h : j = e
  · subst j
    simp [flipFunc]
  · simp [flipFunc,Function.update_of_ne h]

def flipAt {m : ℕ} (e : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) :=
  ⟨flipFunc e, flipFunc e, flipFuncTwice e, flipFuncTwice e⟩

theorem sumCoordinate {m : ℕ} (e f : Fin m) :
    (∑ s : Fin m → Bool, sign (s e) * sign (s f)) = if e = f then (2 : ℚ)^m else 0 := by
  by_cases h : e = f
  · subst f
    simp [sign_sq, Fintype.card_fun]
  · have hn : ∀ s : Fin m → Bool,
        sign ((flipAt e) s e) * sign ((flipAt e) s f) = -(sign (s e) * sign (s f)) := by
      intro s
      have hf : f ≠ e := fun q => h q.symm
      change sign (flipFunc e s e) * sign (flipFunc e s f) = _
      simp [flipFunc,Function.update_of_ne hf,sign_not]
    have he := Equiv.sum_comp (flipAt e) (fun s => sign (s e) * sign (s f))
    change (∑ s : Fin m → Bool, sign ((flipAt e) s e) * sign ((flipAt e) s f)) =
      (∑ s : Fin m → Bool, sign (s e) * sign (s f)) at he
    simp only [hn, Finset.sum_neg_distrib] at he
    rw [if_neg h]
    linarith

theorem sumSquares {m : ℕ} (z : Fin m → ℚ) :
    (∑ s : Fin m → Bool, (∑ e : Fin m, z e * sign (s e))^2) =
      (2 : ℚ)^m * ∑ e : Fin m, z e * z e := by
  calc
    _ = ∑ s : Fin m → Bool, ∑ e : Fin m, ∑ f : Fin m,
        (z e * z f) * (sign (s e) * sign (s f)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ = ∑ e : Fin m, ∑ f : Fin m, ∑ s : Fin m → Bool,
        (z e * z f) * (sign (s e) * sign (s f)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = ∑ e : Fin m, (z e * z e) * (2 : ℚ)^m := by
      apply Finset.sum_congr rfl
      intro e _
      simp_rw [← Finset.mul_sum, sumCoordinate, mul_ite, mul_zero]
      simp
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

def normSum {m k : ℕ} (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ) : ℚ :=
  ∑ i : Fin k, α i * (∑ e : Fin m, (Z i e : ℚ) * (Z i e : ℚ))

def gram {m k : ℕ} (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of (fun e f => ∑ i : Fin k, α i * (Z i e : ℚ) * (Z i f : ℚ))

theorem traceEq {m k : ℕ} (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ) :
    (∑ e : Fin m, gram α Z e e) = normSum α Z := by
  unfold normSum
  change (∑ e : Fin m, ∑ i : Fin k, α i * (Z i e : ℚ) * (Z i e : ℚ)) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun e _ => mul_assoc _ _ _)

theorem weightedFloor {m k : ℕ} {α : Fin k → ℚ} {Z : Fin k → Fin m → ℤ}
    (hα : ∀ i, 0 ≤ α i) (hZ : ∀ i, (9 : ℤ) ≤ ∑ e : Fin m, Z i e * Z i e) :
    9 * (∑ i, α i) ≤ normSum α Z := by
  unfold normSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm (9:ℚ)]
  apply mul_le_mul_of_nonneg_left _ (hα i)
  exact_mod_cast hZ i

theorem traceRayleigh {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (L : ℚ)
    (h : ∀ x : Fin m → ℚ,
      (∑ e : Fin m, ∑ f : Fin m, x e * M e f * x f) ≤ L*(∑ e : Fin m, x e * x e)) :
    (∑ e : Fin m, M e e) ≤ (m : ℚ)*L := by
  have diag (j : Fin m) : M j j ≤ L := by
    have hh := h (fun e => if e = j then 1 else 0)
    simpa [ite_mul,mul_ite,Finset.sum_ite_eq'] using hh
  calc
    _ ≤ ∑ _ : Fin m, L := Finset.sum_le_sum (fun e _ => diag e)
    _ = _ := by simp [nsmul_eq_mul]

def score {m k : ℕ} (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ) (s : Fin m → Bool) : ℚ :=
  ∑ i : Fin k, α i * (∑ e : Fin m, (Z i e : ℚ) * sign (s e))^2

theorem scoreSum {m k : ℕ} (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ) :
    (∑ s : Fin m → Bool, score α Z s) = (2 : ℚ)^m * normSum α Z := by
  unfold score normSum
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, sumSquares]
  ring

theorem existsScore {m : ℕ} (f : (Fin m → Bool) → ℚ) (B : ℚ)
    (h : (2 : ℚ)^m * B ≤ ∑ s : Fin m → Bool, f s) :
    ∃ s, B ≤ f s := by
  by_contra! hnone
  have ht := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m → Bool)))
    Finset.univ_nonempty (fun s _ => hnone s)
  have he : (∑ _ : Fin m → Bool, B) = (2 : ℚ)^m * B := by
    simp [Fintype.card_fun, nsmul_eq_mul]
  rw [he] at ht
  exact (not_lt_of_ge h) ht

end PEqualNP.Outside.L_lib_7405_aux

open PEqualNP.Outside.L_lib_7405_aux in
theorem PEqualNP.Outside.L_lib_7405 : (∀ (m k : ℕ) (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ),
  (∀ i : Fin k, (0 : ℚ) ≤ α i) →
  (∀ i : Fin k, (9 : ℤ) ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => Z i e * Z i e)) →
  let sumA : ℚ := (Finset.univ : Finset (Fin k)).sum (fun i : Fin k => α i)
  let M : Matrix (Fin m) (Fin m) ℚ :=
    Matrix.of (fun e f : Fin m =>
      (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
        α i * (Z i e : ℚ) * (Z i f : ℚ)))
  let sign (b : Bool) : ℚ := if b then (1 : ℚ) else (-1 : ℚ)
  (9 : ℚ) * sumA ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => M e e) ∧
  (∀ (L : ℚ),
    (∀ x : Fin m → ℚ,
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
        (Finset.univ : Finset (Fin m)).sum (fun f : Fin m => x e * M e f * x f)) ≤
      L * (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => x e * x e)) →
    (9 : ℚ) * sumA ≤ (m : ℚ) * L) ∧
  ((2 : ℚ) ^ m * ((9 : ℚ) * sumA) ≤
    (Finset.univ : Finset (Fin m → Bool)).sum (fun s : Fin m → Bool =>
      (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
        α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ)))) ∧
  (∃ s : Fin m → Bool,
    (9 : ℚ) * sumA ≤
      (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
        α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ)))) := by
  intro m k α Z hα hZ
  change 9 * (∑ i, α i) ≤ (∑ e, gram α Z e e) ∧ _ ∧
    ((2:ℚ)^m * (9 * (∑ i, α i)) ≤ ∑ s, score α Z s) ∧
    ∃ s, 9 * (∑ i, α i) ≤ score α Z s
  have hFloor := weightedFloor hα hZ
  have ht : 9 * (∑ i, α i) ≤ ∑ e, gram α Z e e := by
    rw [traceEq]
    exact hFloor
  have hs : (2:ℚ)^m * (9 * (∑ i, α i)) ≤ ∑ s, score α Z s := by
    rw [scoreSum]
    exact mul_le_mul_of_nonneg_left hFloor (by positivity)
  exact ⟨ht, fun L h => ht.trans (traceRayleigh (gram α Z) L h), hs, existsScore _ _ hs⟩
