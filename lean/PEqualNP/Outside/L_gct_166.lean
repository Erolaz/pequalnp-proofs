import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_166_aux

open MvPolynomial

theorem claim (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ)
    (hq : 1 ≤ q) (hc : ∀ j, constantCoeff (g j) = 1)
    (hs : ∑ j, g j = C (q : ℂ)) :
    ∃ s : Finset (MvPolynomial (Fin d) ℂ),
      Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧
      s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g)) := by
  classical
  let P := MvPolynomial (Fin d) ℂ
  let W : Submodule ℂ P := Submodule.span ℂ (Set.range g)
  let t (j : Fin q) : P := g j - 1
  let T : Submodule ℂ P := Submodule.span ℂ (Set.range t)
  let _ : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  let _ : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (Set.finite_range t)
  have hsum : ∑ j, g j ∈ W := W.sum_mem fun j _ => Submodule.subset_span ⟨j, rfl⟩
  rw [hs] at hsum
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h1 : (1 : P) ∈ W := by
    have hin := W.smul_mem (q : ℂ)⁻¹ hsum
    rwa [smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hq0, map_one] at hin
  have tle : T ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact W.sub_mem (Submodule.subset_span ⟨j, rfl⟩) h1
  have tz (p : P) (hp : p ∈ T) : constantCoeff p = 0 := by
    change p ∈ Submodule.span ℂ (Set.range t) at hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨j, rfl⟩ := hp
      simp [t, hc]
    | zero => simp
    | add p r _ _ hp hr => simp [hp, hr]
    | smul a p _ hp => rw [smul_eq_C_mul, map_mul, hp, mul_zero]
  have strict : T < W := by
    refine lt_of_le_of_ne tle ?_
    intro eq
    have hh := tz 1 (eq.symm ▸ h1)
    simp at hh
  let B := Module.finBasis ℂ T
  let s : Finset P := Finset.univ.image fun i => (B i : P)
  have sb (i : Fin (Module.finrank ℂ T)) : (B i : P) ∈ s :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let J : Ideal P := Ideal.span (Set.range t)
  let I : Ideal P := Ideal.span (s : Set P)
  have tJ : T ≤ J.restrictScalars ℂ :=
    Submodule.span_le.mpr fun _ hp => Ideal.subset_span hp
  have tI : (⊤ : Submodule ℂ T) ≤ (I.restrictScalars ℂ).comap T.subtype := by
    rw [← B.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span (sb i)
  have less : Module.finrank ℂ T < Module.finrank ℂ W :=
    Submodule.finrank_lt_finrank_of_lt strict
  have card : s.card ≤ Module.finrank ℂ T := by
    calc
      s.card ≤ (Finset.univ : Finset (Fin (Module.finrank ℂ T))).card := Finset.card_image_le
      _ = Module.finrank ℂ T := by simp
  refine ⟨s, ?_, by change s.card + 1 ≤ Module.finrank ℂ W; omega⟩
  change I = J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (show p ∈ s from hp)
    exact tJ (B i).property
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let x : T := ⟨t i, Submodule.subset_span ⟨i, rfl⟩⟩
    exact tI (show x ∈ (⊤ : Submodule ℂ T) by trivial)

end PEqualNP.Outside.L_gct_166_aux

theorem PEqualNP.Outside.L_gct_166 : (∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g))) :=
  PEqualNP.Outside.L_gct_166_aux.claim
