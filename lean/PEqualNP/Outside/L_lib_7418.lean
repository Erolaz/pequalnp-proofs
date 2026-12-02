import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7418_aux

open Finset

abbrev I := Fin 3
abbrev E := I × I

def mat (w : E → ℚ) : Matrix I I ℚ := fun i j => w (i, j)

def signed (M : Finset E) (w : E → ℚ) : Matrix I I ℚ := fun i j =>
  if (i, j) ∈ M then -(w (i, j)) else w (i, j)

def sg (σ : Equiv.Perm I) : ℚ := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

def phase (M : Finset E) (σ : Equiv.Perm I) : ℚ :=
  ∏ j, if (σ j, j) ∈ M then -1 else 1

private def mon (w : E → ℚ) (σ : Equiv.Perm I) : ℚ := ∏ j, w (σ j, j)

private theorem det_terms (M : Finset E) (w : E → ℚ) :
    (signed M w).det = ∑ σ, (sg σ * phase M σ) * mon w σ := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  have hEntry (j : I) : signed M w (σ j) j =
      (if (σ j, j) ∈ M then (-1 : ℚ) else 1) * w (σ j, j) := by
    by_cases h : (σ j, j) ∈ M <;> simp [signed, h]
  simp_rw [hEntry]
  rw [Finset.prod_mul_distrib]
  exact (mul_assoc (sg σ) (phase M σ) (mon w σ)).symm

private def selector (τ : Equiv.Perm I) (e : E) : ℚ := if e.1 = τ e.2 then 1 else 0

private theorem selector_mon (τ σ : Equiv.Perm I) :
    mon (selector τ) σ = if σ = τ then 1 else 0 := by
  by_cases h : σ = τ
  · subst σ
    simp [mon, selector]
  · have hnot : ∃ j, σ j ≠ τ j := by
      by_contra ht
      apply h
      apply Equiv.ext
      intro j
      exact not_not.mp (fun hn => ht ⟨j, hn⟩)
    obtain ⟨j, hj⟩ := hnot
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (f := fun i => selector τ (σ i, i)) (Finset.mem_univ j)
      (by simp [selector, hj])

private theorem perm_selector (τ : Equiv.Perm I) : (mat (selector τ)).permanent = 1 := by
  change (∑ σ, mon (selector τ) σ) = 1
  simp [selector_mon]

private theorem det_selector (M : Finset E) (τ : Equiv.Perm I) :
    (signed M (selector τ)).det = sg τ * phase M τ := by
  rw [det_terms]
  simp_rw [selector_mon, mul_ite, mul_one, mul_zero]
  simp

private theorem sg_mul_self (σ : Equiv.Perm I) : sg σ * sg σ = 1 := by
  unfold sg
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num

theorem coeffConstraint {mask : Fin 3 → Finset E} {coeff : Fin 3 → ℚ}
    (h : ∀ w : E → ℚ, (mat w).permanent =
      ∑ a, coeff a * (signed (mask a) w).det) (σ : Equiv.Perm I) :
    (∑ a, coeff a * phase (mask a) σ) = sg σ := by
  have he := h (selector σ)
  rw [perm_selector] at he
  simp_rw [det_selector] at he
  have he' : (1 : ℚ) = sg σ * (∑ a, coeff a * phase (mask a) σ) := by
    rw [Finset.mul_sum]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using he
  calc
    (∑ a, coeff a * phase (mask a) σ) =
      (sg σ * sg σ) * (∑ a, coeff a * phase (mask a) σ) := by rw [sg_mul_self, one_mul]
    _ = sg σ * 1 := by rw [mul_assoc, ← he']
    _ = sg σ := mul_one _

private def upperMasks : Fin 4 → Finset E :=
  ![{(0, 1), (1, 0)}, {(0, 0), (0, 1), (1, 0)}, {(0, 1), (1, 0), (1, 1)},
    {(0, 0), (0, 1), (1, 0), (1, 1)}]

private def upperMinus (a : Fin 4) : Bool := a.val < 3

private theorem upper_pointwise (σ : Equiv.Perm I) :
    (∑ a, (if upperMinus a then (-1 : ℚ) else 1) * (sg σ * phase (upperMasks a) σ)) = 2 := by
  have checked : ∀ τ : Equiv.Perm I,
      (∑ a, (if upperMinus a then (-1 : ℚ) else 1) * (sg τ * phase (upperMasks a) τ)) = 2 := by
    decide +kernel
  exact checked σ

theorem upper : ∃ (mask : Fin 4 → Finset E) (minus : Fin 4 → Bool), ∀ w : E → ℚ,
    (2 : ℚ) * (mat w).permanent =
      ∑ a, (if minus a then (-1 : ℚ) else 1) * (signed (mask a) w).det := by
  refine ⟨upperMasks, upperMinus, fun w => ?_⟩
  change (2 : ℚ) * (∑ σ, mon w σ) = _
  simp_rw [det_terms, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simpa only [mul_assoc] using (upper_pointwise σ).symm

end PEqualNP.Outside.L_lib_7418_aux


namespace PEqualNP.Outside.L_lib_7418_aux

open Finset

private def cell (M : Finset E) (i j : I) : ℚ := if (i, j) ∈ M then -1 else 1

private theorem cell_mul_self (M : Finset E) (i j : I) : cell M i j * cell M i j = 1 := by
  by_cases h : (i, j) ∈ M <;> simp [cell, h]

private def topLeft : Finset E := {(0,0), (0,1), (1,0), (1,1)}

def smallMask (b : Fin 16) : Finset E :=
  topLeft.filter (fun ij => b.val.testBit (ij.1.val * 2 + ij.2.val) = true)

private def normalized (M : Finset E) : Finset E :=
  univ.filter (fun ij : E => cell M ij.1 ij.2 * cell M ij.1 2 * cell M 2 ij.2 *
    cell M 2 2 = -1)

private theorem norm_cell (M : Finset E) (i j : I) :
    cell (normalized M) i j =
      cell M i j * cell M i 2 * cell M 2 j * cell M 2 2 := by
  have membership : ((i,j) ∈ normalized M) ↔
      cell M i j * cell M i 2 * cell M 2 j * cell M 2 2 = -1 := by simp [normalized]
  change (if (i,j) ∈ normalized M then (-1 : ℚ) else 1) = _
  simp only [membership]
  by_cases h0 : (i,j) ∈ M <;> by_cases h1 : (i,2) ∈ M <;>
    by_cases h2 : (2,j) ∈ M <;> by_cases h3 : ((2,2) : E) ∈ M <;>
    norm_num [cell, h0, h1, h2, h3]

private theorem norm_suite (M : Finset E) : normalized M ⊆ topLeft := by
  rintro ⟨i,j⟩ hi
  by_cases hir : i = 2
  · subst i
    have hm : cell (normalized M) 2 j = -1 := by simp [cell, hi]
    rw [norm_cell] at hm
    have hp : cell M 2 j * cell M 2 2 * cell M 2 j * cell M 2 2 = 1 := by
      calc
        _ = (cell M 2 j * cell M 2 j) * (cell M 2 2 * cell M 2 2) := by ring
        _ = 1 := by rw [cell_mul_self, cell_mul_self, one_mul]
    rw [hp] at hm
    norm_num at hm
  · by_cases hjc : j = 2
    · subst j
      have hm : cell (normalized M) i 2 = -1 := by simp [cell, hi]
      rw [norm_cell, cell_mul_self, one_mul, cell_mul_self] at hm
      norm_num at hm
    · fin_cases i <;> fin_cases j <;> simp_all [topLeft]

private theorem allMaskBits : ∀ T : Finset E, T ⊆ topLeft → ∃ b : Fin 16, smallMask b = T := by
  decide +kernel

private def normScale (M : Finset E) : ℚ :=
  (∏ i : I, cell M i 2) * (∏ j : I, cell M 2 j) * (∏ _j : I, cell M 2 2)

private theorem norm_scale_square (M : Finset E) : normScale M * normScale M = 1 := by
  have hProd (f : I → ℚ) (hf : ∀ i, f i * f i = 1) :
      (∏ i, f i) * (∏ i, f i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [hf, Finset.prod_const_one]
  unfold normScale
  calc
    _ = ((∏ i : I, cell M i 2) * (∏ i : I, cell M i 2)) *
        ((∏ j : I, cell M 2 j) * (∏ j : I, cell M 2 j)) *
        ((∏ _j : I, cell M 2 2) * (∏ _j : I, cell M 2 2)) := by ring
    _ = 1 := by
      rw [hProd _ (fun i => cell_mul_self M i 2), hProd _ (fun i => cell_mul_self M 2 i),
        hProd _ (fun _ => cell_mul_self M 2 2), one_mul, one_mul]

private theorem norm_phase (M : Finset E) (σ : Equiv.Perm I) :
    phase (normalized M) σ = normScale M * phase M σ := by
  change (∏ j, cell (normalized M) (σ j) j) = normScale M * (∏ j, cell M (σ j) j)
  simp_rw [norm_cell, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun i => cell M i 2)]
  unfold normScale
  ring

theorem normalizeMask (M : Finset E) :
    ∃ c : ℚ, ∃ b : Fin 16, ∀ σ : Equiv.Perm I, phase M σ = c * phase (smallMask b) σ := by
  obtain ⟨b, hb⟩ := allMaskBits (normalized M) (norm_suite M)
  refine ⟨normScale M, b, fun σ => ?_⟩
  rw [hb, norm_phase, ← mul_assoc, norm_scale_square, one_mul]

def permAt : Fin 6 → Equiv.Perm I :=
  ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
    (Equiv.swap 0 1).trans (Equiv.swap 0 2),
    (Equiv.swap 0 1).trans (Equiv.swap 1 2),
    Equiv.swap 0 2]

end PEqualNP.Outside.L_lib_7418_aux


namespace PEqualNP.Outside.L_lib_7418_aux

theorem lower_of_noSpan
    (noSpan : ¬ ∃ (b : Fin 3 → Fin 16) (d : Fin 3 → ℚ), ∀ j : Fin 6,
      (∑ a, d a * phase (smallMask (b a)) (permAt j)) = sg (permAt j)) :
    ¬ ∃ (mask : Fin 3 → Finset E) (coeff : Fin 3 → ℚ), ∀ w : E → ℚ,
      (mat w).permanent = ∑ a, coeff a * (signed (mask a) w).det := by
  rintro ⟨mask, coeff, h⟩
  have hn (a : Fin 3) := normalizeMask (mask a)
  choose c b hphase using hn
  apply noSpan
  refine ⟨b, fun a => coeff a * c a, fun j => ?_⟩
  have hCoeff := coeffConstraint h (permAt j)
  simpa only [hphase, mul_assoc] using hCoeff

end PEqualNP.Outside.L_lib_7418_aux

namespace PEqualNP.Outside.L_lib_7418_aux.Lower

def phases (b : Fin 16) : Fin 6 → ℤ :=
  ![![1, 1, 1, 1, 1, 1],
    ![-1, -1, 1, 1, 1, 1],
    ![1, 1, -1, 1, -1, 1],
    ![-1, -1, -1, 1, -1, 1],
    ![1, 1, -1, -1, 1, 1],
    ![-1, -1, -1, -1, 1, 1],
    ![1, 1, 1, -1, -1, 1],
    ![-1, -1, 1, -1, -1, 1],
    ![-1, 1, 1, 1, 1, -1],
    ![1, -1, 1, 1, 1, -1],
    ![-1, 1, -1, 1, -1, -1],
    ![1, -1, -1, 1, -1, -1],
    ![-1, 1, -1, -1, 1, -1],
    ![1, -1, -1, -1, 1, -1],
    ![-1, 1, 1, -1, -1, -1],
    ![1, -1, 1, -1, -1, -1]] b

def witnesses (i : Fin 13) : Fin 6 → ℤ :=
  ![![-1, -1, -1, -1, -1, 1],
    ![-1, -1, -1, -1, 1, -1],
    ![-1, -1, 1, 1, -1, 1],
    ![-1, -1, 1, 1, 1, -1],
    ![-1, -1, -1, 1, -1, -1],
    ![-1, 1, -1, -1, -1, -1],
    ![-1, 1, -1, 1, -1, 1],
    ![-1, -1, 1, -1, 1, 1],
    ![-1, 1, -1, -1, 1, 1],
    ![-1, -1, -1, 1, 1, 1],
    ![-1, 1, 1, -1, 1, -1],
    ![-1, -1, 1, -1, -1, -1],
    ![-1, 1, 1, 1, -1, -1]] i

def target : Fin 6 → ℤ := ![1, -1, -1, 1, 1, -1]

def dot (u v : Fin 6 → ℤ) : ℤ := ∑ i, u i * v i

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cover : ∀ a b c : Fin 16, ∃ l : Fin 13,
    dot (witnesses l) (phases a) = 0 ∧ dot (witnesses l) (phases b) = 0 ∧
    dot (witnesses l) (phases c) = 0 ∧ dot (witnesses l) target ≠ 0 := by
  decide +kernel

theorem noSpan (k : Fin 3 → Fin 16) (coeff : Fin 3 → ℚ)
    (h : ∀ i, ∑ a, coeff a * (phases (k a) i : ℚ) = (target i : ℚ)) : False := by
  obtain ⟨l, h0, h1, h2, ht⟩ := cover (k 0) (k 1) (k 2)
  have hz (a : Fin 3) : dot (witnesses l) (phases (k a)) = 0 := by
    fin_cases a <;> assumption
  have hzQ (a : Fin 3) : (∑ i, (witnesses l i : ℚ) * (phases (k a) i : ℚ)) = 0 := by
    exact_mod_cast hz a
  apply ht
  have hQ : (∑ i, (witnesses l i : ℚ) * (target i : ℚ)) = 0 := by
    simp_rw [← h, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (a : Fin 3) :
        (∑ i, (witnesses l i : ℚ) * (coeff a * (phases (k a) i : ℚ))) = 0 := by
      calc
        _ = ∑ i, coeff a * ((witnesses l i : ℚ) * (phases (k a) i : ℚ)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [← Finset.mul_sum, hzQ, mul_zero]
    simp_rw [hterm]
    simp
  exact_mod_cast hQ

end PEqualNP.Outside.L_lib_7418_aux.Lower

namespace PEqualNP.Outside.L_lib_7418_aux

private theorem phase_matches : ∀ (b : Fin 16) (i : Fin 6),
    phase (smallMask b) (permAt i) = (Lower.phases b i : ℚ) := by
  decide +kernel

private theorem sign_matches : ∀ i : Fin 6, sg (permAt i) = (Lower.target i : ℚ) := by
  decide +kernel

theorem noSpanKernel :
    ¬ ∃ (b : Fin 3 → Fin 16) (d : Fin 3 → ℚ), ∀ j : Fin 6,
      (∑ a, d a * phase (smallMask (b a)) (permAt j)) = sg (permAt j) := by
  rintro ⟨b, d, h⟩
  apply Lower.noSpan b d
  intro i
  simpa only [phase_matches, sign_matches] using h i

end PEqualNP.Outside.L_lib_7418_aux

theorem PEqualNP.Outside.L_lib_7418 : let I := Fin 3
let E := I × I
let mat : (E → ℚ) → Matrix I I ℚ := fun w i j => w (i, j)
let signed : Finset E → (E → ℚ) → Matrix I I ℚ := fun M w i j =>
  if (i, j) ∈ M then -(w (i, j)) else w (i, j)
(∃ (mask : Fin 4 → Finset E) (minus : Fin 4 → Bool), ∀ w : E → ℚ,
  (2 : ℚ) * (mat w).permanent =
    (Finset.univ : Finset (Fin 4)).sum (fun a =>
      (if minus a then (-1 : ℚ) else 1) * (signed (mask a) w).det)) ∧
¬ (∃ (mask : Fin 3 → Finset E) (coeff : Fin 3 → ℚ), ∀ w : E → ℚ,
  (mat w).permanent =
    (Finset.univ : Finset (Fin 3)).sum (fun a => coeff a * (signed (mask a) w).det)) := by
  exact ⟨PEqualNP.Outside.L_lib_7418_aux.upper,
    PEqualNP.Outside.L_lib_7418_aux.lower_of_noSpan PEqualNP.Outside.L_lib_7418_aux.noSpanKernel⟩
