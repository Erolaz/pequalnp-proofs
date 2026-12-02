import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_168_aux

private theorem nonunit_not_factor {K : Type} [Field K] (O : ValuationSubring K)
    {x y : K} (h : x * y = 1) (hy : y ∈ O) : x ∉ O.nonunits := by
  intro hn
  have hx : x ≠ 0 := by
    intro h0
    simp [h0] at h
  have hinv : x⁻¹ = y := by
    calc
      x⁻¹ = x⁻¹ * (x * y) := by rw [h, mul_one]
      _ = y := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  rcases (O.mem_nonunits_iff_or).mp hn with h0 | hno
  · exact hx h0
  · exact hno (by simpa only [hinv] using hy)

theorem claim {K : Type} [Field K] (O : ValuationSubring K) (a b c : K)
    (h : a * b * c = 1) (hn : a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) :
    a ∉ O ∨ b ∉ O ∨ c ∉ O := by
  by_contra hno
  have ha : a ∈ O := by by_contra hna; exact hno (Or.inl hna)
  have hb : b ∈ O := by by_contra hnb; exact hno (Or.inr (Or.inl hnb))
  have hc : c ∈ O := by by_contra hnc; exact hno (Or.inr (Or.inr hnc))
  rcases hn with hna | hnb | hnc
  · exact nonunit_not_factor O (by simpa only [mul_assoc] using h) (O.mul_mem b c hb hc) hna
  · exact nonunit_not_factor O (by rwa [← mul_assoc, mul_comm b a]) (O.mul_mem a c ha hc) hnb
  · exact nonunit_not_factor O (by rwa [mul_comm c (a * b)]) (O.mul_mem a b ha hb) hnc

end PEqualNP.Outside.L_gct_168_aux

theorem PEqualNP.Outside.L_gct_168 : (∀ (K : Type) [Field K] (O : ValuationSubring K) (a b c : K), a * b * c = 1 → (a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) → (a ∉ O ∨ b ∉ O ∨ c ∉ O)) := by
  intro K _ O a b c h hn
  exact PEqualNP.Outside.L_gct_168_aux.claim O a b c h hn
