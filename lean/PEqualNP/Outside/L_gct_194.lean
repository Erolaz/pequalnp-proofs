import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_194_aux

private lemma sum_embeddings (F : (Fin 4 → Fin 5) → ℂ) :
    (∑ e : Fin 4 ↪ Fin 5, F e) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
        then 0 else F ![a, b, c, d] := by
  classical
  have distinct : ∀ a b c d : Fin 5,
      Function.Injective ![a, b, c, d] ↔
        ¬(a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) := by
    decide +kernel
  let e : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 4 → Fin 5) :=
    ⟨fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2],
      fun z => (z 0, z 1, z 2, z 3),
      fun _ => rfl, fun z => by ext i; fin_cases i <;> rfl⟩
  have he (a b c d : Fin 5) : e (a, b, c, d) = ![a, b, c, d] := rfl
  have expand : (∑ e : Fin 4 ↪ Fin 5, F e) =
      ∑ z : Fin 4 → Fin 5, if Function.Injective z then F z else 0 := by
    rw [← (Equiv.subtypeInjectiveEquivEmbedding _ _).sum_comp, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) F).symm
  rw [expand, ← e.sum_comp]
  simp only [Fintype.sum_prod_type, he, distinct, ite_not]

private def entry (c d : ℂ) (j : Fin 4) (i : Fin 5) : ℂ :=
  1 + (if i.val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0)
    else c * (if j.val = i.val then (1 : ℂ) else if j.val = (i.val + 1) % 4 then Complex.I
      else if j.val = (i.val + 2) % 4 then -Complex.I else -1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem level (c d : ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, ∏ j : Fin 4, entry c d j (f j)) = 120 := by
  rw [sum_embeddings (fun f => ∏ j : Fin 4, entry c d j (f j))]
  simp +decide [Fin.sum_univ_succ, Fin.prod_univ_four, entry]
  grobner [Complex.I_sq]

end PEqualNP.Outside.L_gct_194_aux

theorem PEqualNP.Outside.L_gct_194 :
    ∀ c d : ℂ, (∑ f : Fin 4 ↪ Fin 5, ∏ j : Fin 4, (1 +
      (if (f j).val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0)
       else c * (if j.val = (f j).val then (1 : ℂ)
                 else if j.val = ((f j).val + 1) % 4 then Complex.I
                 else if j.val = ((f j).val + 2) % 4 then -Complex.I else -1)))) = 120 :=
  PEqualNP.Outside.L_gct_194_aux.level

