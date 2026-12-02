import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7402_aux

private abbrev Color (k : ℕ) := Fin k → Fin 3
private abbrev Perm := Equiv.Perm (Fin 3)

private def rel {k : ℕ} (a b : Color k) : Prop :=
  ∃ σ : Perm, ∀ t, a t = σ (b t)

private def represents {k : ℕ} (T : Finset (Color k)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, rel a b → a = b

private def invariant {k : ℕ} (S : Finset (Color k)) : Prop :=
  ∀ (σ : Perm) (c : Color k), c ∈ S → (fun t => σ (c t)) ∈ S

private theorem rel_refl {k : ℕ} (a : Color k) : rel a a :=
  ⟨Equiv.refl _, fun _ => rfl⟩

private theorem rel_symm {k : ℕ} {a b : Color k} (h : rel a b) : rel b a := by
  obtain ⟨σ,hσ⟩ := h
  exact ⟨σ.symm, fun t => by rw [hσ, Equiv.symm_apply_apply]⟩

private theorem perm_two :
    ∀ (a b : Fin 3) (σ τ : Perm), a ≠ b → σ a = τ a → σ b = τ b → σ = τ := by
  decide +kernel

private theorem count_colors (k : ℕ) : Fintype.card (Color k) = 3^k := by
  simp

private theorem count_perms : Fintype.card Perm = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

private theorem representatives_bound {k : ℕ} (hk : 1 ≤ k)
    (T : Finset (Color k)) (hT : represents T) : 2 * T.card ≤ 3^(k-1) + 1 := by
  classical
  let base : Fin k := ⟨0, by omega⟩
  let fixed (c : Color k) : Prop := ∀ t, c t = c base
  let C := T.filter fixed
  let U := T.filter (fun c => ¬ fixed c)
  have hc : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haT, haC⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbT, hbC⟩ := Finset.mem_filter.mp hb
    refine hT a haT b hbT ⟨Equiv.swap (b base) (a base), ?_⟩
    intro t
    rw [haC t, hbC t, Equiv.swap_apply_left]
  have hsplit : C.card + U.card = T.card := Finset.card_filter_add_card_filter_not fixed
  let toColor : (Fin 3 ⊕ (↥U × Perm)) → Color k
    | .inl a => fun _ => a
    | .inr p => fun t => p.2 (p.1.val t)
  have hinj : Function.Injective toColor := by
    intro p q eq
    cases p with
    | inl a =>
      cases q with
      | inl b =>
        exact congrArg Sum.inl (congrFun eq base)
      | inr b =>
        have hb := (Finset.mem_filter.mp b.1.property).2
        apply (hb _).elim
        intro t
        apply b.2.injective
        exact (congrFun eq t).symm.trans (congrFun eq base)
    | inr a =>
      cases q with
      | inl b =>
        have ha := (Finset.mem_filter.mp a.1.property).2
        apply (ha _).elim
        intro t
        apply a.2.injective
        exact (congrFun eq t).trans (congrFun eq base).symm
      | inr b =>
        have ha := Finset.mem_filter.mp a.1.property
        have hb := Finset.mem_filter.mp b.1.property
        have hab : a.1.val = b.1.val := by
          refine hT _ ha.1 _ hb.1 ⟨b.2.trans a.2.symm, ?_⟩
          intro t
          exact (a.2.symm_apply_apply _).symm.trans (congrArg a.2.symm (congrFun eq t))
        obtain ⟨t, ht⟩ := not_forall.mp ha.2
        have agree (i : Fin k) : a.2 (a.1.val i) = b.2 (a.1.val i) := by
          have eqi : a.2 (a.1.val i) = b.2 (b.1.val i) := congrFun eq i
          simpa only [hab] using eqi
        have hab' : a.2 = b.2 := perm_two _ _ _ _ ht (agree t) (agree base)
        exact congrArg Sum.inr (Prod.ext (Subtype.ext hab) hab')
  have count := Fintype.card_le_of_injective toColor hinj
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe,
    count_perms, count_colors] at count
  have hp : (3 : ℕ)^k = 3^(k-1)*3 := by
    calc
      _ = 3^(k-1+1) := congrArg (fun t : ℕ => 3^t) (by omega)
      _ = _ := pow_succ _ _
  rw [hp] at count
  omega

private theorem complete_representatives (k : ℕ) :
    ∃ R : Finset (Color k), represents R ∧ ∀ c : Color k, ∃ d ∈ R, rel c d := by
  classical
  let pool := (Finset.univ : Finset (Color k)).powerset.filter represents
  have mem_pool (S : Finset (Color k)) : S ∈ pool ↔ represents S := by
    simp [pool]
  have hempty : represents (∅ : Finset (Color k)) := by
    intro a ha
    simp at ha
  obtain ⟨R, hR, hmax⟩ :=
    Finset.exists_max_image pool Finset.card ⟨∅, (mem_pool ∅).mpr hempty⟩
  have good := (mem_pool R).mp hR
  refine ⟨R, good, fun c => ?_⟩
  by_contra! missing
  have hc : c ∉ R := fun h => missing c h (rel_refl c)
  have hnew : represents (insert c R) := by
    intro a ha b hb hr
    rcases Finset.mem_insert.mp ha with e | aIn
    · subst a
      rcases Finset.mem_insert.mp hb with e | bIn
      · exact e.symm
      · exact (missing b bIn hr).elim
    · rcases Finset.mem_insert.mp hb with e | bIn
      · subst b
        exact (missing a aIn (rel_symm hr)).elim
      · exact good a aIn b bIn hr
  have hm := hmax (insert c R) ((mem_pool _).mpr hnew)
  rw [Finset.card_insert_of_notMem hc] at hm
  omega

private theorem mem_of_rel {k : ℕ} {S : Finset (Color k)} (hS : invariant S)
    {a b : Color k} (h : rel a b) : a ∈ S ↔ b ∈ S := by
  have oneWay {x y : Color k} (hr : rel x y) (hy : y ∈ S) : x ∈ S := by
    obtain ⟨σ,hσ⟩ := hr
    rw [show x = (fun t => σ (y t)) from funext hσ]
    exact hS σ y hy
  exact ⟨oneWay (rel_symm h), oneWay h⟩

private theorem family_bound {k : ℕ} (hk : 1 ≤ k) (F : Finset (Finset (Color k)))
    (hF : ∀ S ∈ F, invariant S) : F.card ≤ 2^((3^(k-1)+1)/2) := by
  classical
  obtain ⟨R, hR, cover⟩ := complete_representatives k
  let hit (S : Finset (Color k)) := R.filter (fun c => c ∈ S)
  have hinj : Set.InjOn hit ↑F := by
    intro S hS T hT he
    apply Finset.ext
    intro c
    obtain ⟨r,hr,hcr⟩ := cover c
    have hh : r ∈ hit S ↔ r ∈ hit T := Iff.of_eq (congrArg (fun U : Finset (Color k) => r ∈ U) he)
    simp only [hit, Finset.mem_filter, hr, true_and] at hh
    exact (mem_of_rel (hF S hS) hcr).trans (hh.trans (mem_of_rel (hF T hT) hcr).symm)
  have hsub : F.image hit ⊆ R.powerset := by
    intro U hU
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hU
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hcard : R.card ≤ (3^(k-1)+1)/2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      (by simpa only [Nat.mul_comm] using representatives_bound hk R hR)
  calc
    F.card = (F.image hit).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ R.powerset.card := Finset.card_le_card hsub
    _ = 2^R.card := Finset.card_powerset _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hcard

end PEqualNP.Outside.L_lib_7402_aux

open PEqualNP.Outside.L_lib_7402_aux in
theorem PEqualNP.Outside.L_lib_7402 :
  ∀ (k : ℕ), 1 ≤ k →
    (Fintype.card (Fin k → Fin 3) = 3 ^ k) ∧
    (∀ T : Finset (Fin k → Fin 3),
      (∀ c₁ ∈ T, ∀ c₂ ∈ T, (∃ σ : Equiv.Perm (Fin 3), ∀ t : Fin k, c₁ t = σ (c₂ t)) → c₁ = c₂) →
      2 * Finset.card T ≤ 3 ^ (k - 1) + 1) ∧
    (∀ F : Finset (Finset (Fin k → Fin 3)),
      (∀ S ∈ F, ∀ (σ : Equiv.Perm (Fin 3)) (c : Fin k → Fin 3), c ∈ S → (fun t => σ (c t)) ∈ S) →
      Finset.card F ≤ 2 ^ ((3 ^ (k - 1) + 1) / 2)) := by
  intro k hk
  exact ⟨count_colors k, fun T hT => representatives_bound hk T hT,
    fun F hF => family_bound hk F hF⟩
