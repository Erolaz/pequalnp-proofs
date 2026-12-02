import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7420

private def fano (i j : ZMod 7) : Prop :=
  j - i = 0 ∨ j - i = 1 ∨ j - i = 3

private instance (i j : ZMod 7) : Decidable (fano i j) := by
  unfold fano
  infer_instance

private def live (t : Fin 4) (i j : ZMod 7) : Bool :=
  match t.val with
  | 0 => !((i == 2 && j == 3) || (i == 6 && j == 2))
  | 1 => !((i == 0 && j == 3) || (i == 3 && j == 6) || (i == 5 && j == 1))
  | 2 => !(i == 4 && j == 0)
  | _ => !((i == 2 && j == 5) || (i == 4 && j == 4))

private def evaluate (t : Fin 4) (i j : ZMod 7) : ZMod 2 :=
  if live t i j then 1 else 0

private def count : {r : ℕ} → (Fin r → Fin r → Bool) → ℕ
  | 0, _ => 1
  | r+1, A =>
    ∑ j : Fin (r+1), if A 0 j then
      count (fun u v : Fin r => A u.succ ((Equiv.swap 0 j) v.succ)) else 0

private lemma countEq {r : ℕ} (A : Fin r → Fin r → Bool) :
    count A = ∑ σ : Equiv.Perm (Fin r), if ∀ i, A i (σ i) = true then 1 else 0 := by
  induction r with
  | zero =>
      simp only [count, Fin.forall_fin_zero, ite_true, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (Fintype.card_perm (α := Fin 0)).symm
  | succ r ih =>
      rw [count]
      simp_rw [ih]
      calc
        _ = ∑ j : Fin (r+1), ∑ σ : Equiv.Perm (Fin r),
            if A 0 j = true ∧ (∀ i : Fin r, A i.succ ((Equiv.swap 0 j) (σ i).succ) = true)
              then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          cases h : A 0 j <;> simp
        _ = ∑ p : Fin (r+1) × Equiv.Perm (Fin r),
            if ∀ a, A a ((Equiv.Perm.decomposeFin.symm p) a) = true then 1 else 0 := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro σ _
          apply ite_congr
          · apply propext
            constructor
            · rintro ⟨hz,hs⟩ a
              refine Fin.cases ?_ (fun i => ?_) a
              · simpa only [Equiv.Perm.decomposeFin_symm_apply_zero] using hz
              · simpa only [Equiv.Perm.decomposeFin_symm_apply_succ] using hs i
            · intro h
              exact ⟨by simpa only [Equiv.Perm.decomposeFin_symm_apply_zero] using h 0,
                fun i => by simpa only [Equiv.Perm.decomposeFin_symm_apply_succ] using h i.succ⟩
          · intro _
            rfl
          · intro _
            rfl
        _ = _ := Fintype.sum_equiv Equiv.Perm.decomposeFin.symm _ _ (fun _ => rfl)

private lemma countPerm {r : ℕ} (A : Fin r → Fin r → Bool)
    (p q : Equiv.Perm (Fin r)) :
    count (fun a b => A (p a) (q b)) = count A := by
  rw [countEq, countEq]
  apply Fintype.sum_equiv (p.equivCongr q)
  intro σ
  have he : (∀ a, A (p a) (q (σ a)) = true) ↔
      (∀ a, A a ((p.equivCongr q σ) a) = true) := by
    constructor
    · intro h a
      simpa only [Equiv.equivCongr_apply_apply, Equiv.apply_symm_apply] using h (p.symm a)
    · intro h a
      simpa only [Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply] using h (p a)
  simp only [he]

private lemma signOne {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · rw [h]
    decide

private lemma detCount {r : ℕ} (A : Fin r → Fin r → Bool) :
    (count A : ZMod 2) = (Matrix.of fun a b => if A a b then (1 : ZMod 2) else 0).det := by
  rw [countEq, Nat.cast_sum, ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [signOne, one_mul]
  change ((if ∀ i, A i (σ i) = true then 1 else 0 : ℕ) : ZMod 2) =
    ∏ i : Fin r, if A i (σ i) then (1 : ZMod 2) else 0
  by_cases h : ∀ i, A i (σ i) = true
  · simp [h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hz : (∏ j : Fin r, if A j (σ j) then (1 : ZMod 2) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hz, show ¬ ∀ j, A j (σ j) = true from fun h => hi (h i)]

private def selected (i : Fin 7) : ZMod 7 := ZMod.finEquiv 7 i

private def enum (A : Finset (Fin 7)) : List (Fin 7) :=
  (List.finRange 7).filter (fun a => decide (a ∈ A))

private lemma enumToFinset (A : Finset (Fin 7)) : (enum A).toFinset = A := by
  ext a
  simp [enum]

private lemma enumNodup (A : Finset (Fin 7)) : (enum A).Nodup :=
  (List.nodup_finRange 7).filter _

private lemma enumLength (A : Finset (Fin 7)) : (enum A).length = A.card := by
  rw [← List.toFinset_card_of_nodup (enumNodup A), enumToFinset]

private def pick {r : ℕ} (A : Finset (Fin 7)) (h : A.card = r) (i : Fin r) : Fin 7 :=
  (enum A).get ⟨i.val, by rw [enumLength,h]; exact i.isLt⟩

private def test {r : ℕ} (A B : Finset (Fin 7))
    (hA : A.card = r) (hB : B.card = r) (t : Option (Fin 4)) : ℕ :=
  count fun i j =>
    let a := selected (pick A hA i)
    let b := selected (pick B hB j)
    decide (fano a b) && (match t with | none => true | some x => live x a b)

private def checksPair (r : ℕ) (A B : Finset (Fin 7)) : Bool :=
  if hA : A.card = r then
    if hB : B.card = r then
      let k := test A B hA hB none
      if k = 1 ∨ k = 2 then
        (List.finRange 4).any (fun t => test A B hA hB (some t) % 2 == 1)
      else true
    else true
  else true

private def checksSize (r : ℕ) : Prop :=
  ∀ A : Finset (Fin 7), A.card = r →
    ∀ B : Finset (Fin 7), B.card = r → checksPair r A B = true

private instance (r : ℕ) : Decidable (checksSize r) := by
  unfold checksSize
  infer_instance

private lemma pickPerm {r : ℕ} (u : Fin r → Fin 7) (hu : Function.Injective u)
    (A : Finset (Fin 7)) (hA : A.card = r) (hImage : A = Finset.univ.image u) :
    ∃ p : Equiv.Perm (Fin r), ∀ i, pick A hA (p i) = u i := by
  classical
  let v (i : Fin r) : A := ⟨u i, hImage ▸ Finset.mem_image_of_mem u (Finset.mem_univ i)⟩
  have vBij : Function.Bijective v := by
    constructor
    · intro i j h
      exact hu (congrArg Subtype.val h)
    · intro a
      have ha : a.val ∈ Finset.univ.image u := hImage ▸ a.property
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
      exact ⟨i, Subtype.ext hi⟩
  let w (i : Fin r) : A := ⟨pick A hA i, by
    have hm : pick A hA i ∈ enum A := List.get_mem _ _
    have hm' : pick A hA i ∈ (enum A).toFinset := List.mem_toFinset.mpr hm
    simpa only [enumToFinset] using hm'⟩
  have wBij : Function.Bijective w := by
    constructor
    · intro i j h
      have h' := (enumNodup A).get_inj_iff.mp (congrArg Subtype.val h)
      have he := congrArg (fun t : Fin (enum A).length => t.val) h'
      exact Fin.ext he
    · intro a
      have hmem : a.val ∈ enum A := by
        apply List.mem_toFinset.mp
        rw [enumToFinset]
        exact a.property
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      have hi' : i.val < r := by simpa only [enumLength A,hA] using i.isLt
      exact ⟨⟨i.val,hi'⟩,Subtype.ext hi⟩
  let p := (Equiv.ofBijective v vBij).trans (Equiv.ofBijective w wBij).symm
  refine ⟨p,?_⟩
  intro i
  exact congrArg Subtype.val ((Equiv.ofBijective w wBij).apply_symm_apply (v i))

private def minorCount (r : ℕ) (R C : Fin r → ZMod 7) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin r) =>
    ∀ a : Fin r, fano (R a) (C (π a)))).card

private lemma minorCountEq {r : ℕ} (R C : Fin r → ZMod 7) :
    count (fun a b => decide (fano (R a) (C b))) = minorCount r R C := by
  rw [countEq]
  simp [minorCount]

private lemma lemmaBridge {r : ℕ} {R C : Fin r → ZMod 7}
    (hR : Function.Injective R) (hC : Function.Injective C)
    (hcnt : minorCount r R C = 1 ∨ minorCount r R C = 2)
    (check : checksSize r) :
    ∃ t : Fin 4,
      Matrix.det (Matrix.of (fun a b : Fin r =>
        if fano (R a) (C b) then evaluate t (R a) (C b) else (0 : ZMod 2))) = 1 := by
  let R' : Fin r → Fin 7 := (ZMod.finEquiv 7).symm ∘ R
  let C' : Fin r → Fin 7 := (ZMod.finEquiv 7).symm ∘ C
  have hR' : Function.Injective R' := (ZMod.finEquiv 7).symm.injective.comp hR
  have hC' : Function.Injective C' := (ZMod.finEquiv 7).symm.injective.comp hC
  let A := Finset.univ.image R'
  let B := Finset.univ.image C'
  have hA : A.card = r := by simp [A, Finset.card_image_of_injective _ hR']
  have hB : B.card = r := by simp [B, Finset.card_image_of_injective _ hC']
  obtain ⟨p,hp⟩ := pickPerm R' hR' A hA rfl
  obtain ⟨q,hq⟩ := pickPerm C' hC' B hB rfl
  have hp' (i : Fin r) : selected (pick A hA (p i)) = R i := by
    rw [hp i]
    exact (ZMod.finEquiv 7).apply_symm_apply (R i)
  have hq' (i : Fin r) : selected (pick B hB (q i)) = C i := by
    rw [hq i]
    exact (ZMod.finEquiv 7).apply_symm_apply (C i)
  have testEq (t : Option (Fin 4)) :
      test A B hA hB t = count (fun i j =>
        decide (fano (R i) (C j)) &&
          (match t with | none => true | some x => live x (R i) (C j))) := by
    have hc := countPerm (fun i j =>
      let a := selected (pick A hA i)
      let b := selected (pick B hB j)
      decide (fano a b) && (match t with | none => true | some x => live x a b)) p q
    simpa only [test, hp', hq'] using hc.symm
  have hbase : test A B hA hB none = 1 ∨ test A B hA hB none = 2 := by
    simpa only [testEq, Bool.and_true, minorCountEq] using hcnt
  have hc := check A hA B hB
  simp only [checksPair, dite_eq_left hA, dite_eq_left hB, ite_eq_left hbase] at hc
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp hc
  have hmod : test A B hA hB (some t) % 2 = 1 := by simpa using ht
  have hpar : (test A B hA hB (some t) : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod _ 2, hmod]
    rfl
  rw [testEq, detCount] at hpar
  refine ⟨t,?_⟩
  convert hpar using 3
  funext a b
  by_cases h : fano (R a) (C b) <;> simp [h,evaluate]

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
private theorem ck0 : checksSize 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
private theorem ck1 : checksSize 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
private theorem ck2 : checksSize 2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
private theorem ck3 : checksSize 3 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
private theorem ck4 : checksSize 4 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
private theorem ck5 : checksSize 5 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
private theorem ck6 : checksSize 6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
private theorem ck7 : checksSize 7 := by decide +kernel

private lemma checkBound (r : Fin 8) : checksSize r.val := by
  fin_cases r
  · exact ck0
  · exact ck1
  · exact ck2
  · exact ck3
  · exact ck4
  · exact ck5
  · exact ck6
  · exact ck7

end PEqualNP.Outside.L_lib_7420

open PEqualNP.Outside.L_lib_7420 in
theorem PEqualNP.Outside.L_lib_7420 : let fano : ZMod 7 → ZMod 7 → Prop := fun i j =>
  j - i = 0 ∨ j - i = 1 ∨ j - i = 3
let minorCount : ∀ (r : ℕ), (Fin r → ZMod 7) → (Fin r → ZMod 7) → ℕ := fun r R C =>
  ((Finset.univ : Finset (Equiv.Perm (Fin r))).filter (fun π =>
    ∀ a : Fin r, fano (R a) (C (π a)))).card
∃ eval : Fin 4 → ZMod 7 → ZMod 7 → ZMod 2,
  ∀ (r : ℕ) (R C : Fin r → ZMod 7),
    Function.Injective R → Function.Injective C →
    (minorCount r R C = 1 ∨ minorCount r R C = 2) →
    ∃ t : Fin 4,
      Matrix.det (Matrix.of (fun a b : Fin r =>
        if fano (R a) (C b) then eval t (R a) (C b) else (0 : ZMod 2))) = 1 := by

  dsimp only
  refine ⟨evaluate, ?_⟩
  intro r R C hR hC hcnt
  have hr : r ≤ 7 := by
    have h := Fintype.card_le_of_injective R hR
    simpa using h
  exact lemmaBridge hR hC hcnt (checkBound ⟨r, Nat.lt_succ_of_le hr⟩)
