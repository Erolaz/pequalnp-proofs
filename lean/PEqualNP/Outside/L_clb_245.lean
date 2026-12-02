import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_245_aux

open Finset

variable {V : Type} [DecidableEq V]

private def Symmetric (X : Finset V) (f : Finset V → ℤ) : Prop :=
  ∀ T ⊆ X, f (X \ T) = f T

private def SubmodularOn (X : Finset V) (f : Finset V → ℤ) : Prop :=
  ∀ T ⊆ X, ∀ U ⊆ X, f (T ∪ U) + f (T ∩ U) ≤ f T + f U

private theorem shifted_symm (Y : Finset V) (f : Finset V → ℤ) :
    Symmetric Y (fun T => f T + f (Y \ T) - f Y) := by
  intro T hT
  dsimp
  rw [Finset.sdiff_sdiff_eq_self hT]
  omega

private theorem shifted_submod {X Y : Finset V} (hY : Y ⊆ X) {f : Finset V → ℤ}
    (hf : SubmodularOn X f) :
    SubmodularOn Y (fun T => f T + f (Y \ T) - f Y) := by
  intro T hT U hU
  have ha := hf T (hT.trans hY) U (hU.trans hY)
  have hb := hf (Y \ T) (sdiff_subset.trans hY) (Y \ U) (sdiff_subset.trans hY)
  rw [← sdiff_inter_distrib_right, ← sdiff_union_distrib] at hb
  dsimp
  omega

private theorem split_union {X Y T : Finset V} (hT : T ⊆ X) :
    T ∩ Y ∪ T ∩ (X \ Y) = T := by
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with h | h <;> exact (mem_inter.mp h).1
  · intro hx
    by_cases h : x ∈ Y
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨hT hx, h⟩⟩)

private theorem split_inter {X Y T : Finset V} :
    (T ∩ Y) ∩ (T ∩ (X \ Y)) = ∅ := by
  ext x
  simp [Finset.mem_sdiff]
  tauto

private theorem split_subadd {X Y T : Finset V} (hT : T ⊆ X)
    {f : Finset V → ℤ} (hf : SubmodularOn X f) (h0 : f ∅ = 0) :
    f T ≤ f (T ∩ Y) + f (T ∩ (X \ Y)) := by
  have h := hf (T ∩ Y) (inter_subset_left.trans hT)
    (T ∩ (X \ Y)) (inter_subset_left.trans hT)
  simpa only [split_union hT, split_inter, h0, add_zero] using h

private theorem diff_inter {X Y T : Finset V} (hY : Y ⊆ X) :
    Y \ (T ∩ Y) = (X \ T) ∩ Y := by
  ext x
  simp only [mem_sdiff, mem_inter]
  constructor
  · rintro ⟨hy, hn⟩
    exact ⟨⟨hY hy, fun ht => hn ⟨ht, hy⟩⟩, hy⟩
  · rintro ⟨⟨_, hn⟩, hy⟩
    exact ⟨hy, fun h => hn h.1⟩

private theorem diff_union (X Y T : Finset V) :
    X \ (T ∪ Y) = (X \ Y) \ (T ∩ (X \ Y)) := by
  have hh : X \ Y ⊆ X := sdiff_subset
  rw [diff_inter hh]
  ext x
  simp [Finset.mem_sdiff, not_or]
  tauto

private theorem own_filter {X Y : Finset V} (hY : Y ⊆ X) (p : V → Bool) :
    Y.filter (fun x => p x = true) = X.filter (fun x => p x = true) ∩ Y := by
  ext x
  simp
  constructor
  · rintro ⟨hy, hp⟩
    exact ⟨⟨hY hy,hp⟩,hy⟩
  · rintro ⟨⟨_, hp⟩, hy⟩
    exact ⟨hy,hp⟩

set_option maxHeartbeats 0 in
/-- Complementing within each half gives two symmetric submodular functions
on the remaining coordinates. -/
theorem symmetricBound (N : ℕ) (X : Finset V) (p : Fin N → V → Bool)
    (f : Finset V → ℤ) (hs : Symmetric X f) (hf : SubmodularOn X f) (h0 : f ∅ = 0)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, (∀ i, p i a = p i b) → a = b)
    (S : Finset V) (hS : S ⊆ X) :
    f S ≤ ∑ i, f (X.filter (fun x => p i x = true)) := by
  induction N generalizing X f S with
  | zero =>
    rw [Fin.sum_univ_zero]
    by_cases hem : S = ∅
    · rw [hem, h0]
    · obtain ⟨s, hsS⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have hSX : S = X := by
        apply subset_antisymm hS
        intro x hx
        have hxs := hsep x hx s (hS hsS) (fun i => Fin.elim0 i)
        rwa [hxs]
      rw [hSX, ← hs X (Subset.refl X), sdiff_self]
      exact le_of_eq h0
  | succ N ih =>
    let Y := X.filter (fun x => p (Fin.last N) x = true)
    let Z := X \ Y
    let q (i : Fin N) := p i.castSucc
    let g (T A : Finset V) := f A + f (T \ A) - f T
    have hY : Y ⊆ X := filter_subset _ _
    have hZ : Z ⊆ X := sdiff_subset
    have hXZY : X \ Z = Y := by
      exact Finset.sdiff_sdiff_eq_self hY
    have hYZ : f Z = f Y := hs Y hY
    have hy : ∀ a ∈ Y, ∀ b ∈ Y, (∀ i, q i a = q i b) → a = b := by
      intro a ha b hb heq
      apply hsep a (hY ha) b (hY hb)
      intro i
      refine Fin.lastCases ?_ heq i
      exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have hzfalse : ∀ a ∈ Z, p (Fin.last N) a = false := by
      intro a ha
      obtain ⟨haX, haY⟩ := mem_sdiff.mp ha
      exact Bool.eq_false_of_not_eq_true (fun h => haY (mem_filter.mpr ⟨haX,h⟩))
    have hz : ∀ a ∈ Z, ∀ b ∈ Z, (∀ i, q i a = q i b) → a = b := by
      intro a ha b hb heq
      apply hsep a (hZ ha) b (hZ hb)
      intro i
      refine Fin.lastCases ?_ heq i
      exact (hzfalse a ha).trans (hzfalse b hb).symm
    have hg0 (T : Finset V) : g T ∅ = 0 := by simp [g, h0]
    have iY := ih Y q (g Y) (shifted_symm Y f) (shifted_submod hY hf)
      (hg0 Y) hy (S ∩ Y) inter_subset_right
    have iZ := ih Z q (g Z) (shifted_symm Z f) (shifted_submod hZ hf)
      (hg0 Z) hz (S ∩ Z) inter_subset_right
    have hpoint (i : Fin N) :
        g Y (Y.filter (fun x => q i x = true)) + g Z (Z.filter (fun x => q i x = true)) ≤
          2 * f (X.filter (fun x => q i x = true)) := by
      let T := X.filter (fun x => q i x = true)
      have hT : T ⊆ X := filter_subset _ _
      have hTY : T ∪ Y ⊆ X := union_subset hT hY
      have hTZ : T ∪ Z ⊆ X := union_subset hT hZ
      have ha := hf T hT Y hY
      have hb := hf T hT Z hZ
      rw [← hs _ hTY, diff_union X Y T] at ha
      rw [← hs _ hTZ, diff_union X Z T, hXZY] at hb
      rw [own_filter hY (q i), own_filter hZ (q i)]
      change g Y (T ∩ Y) + g Z (T ∩ Z) ≤ 2 * f T
      dsimp [g]
      change f (Z \ (T ∩ Z)) + f (T ∩ Y) ≤ f T + f Y at ha
      omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have sa := split_subadd (Y := Y) hS hf h0
    have sb := split_subadd (Y := Y) (sdiff_subset (s := X) (t := S)) hf h0
    rw [hs S hS] at sb
    have hzS : Z \ (S ∩ Z) = (X \ S) ∩ Z := diff_inter hZ
    have hyS : Y \ (S ∩ Y) = (X \ S) ∩ Y := diff_inter hY
    have hg :
        2 * f S ≤ g Y (S ∩ Y) + g Z (S ∩ Z) + 2 * f Y := by
      dsimp [g]
      rw [hyS, hzS, hYZ]
      change f S ≤ f ((X \ S) ∩ Y) + f ((X \ S) ∩ Z) at sb
      change f S ≤ f (S ∩ Y) + f (S ∩ Z) at sa
      omega
    rw [Fin.sum_univ_castSucc]
    change f S ≤ (∑ i, f (X.filter (fun x => q i x = true))) + f Y
    omega

end PEqualNP.Outside.L_clb_245_aux


namespace PEqualNP.Outside.L_clb_245_aux

open Finset Module

variable {V F : Type} [DecidableEq V] [Field F]

/-- Span the coordinate vectors and matrix columns indexed by the chosen set. -/
private noncomputable def generatorSpace (X : Finset V) (A : Matrix V V F)
    (T : Finset V) : Submodule F (X → F) :=
  Submodule.span F {w | ∃ i : X, i.val ∈ T ∧
    (w = Pi.basisFun F X i ∨ w = fun j : X => A j.val i.val)}

omit [DecidableEq V] in
private theorem generator_mono (X : Finset V) (A : Matrix V V F)
    {T U : Finset V} (h : T ⊆ U) : generatorSpace X A T ≤ generatorSpace X A U := by
  apply Submodule.span_mono
  rintro w ⟨i, hi, hw⟩
  exact ⟨i,h hi,hw⟩

private theorem generator_union (X : Finset V) (A : Matrix V V F) (T U : Finset V) :
    generatorSpace X A (T ∪ U) = generatorSpace X A T ⊔ generatorSpace X A U := by
  unfold generatorSpace
  rw [← Submodule.span_union]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_union]
  constructor
  · rintro ⟨i, hi | hi, hw⟩
    · exact Or.inl ⟨i,hi,hw⟩
    · exact Or.inr ⟨i,hi,hw⟩
  · rintro (⟨i, hi, hw⟩ | ⟨i, hi, hw⟩)
    · exact ⟨i,Or.inl hi,hw⟩
    · exact ⟨i,Or.inr hi,hw⟩

private theorem dim_submod (X : Finset V) (A : Matrix V V F) (T U : Finset V) :
    finrank F (generatorSpace X A (T ∪ U)) + finrank F (generatorSpace X A (T ∩ U)) ≤
      finrank F (generatorSpace X A T) + finrank F (generatorSpace X A U) := by
  have hle : generatorSpace X A (T ∩ U) ≤ generatorSpace X A T ⊓ generatorSpace X A U :=
    le_inf (generator_mono X A inter_subset_left) (generator_mono X A inter_subset_right)
  have heq := Submodule.finrank_sup_add_finrank_inf_eq (generatorSpace X A T)
    (generatorSpace X A U)
  rw [generator_union]
  exact (Nat.add_le_add_left (Submodule.finrank_mono hle) _).trans_eq heq

private def incl {T X : Finset V} (h : T ⊆ X) (v : T) : X := ⟨v.val,h v.property⟩

omit [DecidableEq V] in
private theorem incl_injective {T X : Finset V} (h : T ⊆ X) : Function.Injective (incl h) :=
  fun _ _ he => Subtype.ext (congrArg (fun i : X => i.val) he)

private noncomputable def coordSpace (X T : Finset V) (hT : T ⊆ X) :
    Submodule F (X → F) :=
  Submodule.span F (Set.range (fun i : T => Pi.basisFun F X (incl hT i)))

omit [DecidableEq V] in
private theorem coord_le (X : Finset V) (A : Matrix V V F) (T : Finset V) (hT : T ⊆ X) :
    coordSpace (F := F) X T hT ≤ generatorSpace X A T := by
  apply Submodule.span_le.mpr
  rintro w ⟨i,rfl⟩
  apply Submodule.subset_span
  exact ⟨incl hT i, i.property, Or.inl rfl⟩

private def outside (X T : Finset V) : (X → F) →ₗ[F] (↥(X \ T) → F) :=
  LinearMap.funLeft F F (incl sdiff_subset)

private theorem basis_restricted_zero {X T : Finset V} (i : X) (hi : i.val ∈ T) :
    outside (F := F) X T (Pi.basisFun F X i) = 0 := by
  funext j
  have hj : j.val ∉ T := (mem_sdiff.mp j.property).2
  have hne : (incl (sdiff_subset (s := X) (t := T)) j) ≠ i := by
    intro he
    exact hj ((congrArg (fun i : X => i.val) he).symm ▸ hi)
  simp [outside, Pi.basisFun_apply, Pi.single_eq_of_ne, hne]

private theorem kernel_eq_coord (X T : Finset V) (hT : T ⊆ X) :
    (outside (F := F) X T).ker = coordSpace X T hT := by
  apply le_antisymm
  · intro x hx
    have hex : x = ∑ i : X, x i • Pi.basisFun F X i := by
      simpa only [Pi.basisFun_repr] using ((Pi.basisFun F X).sum_repr x).symm
    rw [hex]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val ∈ T
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨⟨i.val,hi⟩, rfl⟩
    · have hxi : x i = 0 := by
        have h := congrFun (LinearMap.mem_ker.mp hx) (⟨i.val,mem_sdiff.mpr ⟨i.property,hi⟩⟩ : ↥(X \ T))
        exact h
      rw [hxi, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro w ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (basis_restricted_zero (incl hT i) i.property)

private noncomputable def cut (X : Finset V) (A : Matrix V V F) (T : Finset V) :
    Matrix T ↥(X \ T) F := A.submatrix Subtype.val Subtype.val

private noncomputable def reverseCut (X : Finset V) (A : Matrix V V F) (T : Finset V) :
    Matrix ↥(X \ T) T F := A.submatrix Subtype.val Subtype.val

private theorem restricted_map (X : Finset V) (A : Matrix V V F) (T : Finset V) (hT : T ⊆ X) :
    Submodule.map (outside (F := F) X T) (generatorSpace X A T) =
      Submodule.span F (Set.range (fun i : T => (reverseCut X A T).col i)) := by
  unfold generatorSpace
  rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, ⟨i, hi, hiw | hiw⟩, rfl⟩
    · rw [hiw, basis_restricted_zero i hi]
      exact Submodule.zero_mem _
    · rw [hiw]
      apply Submodule.subset_span
      exact ⟨⟨i.val,hi⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    exact ⟨fun j : X => A j.val i.val, ⟨incl hT i,i.property,Or.inr rfl⟩, rfl⟩

/-- Coordinate restriction has the indicated cut as its image and the chosen
coordinate subspace as its kernel. -/
private theorem dim_formula (X : Finset V) (A : Matrix V V F) (T : Finset V) (hT : T ⊆ X) :
    finrank F (generatorSpace X A T) = T.card + (cut X A (X \ T)).rank := by
  let L := outside (F := F) X T
  let W := generatorSpace X A T
  have hK : (L.comp W.subtype).ker = Submodule.comap W.subtype (coordSpace (F := F) X T hT) := by
    rw [←kernel_eq_coord X T hT, LinearMap.ker_comp]
  have hKdim : finrank F (coordSpace (F := F) X T hT) = T.card := by
    have hi : LinearIndependent F (fun i : T => Pi.basisFun F X (incl hT i)) :=
      (Pi.basisFun F X).linearIndependent.comp (incl hT) (incl_injective hT)
    rw [coordSpace, finrank_span_eq_card hi, Fintype.card_coe]
  have hL : finrank F (LinearMap.range (L.comp W.subtype)) = ((reverseCut X A T)).rank := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    change finrank F (Submodule.map (outside (F := F) X T) (generatorSpace X A T)) = _
    rw [restricted_map X A T hT, Matrix.rank_eq_finrank_span_cols]
  have hdiff : X \ (X \ T) = T := Finset.sdiff_sdiff_eq_self hT
  let equiv : ↥(X \ (X \ T)) ≃ ↥T :=
    { toFun := fun j => ⟨j.val, by simpa only [hdiff] using j.property⟩
      invFun := fun j => ⟨j.val, by simpa only [hdiff] using j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrank : (reverseCut X A T).rank = (cut X A (X \ T)).rank := by
    have hmat : (cut X A (X \ T)) = (reverseCut X A T).submatrix (Equiv.refl _) equiv := rfl
    rw [hmat,Matrix.rank_submatrix]
  have hspec := (L.comp W.subtype).finrank_range_add_finrank_ker
  rw [hK, (Submodule.comapSubtypeEquivOfLe (coord_le X A T hT)).finrank_eq, hKdim, hL, hrank] at hspec
  change _ = finrank F (generatorSpace X A T) at hspec
  omega

end PEqualNP.Outside.L_clb_245_aux


namespace PEqualNP.Outside.L_clb_245_aux

open Finset Module
variable {V F : Type} [DecidableEq V] [Field F]

/-- The two span dimensions count each chosen coordinate exactly once in total. -/
private noncomputable def cutDim (X : Finset V) (A : Matrix V V F) (T : Finset V) : ℤ :=
  (finrank F (generatorSpace X A T) : ℤ) +
    (finrank F (generatorSpace X A (X \ T)) : ℤ) - X.card

private theorem cutDim_formula (X : Finset V) (A : Matrix V V F) (T : Finset V) (hT : T ⊆ X) :
    cutDim X A T = ((cut X A T).rank : ℤ) + (cut X A (X \ T)).rank := by
  unfold cutDim
  have hDouble := congrArg (fun U : Finset V => (cut X A U).rank)
    (Finset.sdiff_sdiff_eq_self hT)
  rw [dim_formula X A T hT, dim_formula X A (X \ T) sdiff_subset, hDouble]
  have hcard := card_sdiff_add_card_eq_card hT
  omega

private theorem cutDim_symm (X : Finset V) (A : Matrix V V F) : Symmetric X (cutDim X A) := by
  intro T hT
  unfold cutDim
  rw [Finset.sdiff_sdiff_eq_self hT]
  omega

private theorem cutDim_submod (X : Finset V) (A : Matrix V V F) :
    SubmodularOn X (cutDim X A) := by
  intro T _ U _
  have ha := dim_submod X A T U
  have hb := dim_submod X A (X \ T) (X \ U)
  rw [← sdiff_inter_distrib_right, ← sdiff_union_distrib] at hb
  unfold cutDim
  omega

private theorem cutDim_empty (X : Finset V) (A : Matrix V V F) : cutDim X A ∅ = 0 := by
  have zero1 : cut X A ∅ = 0 := by
    ext i j
    exact (notMem_empty i.val i.property).elim
  have zero2 : cut X A (X \ ∅) = 0 := by
    ext i j
    exact ((mem_sdiff.mp j.property).2 (by simpa using (mem_sdiff.mp j.property).1)).elim
  rw [cutDim_formula X A ∅ (empty_subset _), zero1, zero2, Matrix.rank_zero, Matrix.rank_zero]
  rfl

theorem coordinateRankBound (F : Type) [Field F] (N : ℕ)
    (X : Finset (Fin N → Bool)) (A : Matrix (Fin N → Bool) (Fin N → Bool) F)
    (S : Finset (Fin N → Bool)) (hS : S ⊆ X) :
    let lam : Finset (Fin N → Bool) → ℕ := fun T =>
      Matrix.rank (A.submatrix (fun u : ↥T => u.val) (fun v : ↥(X \ T) => v.val))
    let Xi : Fin N → Finset (Fin N → Bool) := fun i => X.filter (fun x => x i = true)
    lam S + lam (X \ S) ≤ ∑ i, (lam (Xi i) + lam (X \ Xi i)) := by
  let Xi : Fin N → Finset (Fin N → Bool) := fun i => X.filter (fun x => x i = true)
  have hc := symmetricBound N X (fun i x => x i) (cutDim X A) (cutDim_symm X A)
    (cutDim_submod X A) (cutDim_empty X A)
    (fun a _ b _ heq => funext heq) S hS
  have hXi (i : Fin N) : cutDim X A (Xi i) =
      ((cut X A (Xi i)).rank : ℤ) + (cut X A (X \ Xi i)).rank :=
    cutDim_formula X A (Xi i) (Finset.filter_subset _ _)
  change cutDim X A S ≤ ∑ i, cutDim X A (Xi i) at hc
  rw [cutDim_formula X A S hS] at hc
  simp_rw [hXi] at hc
  change (cut X A S).rank + (cut X A (X \ S)).rank ≤
    ∑ i, ((cut X A (Xi i)).rank + (cut X A (X \ Xi i)).rank)
  exact_mod_cast hc

end PEqualNP.Outside.L_clb_245_aux

theorem PEqualNP.Outside.L_clb_245 : ∀ (F : Type) [Field F] (N : ℕ) (X : Finset (Fin N → Bool)) (A : Matrix (Fin N → Bool) (Fin N → Bool) F) (S : Finset (Fin N → Bool)), S ⊆ X → let lam : Finset (Fin N → Bool) → ℕ := fun T => Matrix.rank (A.submatrix (fun u : ↥T => u.val) (fun v : ↥(X \ T) => v.val)); let Xi : Fin N → Finset (Fin N → Bool) := fun i => X.filter (fun x => x i = true); lam S + lam (X \ S) ≤ Finset.univ.sum (fun i : Fin N => lam (Xi i) + lam (X \ Xi i)) :=
  PEqualNP.Outside.L_clb_245_aux.coordinateRankBound
