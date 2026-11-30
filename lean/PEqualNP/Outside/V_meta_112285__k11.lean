import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112285__k11_aux.General

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s' : ℕ, s' + 1 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨s', hs, h'⟩ := gate_elim_one n _ b s hdep' hnc' hg
  refine ⟨s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

end PEqualNP.Outside.V_meta_112285__k11_aux.General

namespace PEqualNP.Outside.V_meta_112285__k11_aux.Elimination
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end PEqualNP.Outside.V_meta_112285__k11_aux.Elimination

namespace PEqualNP.Outside.V_meta_112285__k11_aux.Elimination
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end PEqualNP.Outside.V_meta_112285__k11_aux.Elimination

namespace PEqualNP.Outside.V_meta_112285__k11_aux.Elimination
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_112285__k11_aux.Elimination

namespace PEqualNP.Outside.V_meta_112285__k11_aux.Elimination
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def par (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)

theorem par_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.snoc y b) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  generalize (∑ i : Fin n, if y i = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]

theorem par_lower : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s →
      2 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    have hdep : ∃ x : Fin (n + 1 + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c)
          (Function.update x (Fin.last (n + 1)) (!x (Fin.last (n + 1))))
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) x := by
      refine ⟨Fin.snoc (fun _ => false) false, ?_⟩
      simp only [Fin.snoc_last, Fin.update_snoc_last, par_snoc]
      simp
    have hnc : ∀ b : Bool, ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b)
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y' b) := by
      intro b
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    obtain ⟨b, s', hs, h'⟩ := gate_elim_two (n + 1) _ s hdep hnc h
    have e : (fun y : Fin (n + 1) → Bool =>
          (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b))
        = fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) (xor b c) := by
      funext y
      show xor (par (n + 1 + 1) (Fin.snoc y b)) c = _
      rw [par_snoc]
      cases par (n + 1) y <;> cases b <;> cases c <;> rfl
    rw [e] at h'
    have := ih _ _ h'
    omega

theorem parity_lower : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    2 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have := par_lower n false s h'
    omega

end PEqualNP.Outside.V_meta_112285__k11_aux.Elimination

namespace PEqualNP.Outside.V_meta_112285__k11_aux.Elimination
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x

def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)

theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this

theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)

theorem statAt_length (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1 := by
  simp [statAt]

theorem statAt_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_same]

theorem statAt_above (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_succAbove]

theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool))
      (statAt n i b, []) := by
  refine ⟨by simp [statAt], ?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [statAt_at, getD_ofFn, Fin.insertNth_apply_same]
      exact ⟨trivial, rfl⟩
    · rw [statAt_above, getD_ofFn, Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k : ℕ) < n + 0
        have := k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j, hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)

theorem stF_self (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b i = Stat.const b := by
  show (elim n gs (statAt n i b, [])).1.getD i (Stat.const false) = _
  rw [elim_getD n i _ gs _ (by
    show (i : ℕ) < (statAt n i b).length
    rw [statAt_length]; exact i.isLt)]
  exact statAt_at n i b

theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

theorem elim_split_getD (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elimStep n (elim n pre acc) g).1.getD a d := by
  rw [elim_append, elim_cons, elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append, elim_fst_len, List.length_singleton]; omega)]

theorem elim_split_getD_lt (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d := by
  rw [elim_split_getD n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact getD_snoc_ne _ _ _ _ (by rw [elim_fst_len]; omega)

theorem const_of_read (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hg : NOk g) (a : ℕ) (ha : a ∈ g.inputs)
    (hlt : a < acc.1.length + p)
    (hc : (elim n gs acc).1.getD a (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  rw [elim_split_getD_lt n pre g post acc a _ hlt] at hc
  obtain ⟨c, hc'⟩ := elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [elim_split_getD n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'

theorem elim_count (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
    (∀ g ∈ gs, NOk g) → ∀ S : Finset ℕ,
    (∀ p ∈ S, ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, a < acc.1.length + p ∧
        ∃ c, (elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g, hg, _⟩ := hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep : elim n (gs ++ [g]) acc = elimStep n (elim n gs acc) g := by
      rw [elim_append]; rfl
    have hpre : ∀ (a : ℕ) (d : Stat), a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
      fun a d h => elim_split_getD_lt n gs g [] acc a d h
    have hok' : ∀ g' ∈ gs, NOk g' := fun g' h => hok g' (List.mem_append_left _ h)
    have ih' := ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.1 hp
      obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS p hpS
      have hpl : p < gs.length := by
        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append, List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g', hg', a, ha, hlt, c, hc⟩)
    rw [hstep, List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ S
    · obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS _ hin
      have hgg : g' = g := by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2 := elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard := Finset.card_erase_of_mem hin
      have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hin⟩
      omega
    · have h2 : (elimStep n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega

theorem supp_B (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) : ∀ gs : List Gate,
    (∀ p g, gs[p]? = some g → ¬ B (m + p) → ∀ a ∈ g.inputs, ¬ B a) →
    ∀ j, ¬ B j → i ∉ (suppsFrom gs (inputSupps m)).getD j ∅ := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ j hj
    show i ∉ (inputSupps m).getD j ∅
    by_cases hlt : j < m
    · rw [inputSupps_getD m j hlt, Finset.mem_singleton]
      intro e
      apply hj
      have e' : (i : ℕ) = j := congrArg Fin.val e
      rw [← e']; exact hi
    · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
  | append_singleton gs g ih =>
    intro h j hj
    have ih' := ih (fun p g' hp => h p g' (by
      obtain ⟨hpl, _⟩ := List.getElem?_eq_some_iff.1 hp
      rw [List.getElem?_append_left hpl]; exact hp))
    have hs : suppsFrom (gs ++ [g]) (inputSupps m) = suppsFrom gs (inputSupps m)
        ++ [gateSupp (suppsFrom gs (inputSupps m)) g] := by
      rw [suppsFrom_append]; rfl
    have hl : (suppsFrom gs (inputSupps m)).length = m + gs.length := by
      rw [length_suppsFrom]; simp [inputSupps]
    rw [hs]
    by_cases hjl : j = m + gs.length
    · subst hjl
      rw [getD_snoc_len _ _ _ _ hl]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp _ g _).1 hmem
      exact ih' a (h gs.length g List.getElem?_concat_length hj a ha) hia
    · rw [getD_snoc_ne _ _ _ _ (by rw [hl]; exact hjl)]
      exact ih' j hj

theorem exists_reader (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) (gs : List Gate) (o : ℕ)
    (ho : ¬ B o) (hdep : i ∈ (suppsFrom gs (inputSupps m)).getD o ∅) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (m + p) ∧ ∃ a ∈ g.inputs, B a := by
  by_contra hno
  exact supp_B m i B hi gs
    (fun p g hp hB a ha hBa => hno ⟨p, g, hp, hB, a, ha, hBa⟩) o ho hdep

theorem agree_except (k : ℕ) (gs : List Gate) : ∀ w w' : List Bool,
    (∀ g ∈ gs, k ∉ g.inputs) → w.length = w'.length →
    (∀ j, j ≠ k → w.getD j false = w'.getD j false) →
    ∀ j, j ≠ k → (wiresFrom gs w).getD j false = (wiresFrom gs w').getD j false := by
  induction gs with
  | nil => intro w w' _ _ h; exact h
  | cons g gs ih =>
    intro w w' hno hl h
    have hno' := hno g List.mem_cons_self
    have e : (g.inputs.map fun i => w.getD i false) = g.inputs.map fun i => w'.getD i false :=
      List.map_congr_left (fun a ha => h a (fun e => hno' (e ▸ ha)))
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
      (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) (by simp [hl])
    intro j hj
    by_cases hjl : j = w.length
    · rw [hjl, getD_snoc_eq, hl, getD_snoc_eq, e]
    · rw [getD_snoc_ne _ _ _ _ hjl, getD_snoc_ne _ _ _ _ (by omega)]
      exact h j hj

def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c

theorem three_count (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p1, p2, p3} (by
    intro p hp
    have hR : RC n gs i b p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  have hcard : ({p1, p2, p3} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩
  rw [hcard] at hcount
  simpa using hcount

theorem three_core (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c)
    (g0 : Gate) (h0 : gs[0]? = some g0) (i : Fin (n + 1)) (hi0 : (i : ℕ) ∈ g0.inputs)
    (halt : (∀ c, ∃ b, stF n gs i b (n + 1) = Stat.const c) ∨
      ∃ p' g', p' ≠ 0 ∧ gs[p']? = some g' ∧ (i : ℕ) ∈ g'.inputs) :
    ∃ b, (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hnok := clean_nok _ gs hcl
  have hxi : ∀ b, stF n gs i b i = Stat.const b := stF_self n gs i
  have hrd : ∀ (b : Bool) (p : ℕ) (g : Gate) (a : ℕ), gs[p]? = some g → a ∈ g.inputs →
      stF n gs i b a = Stat.const (fixBit g) → ∃ c, stF n gs i b (n + 1 + p) = Stat.const c := by
    intro b p g a hp ha hc
    have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
    have := const_of_read n gs (statAt n i b, []) p g hp (hnok g (List.mem_of_getElem? hp)) a ha
      (by rw [hL]; exact (hcl p g hp).lt a ha) hc
    rw [hL] at this
    exact this
  have hg0c : ∃ c0, stF n gs i (fixBit g0) (n + 1) = Stat.const c0 :=
    hrd (fixBit g0) 0 g0 i h0 hi0 (hxi _)
  have hox : o ≠ i := fun e => hout i false false (by rw [e]; exact hxi false)
  have ho0 : o ≠ n + 1 := by
    intro e
    obtain ⟨c0, h⟩ := hg0c
    exact hout i (fixBit g0) c0 (by rw [e]; exact h)
  have R0 : ∀ b, RC n gs i b 0 := fun b => ⟨g0, h0, i, hi0, b, hxi b⟩
  obtain ⟨p, g2, hp, hBp, a, ha, hBa⟩ := exists_reader (n + 1) i
    (fun a => a = i ∨ a = n + 1) (Or.inl rfl) gs o
    (fun h => h.elim hox ho0) (hsupp i)
  have hp0 : p ≠ 0 := fun e => hBp (Or.inr (by omega))
  have ha2 : ∃ c, stF n gs i (fixBit g0) a = Stat.const c := by
    rcases hBa with h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c

  have third : ∀ (b c2 : Bool), stF n gs i b (n + 1 + p) = Stat.const c2 →
      ∃ p3 g3, gs[p3]? = some g3 ∧ p3 ≠ 0 ∧ p3 ≠ p ∧
        ∃ a3 ∈ g3.inputs, a3 = (i : ℕ) ∨ a3 = n + 1 ∨ a3 = n + 1 + p := by
    intro b c2 hc2
    obtain ⟨p3, g3, hp3, hB3, a3, ha3, hBa3⟩ := exists_reader (n + 1) i
      (fun a => a = i ∨ a = n + 1 ∨ a = n + 1 + p) (Or.inl rfl) gs o
      (fun h => by
        rcases h with h | h | h
        · exact hox h
        · exact ho0 h
        · exact hout i b c2 (by rw [h]; exact hc2)) (hsupp i)
    exact ⟨p3, g3, hp3, fun e => hB3 (Or.inr (Or.inl (by omega))),
      fun e => hB3 (Or.inr (Or.inr (by omega))), a3, ha3, hBa3⟩
  by_cases hc2 : ∃ c, stF n gs i (fixBit g0) (n + 1 + p) = Stat.const c
  · obtain ⟨c2, hc2⟩ := hc2
    obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g0) c2 hc2
    refine ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
      (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
    rcases hBa3 with h | h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c
    · exact ⟨c2, by rw [h]; exact hc2⟩
  · by_cases hx : (i : ℕ) ∈ g2.inputs
    · obtain ⟨c2, hc2'⟩ := hrd (fixBit g2) p g2 i hp hx (hxi _)
      obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g2) c2 hc2'
      rcases hBa3 with h | h | h
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, fixBit g2, by rw [h]; exact hxi _⟩⟩
      · exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩
          ⟨g3, hp3, a3, ha3, by rw [h]; exact hg0c⟩⟩
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, c2, by rw [h]; exact hc2'⟩⟩
    · have ha' : a = n + 1 := by
        rcases hBa with h | h
        · exact absurd (h ▸ ha) hx
        · exact h
      rw [ha'] at ha
      rcases halt with hG | ⟨p', g', hp'0, hp', hx'⟩
      · obtain ⟨b, hb⟩ := hG (fixBit g2)
        obtain ⟨c2, hc2'⟩ := hrd b p g2 (n + 1) hp ha hb
        obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third b c2 hc2'
        refine ⟨b, three_count n gs hcl i b 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, n + 1, ha, _, hb⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
        rcases hBa3 with h | h | h
        · exact ⟨b, by rw [h]; exact hxi _⟩
        · exact ⟨fixBit g2, by rw [h]; exact hb⟩
        · exact ⟨c2, by rw [h]; exact hc2'⟩
      · have hpp : p ≠ p' := by
          intro e
          rw [← e, hp] at hp'
          exact hx (Option.some.inj hp' ▸ hx')
        exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p' (Ne.symm hp0)
          (Ne.symm hp'0) hpp (R0 _) ⟨g2, hp, n + 1, ha, hg0c⟩
          ⟨g', hp', i, hx', _, hxi _⟩⟩

theorem stat_first (n : ℕ) (gs : List Gate) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b (n + 1) = (simplify g0.op n
      (g0.inputs.map fun a => (statAt n i b).getD a (Stat.const false))).2 := by
  obtain ⟨pre, post, rfl, hpre⟩ := split_at gs 0 g0 h0
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero hpre
  subst hnil
  show (elim n ([] ++ g0 :: post) (statAt n i b, [])).1.getD (n + 1) (Stat.const false) = _
  rw [elim_split_getD n [] g0 post _ (n + 1) _ (by
    show n + 1 ≤ (statAt n i b).length + 0
    rw [statAt_length])]
  exact getD_snoc_len (statAt n i b) _ _ _ (statAt_length n i b)

theorem first_any (n : ℕ) (gs : List Gate) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i : Fin (n + 1))
    (hshape : (g0.op = GateOp.not ∧ g0.inputs = [(i : ℕ)]) ∨
      ((g0.op = GateOp.and ∨ g0.op = GateOp.or) ∧ g0.inputs = [(i : ℕ), (i : ℕ)])) :
    ∀ c, ∃ b, stF n gs i b (n + 1) = Stat.const c := by
  intro c
  rcases hshape with ⟨hop, hin⟩ | ⟨hop | hop, hin⟩
  · refine ⟨!c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpNot]
  · refine ⟨c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpAnd]
  · refine ⟨c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpOr]

theorem single_reader (n : ℕ) (gs : List Gate) (o : ℕ) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i k : Fin (n + 1)) (hik : k ≠ i) (hop : g0.op = GateOp.and ∨ g0.op = GateOp.or)
    (hin : g0.inputs = [(i : ℕ), (k : ℕ)]) (hoi : o ≠ i)
    (hno : ∀ p' g', gs[p']? = some g' → p' ≠ 0 → (i : ℕ) ∉ g'.inputs)
    (hdep : ∀ u : Fin (n + 1) → Bool,
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false) : False := by
  obtain ⟨pre, post, rfl, hpre⟩ := split_at gs 0 g0 h0
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero hpre
  subst hnil
  have hno' : ∀ g ∈ post, (i : ℕ) ∉ g.inputs := by
    intro g hg
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
    exact hno (q + 1) g (by simpa using hq) (by omega)
  let u : Fin (n + 1) → Bool := fun j => if j = k then fixBit g0 else false
  have huk : u k = fixBit g0 := by simp [u]
  have hu'k : Function.update u i (!u i) k = fixBit g0 := by
    rw [Function.update_of_ne hik]; exact huk
  apply hdep u
  show (wiresFrom post (List.ofFn (Function.update u i (!u i)) ++
      [g0.op.eval (g0.inputs.map fun a => (List.ofFn (Function.update u i (!u i))).getD a false)])).getD
        o false
    = (wiresFrom post (List.ofFn u ++
      [g0.op.eval (g0.inputs.map fun a => (List.ofFn u).getD a false)])).getD o false
  apply agree_except i post _ _ hno' (by simp) ?_ o hoi
  intro j hj
  by_cases hjl : j = n + 1
  · rw [hjl, getD_snoc_len _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp), hin]
    simp only [List.map_cons, List.map_nil, getD_ofFn, huk, hu'k]
    rcases hop with hop | hop
    · have hf : fixBit g0 = false := by simp [fixBit, hop]
      rw [hop, hf]; simp [GateOp.eval]
    · have hf : fixBit g0 = true := by simp [fixBit, hop]
      rw [hop, hf]; simp [GateOp.eval]
  · rw [getD_snoc_ne _ _ _ _ (by simpa using hjl), getD_snoc_ne _ _ _ _ (by simpa using hjl)]
    by_cases hlt : j < n + 1
    · have e1 : (List.ofFn (Function.update u i (!u i))).getD j false
          = Function.update u i (!u i) ⟨j, hlt⟩ := getD_ofFn (n + 1) _ false ⟨j, hlt⟩
      have e2 : (List.ofFn u).getD j false = u ⟨j, hlt⟩ := getD_ofFn (n + 1) _ false ⟨j, hlt⟩
      rw [e1, e2]
      exact Function.update_of_ne (fun e => hj (congrArg Fin.val e)) _ _
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem three_saved (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c) :
    ∃ (i : Fin (n + 1)) (b : Bool),
      (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅ := by
    intro i
    by_contra hns
    refine hdep i (fun _ => false) ?_
    exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
      (agree_inputs _ _)).2.2 o (by
        intro k hk
        have : k ≠ i := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
  have hoi : ∀ i : Fin (n + 1), o ≠ i :=
    fun i e => hout i false false (by rw [e]; exact stF_self n gs i false)
  have hg0 : ∃ g0, gs[0]? = some g0 := by
    cases gs with
    | nil =>
      exfalso
      obtain ⟨p, g, hp, _⟩ := exists_reader (n + 1) 0 (fun a => a = ((0 : Fin (n + 1)) : ℕ)) rfl
        [] o (hoi 0) (hsupp 0)
      simp at hp
    | cons g _ => exact ⟨g, rfl⟩
  obtain ⟨g0, h0⟩ := hg0
  rcases hcl 0 g0 h0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
      (by rw [hin]; exact List.mem_cons_self)
      (Or.inl (first_any n gs g0 h0 ⟨j, hj⟩ (Or.inl ⟨hop, hin⟩)))
    exact ⟨⟨j, hj⟩, b, hb⟩
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
        (by rw [hin]; exact List.mem_cons_self)
        (Or.inl (first_any n gs g0 h0 ⟨j, hj⟩ (Or.inr ⟨hop, hin⟩)))
      exact ⟨⟨j, hj⟩, b, hb⟩
    · by_cases hr : ∃ p' g', p' ≠ 0 ∧ gs[p']? = some g' ∧ j ∈ g'.inputs
      · obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
          (by rw [hin]; exact List.mem_cons_self) (Or.inr hr)
        exact ⟨⟨j, hj⟩, b, hb⟩
      · exfalso
        exact single_reader n gs o g0 h0 ⟨j, hj⟩ ⟨k, hk⟩
          (fun e => hjk (congrArg Fin.val e).symm) hop hin (hoi ⟨j, hj⟩)
          (fun p' g' hp' hp0 hx => hr ⟨p', g', hp0, hp', hx⟩) (hdep ⟨j, hj⟩)

theorem par_insertNth (n : ℕ) (i : Fin (n + 1)) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.insertNth i b y : Fin (n + 1) → Bool) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  generalize (∑ k : Fin n, if y k = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]

theorem par_flip (n : ℕ) (i : Fin (n + 1)) (u : Fin (n + 1) → Bool) :
    par (n + 1) (Function.update u i (!u i)) = !par (n + 1) u := by
  have key : ∀ (x : Bool) (p : Fin n → Bool),
      par (n + 1) (Function.update (Fin.insertNth i x p : Fin (n + 1) → Bool) i (!x))
        = !par (n + 1) (Fin.insertNth i x p : Fin (n + 1) → Bool) := by
    intro x p
    rw [Fin.update_insertNth, par_insertNth, par_insertNth]
    cases par n p <;> cases x <;> rfl
  have := key (u i) (Fin.removeNth i u)
  rw [Fin.insertNth_self_removeNth] at this
  exact this

theorem clean_step (n : ℕ) (c : Bool) (s : ℕ)
    (h : HasClean (n + 1 + 1) (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) s) :
    ∃ (c' : Bool) (s' : ℕ), s' + 3 ≤ s ∧
      HasClean (n + 1) (fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) c') s' := by
  obtain ⟨gs, o, hcl, hsz, hev⟩ := h
  have hev' : ∀ x : Fin (n + 1 + 1) → Bool,
      (wiresFrom gs (List.ofFn x)).getD o false = xor (par (n + 1 + 1) x) c := hev
  have hok : ∀ g ∈ gs, Ok g := fun g hg => (clean_nok _ gs hcl g hg).1
  have hinv : ∀ (i : Fin (n + 1 + 1)) (b : Bool) (y : Fin (n + 1) → Bool),
      Inv (n + 1) (List.ofFn y)
        (wiresFrom gs (List.ofFn (Fin.insertNth i b y : Fin (n + 1 + 1) → Bool)))
        (elim (n + 1) gs (statAt (n + 1) i b, [])) :=
    fun i b y => inv_elim (n + 1) _ (by simp) gs _ _ hok (inv_at (n + 1) i b y)
  have hval : ∀ (i : Fin (n + 1 + 1)) (b : Bool) (y : Fin (n + 1) → Bool),
      (stF (n + 1) gs i b o).val (wiresFrom (elim (n + 1) gs (statAt (n + 1) i b, [])).2
        (List.ofFn y)) = xor (par (n + 1) y) (xor b c) := by
    intro i b y
    have := ((hinv i b y).2 o).2
    rw [hev', par_insertNth, Bool.xor_assoc] at this
    exact this
  have hout : ∀ (i : Fin (n + 1 + 1)) (b c' : Bool), stF (n + 1) gs i b o ≠ Stat.const c' := by
    intro i b c' hst
    have h1 := hval i b (Fin.snoc (fun _ => false) false)
    have h2 := hval i b (Fin.snoc (fun _ => false) true)
    rw [hst] at h1 h2
    have e := h1.symm.trans h2
    rw [par_snoc, par_snoc] at e
    revert e
    cases par n (fun _ => false) <;> cases b <;> cases c <;> simp
  have hdep : ∀ (i : Fin (n + 1 + 1)) (u : Fin (n + 1 + 1) → Bool),
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false := by
    intro i u
    rw [hev', hev', par_flip]
    cases par (n + 1 + 1) u <;> cases c <;> simp
  obtain ⟨i, b, hb⟩ := three_saved (n + 1) gs hcl o hdep hout
  cases hst : stF (n + 1) gs i b o with
  | const c' => exact absurd hst (hout i b c')
  | wire j =>
    refine ⟨xor b c, (elim (n + 1) gs (statAt (n + 1) i b, [])).2.length, by omega,
      (elim (n + 1) gs (statAt (n + 1) i b, [])).2, j, ?_, le_refl _, ?_⟩
    · exact clean_elim (n + 1) (List.ofFn fun _ : Fin (n + 1) => false) (by simp) gs _ _ hok
        (inv_at (n + 1) i b _) (by intro p g hp; simp at hp)
    · intro y
      have := hval i b y
      rw [hst] at this
      exact this

theorem par_lower3 : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasClean (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s → 3 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    obtain ⟨c', s', hs, h'⟩ := clean_step n c s h
    have := ih c' s' h'
    omega

theorem parity_lower3 : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    3 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have hnc : ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y
          ≠ (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y' := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    have := par_lower3 n false s (clean_of (n + 1) _ s hnc h')
    omega

end PEqualNP.Outside.V_meta_112285__k11_aux.Elimination

namespace PEqualNP.Outside.V_meta_112285__k11_aux.Elimination
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false

theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩

theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm

theorem vl_congr {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) (h : ∀ a ∈ g.inputs, vl gs u a = vl gs u' a) :
    vl gs u (k + p) = vl gs u' (k + p) := by
  rw [vl_gate gs hcl u p g hp, vl_gate gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h

theorem vl_abs {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (w : ℕ)
    (hw : w ∈ g.inputs) (hv : vl gs u w = fixBit g) : vl gs u (k + p) = fixBit g := by
  rw [vl_gate gs hcl u p g hp]
  rcases hop with h | h
  · have hf : fixBit g = false := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id = false
    rw [List.all_eq_false]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
  · have hf : fixBit g = true := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id = true
    rw [List.any_eq_true]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩

theorem agree_B {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool)
    (B : ℕ → Prop) (L : ℕ) (hin : ∀ j, j < k → ¬ B j → vl gs u j = vl gs u' j)
    (hstep : ∀ p g, gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs, B a) →
      (∀ j, j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)) :
    ∀ j, j < L → ¬ B j → vl gs u j = vl gs u' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjL hB
    by_cases hjk : j < k
    · exact hin j hjk hB
    · obtain ⟨p, rfl⟩ : ∃ p, j = k + p := ⟨j - k, by omega⟩
      cases hp : gs[p]? with
      | none =>
        have hlen : gs.length ≤ p := List.getElem?_eq_none_iff.1 hp
        have h1 : ∀ v : Fin k → Bool, vl gs v (k + p) = false := by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
        rw [h1, h1]
      | some g =>
        by_cases hr : ∃ a ∈ g.inputs, B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha =>
            ih a ((hcl p g hp).lt a ha) (by have := (hcl p g hp).lt a ha; omega)
              (fun hBa => hr ⟨a, ha, hBa⟩))

theorem takes {k : ℕ} (gs : List Gate)
    (hM1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin k → Bool, vl gs u (k + p) = c)
    (w : ℕ) (hw : w < k + gs.length) (c : Bool) : ∃ u : Fin k → Bool, vl gs u w = c := by
  by_cases hwk : w < k
  · exact ⟨fun _ => c, by rw [vl_input gs _ w hwk]⟩
  · obtain ⟨p, rfl⟩ : ∃ p, w = k + p := ⟨w - k, by omega⟩
    have hpl : p < gs.length := by omega
    by_contra hno
    apply hM1 p gs[p] (List.getElem?_eq_getElem hpl) (!c)
    intro u
    have h := fun h => hno ⟨u, h⟩
    revert h
    cases vl gs u (k + p) <;> cases c <;> simp

theorem gate_eq {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? = some g)
    (h' : gs[q]? = some g') (e : p = q) : g = g' := by
  subst e
  rw [h] at h'
  exact Option.some.inj h'

theorem two_inputs {m : ℕ} {g : Gate} (hg : CleanGate m g) (a b w : ℕ) (ha : a ∈ g.inputs)
    (hb : b ∈ g.inputs) (hab : a ≠ b) (hw : w ∈ g.inputs) : w = a ∨ w = b := by
  rcases hg with ⟨_, j, _, hin⟩ | ⟨_, j, k, _, _, hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega

theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (clean_nok _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h

theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]

theorem drop_const (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc

abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y

def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2

def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c, stF n gs i b a = Stat.const c

theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b, [])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b y)

theorem st_val_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm

theorem st_val_wire (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm

theorem st_other (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (X : Fin (n + 1))
    (h : X ≠ i) : ∃ k, k < n ∧ stF n gs i b X = Stat.wire k := by
  rcases Fin.eq_self_or_eq_succAbove i X with e | ⟨k, e⟩
  · exact absurd e h
  · refine ⟨k, k.isLt, ?_⟩
    rw [e]
    show (elim n gs (statAt n i b, [])).1.getD (i.succAbove k) (Stat.const false) = _
    rw [elim_getD n _ _ gs _ (by
      show ((i.succAbove k : Fin (n + 1)) : ℕ) < (statAt n i b).length
      rw [statAt_length]; exact (i.succAbove k).isLt)]
    exact statAt_above n i b k

theorem st_gate (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ t, stF n gs i b (n + 1 + p)
      = (simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2 := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  refine ⟨(elim n pre (statAt n i b, [])).2.length, ?_⟩
  have e1 : stF n (pre ++ g :: post) i b (n + 1 + pre.length)
      = (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false) :=
    elim_split_getD n pre g post _ _ _ (by rw [hL])
  have e2 : (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      = (simplify g.op (n + (elim n pre (statAt n i b, [])).2.length)
          (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))).2 :=
    getD_snoc_len _ _ _ _ (by rw [elim_fst_len, hL])
  have e3 : (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre ++ g :: post) i b) :=
    List.map_congr_left (fun a ha =>
      (elim_split_getD_lt n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1, e2, e3]

theorem three_at (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c)
    (p0 : Nat) (g0 : Gate) (h0 : gs[p0]? = some g0) (i : Fin (n + 1)) (hi0 : (i : ℕ) ∈ g0.inputs)
    (halt : (∀ c, ∃ b, stF n gs i b (n + 1 + p0) = Stat.const c) ∨
      ∃ p' g', p' ≠ p0 ∧ gs[p']? = some g' ∧ (i : ℕ) ∈ g'.inputs) :
    ∃ b, (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hnok := clean_nok _ gs hcl
  have hxi : ∀ b, stF n gs i b i = Stat.const b := stF_self n gs i
  have hrd : ∀ (b : Bool) (p : ℕ) (g : Gate) (a : ℕ), gs[p]? = some g → a ∈ g.inputs →
      stF n gs i b a = Stat.const (fixBit g) → ∃ c, stF n gs i b (n + 1 + p) = Stat.const c := by
    intro b p g a hp ha hc
    have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
    have := const_of_read n gs (statAt n i b, []) p g hp (hnok g (List.mem_of_getElem? hp)) a ha
      (by rw [hL]; exact (hcl p g hp).lt a ha) hc
    rw [hL] at this
    exact this
  have hg0c : ∃ c0, stF n gs i (fixBit g0) (n + 1 + p0) = Stat.const c0 :=
    hrd (fixBit g0) p0 g0 i h0 hi0 (hxi _)
  have hox : o ≠ i := fun e => hout i false false (by rw [e]; exact hxi false)
  have ho0 : o ≠ n + 1 + p0 := by
    intro e
    obtain ⟨c0, h⟩ := hg0c
    exact hout i (fixBit g0) c0 (by rw [e]; exact h)
  have R0 : ∀ b, RC n gs i b p0 := fun b => ⟨g0, h0, i, hi0, b, hxi b⟩
  obtain ⟨p, g2, hp, hBp, a, ha, hBa⟩ := exists_reader (n + 1) i
    (fun a => a = i ∨ a = n + 1 + p0) (Or.inl rfl) gs o
    (fun h => h.elim hox ho0) (hsupp i)
  have hp0 : p ≠ p0 := fun e => hBp (Or.inr (by omega))
  have ha2 : ∃ c, stF n gs i (fixBit g0) a = Stat.const c := by
    rcases hBa with h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c

  have third : ∀ (b c2 : Bool), stF n gs i b (n + 1 + p) = Stat.const c2 →
      ∃ p3 g3, gs[p3]? = some g3 ∧ p3 ≠ p0 ∧ p3 ≠ p ∧
        ∃ a3 ∈ g3.inputs, a3 = (i : ℕ) ∨ a3 = n + 1 + p0 ∨ a3 = n + 1 + p := by
    intro b c2 hc2
    obtain ⟨p3, g3, hp3, hB3, a3, ha3, hBa3⟩ := exists_reader (n + 1) i
      (fun a => a = i ∨ a = n + 1 + p0 ∨ a = n + 1 + p) (Or.inl rfl) gs o
      (fun h => by
        rcases h with h | h | h
        · exact hox h
        · exact ho0 h
        · exact hout i b c2 (by rw [h]; exact hc2)) (hsupp i)
    exact ⟨p3, g3, hp3, fun e => hB3 (Or.inr (Or.inl (by omega))),
      fun e => hB3 (Or.inr (Or.inr (by omega))), a3, ha3, hBa3⟩
  by_cases hc2 : ∃ c, stF n gs i (fixBit g0) (n + 1 + p) = Stat.const c
  · obtain ⟨c2, hc2⟩ := hc2
    obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g0) c2 hc2
    refine ⟨fixBit g0, three_count n gs hcl i (fixBit g0) p0 p p3 (Ne.symm hp0) (Ne.symm h30)
      (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
    rcases hBa3 with h | h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c
    · exact ⟨c2, by rw [h]; exact hc2⟩
  · by_cases hx : (i : ℕ) ∈ g2.inputs
    · obtain ⟨c2, hc2'⟩ := hrd (fixBit g2) p g2 i hp hx (hxi _)
      obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g2) c2 hc2'
      rcases hBa3 with h | h | h
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) p0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, fixBit g2, by rw [h]; exact hxi _⟩⟩
      · exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) p0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩
          ⟨g3, hp3, a3, ha3, by rw [h]; exact hg0c⟩⟩
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) p0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, c2, by rw [h]; exact hc2'⟩⟩
    · have ha' : a = n + 1 + p0 := by
        rcases hBa with h | h
        · exact absurd (h ▸ ha) hx
        · exact h
      rw [ha'] at ha
      rcases halt with hG | ⟨p', g', hp'0, hp', hx'⟩
      · obtain ⟨b, hb⟩ := hG (fixBit g2)
        obtain ⟨c2, hc2'⟩ := hrd b p g2 (n + 1 + p0) hp ha hb
        obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third b c2 hc2'
        refine ⟨b, three_count n gs hcl i b p0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, n + 1 + p0, ha, _, hb⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
        rcases hBa3 with h | h | h
        · exact ⟨b, by rw [h]; exact hxi _⟩
        · exact ⟨fixBit g2, by rw [h]; exact hb⟩
        · exact ⟨c2, by rw [h]; exact hc2'⟩
      · have hpp : p ≠ p' := by
          intro e
          rw [← e, hp] at hp'
          exact hx (Option.some.inj hp' ▸ hx')
        exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) p0 p p' (Ne.symm hp0)
          (Ne.symm hp'0) hpp (R0 _) ⟨g2, hp, n + 1 + p0, ha, hg0c⟩
          ⟨g', hp', i, hx', _, hxi _⟩⟩

end PEqualNP.Outside.V_meta_112285__k11_aux.Elimination

namespace PEqualNP.Outside.V_meta_112285__k11_aux.Elimination
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

theorem circuit_of_clean {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (h : HasClean n f s) : HasCircuitSize n f s := by
  obtain ⟨gs, o, hcl, hs, he⟩ := h
  exact ⟨⟨gs,o⟩, fun g hg => (clean_nok n gs hcl g hg).1, hs, he⟩

end PEqualNP.Outside.V_meta_112285__k11_aux.Elimination

namespace PEqualNP.Outside.V_meta_112285__k11_aux.Reader
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_112285__k11_aux.Elimination

lemma two_readers_save (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs)
    (i : Fin (n + 1)) (b : Bool) (p q : Nat) (hpq : p ≠ q)
    (hp : RC n gs i b p) (hq : RC n gs i b q) :
    (passG n gs i b).length + 2 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p, q} (by
    intro u hu
    have hR : RC n gs i b u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl u g hg).lt a ha)
  simpa [passG, hpq] using hcount

lemma restriction_count {n s : Nat} (gs : List Gate) (o : Nat) (hcl : CleanL (n + 1) gs)
    (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) (b : Bool)
    (he : ∀ x, (wiresFrom gs (List.ofFn x)).getD o false = f x)
    (hnc : ∃ y y', f (Fin.insertNth i b y) ≠ f (Fin.insertNth i b y'))
    (lower : ∀ t, HasCircuitSize n (fun y => f (Fin.insertNth i b y)) t → s ≤ t) :
    s ≤ (passG n gs i b).length := by
  have evalR (y : Fin n → Bool) :
      (stF n gs i b o).val (wiresFrom (passG n gs i b) (List.ofFn y)) =
        f (Fin.insertNth i b y) :=
    ((inv_stF n gs hcl i b y).2 o).2.trans (he _)
  have hOK : ∀ g ∈ gs, Ok g := fun g hg => (clean_nok _ gs hcl g hg).1
  cases hs : stF n gs i b o with
  | const c =>
    obtain ⟨x, y, hxy⟩ := hnc
    rw [hs] at evalR
    exact False.elim (hxy ((evalR x).symm.trans (evalR y)))
  | wire j =>
    apply lower
    apply circuit_of_clean
    refine ⟨passG n gs i b, j, ?_, le_rfl, ?_⟩
    · exact clean_elim n _ (by simp) gs _ _ hOK (inv_at n i b (fun _ => false))
        (by intro p g hp; simp at hp)
    · intro y
      have h := evalR y
      rw [hs] at h
      exact h

lemma support_of_change {n : Nat} (gs : List Gate) (o : Nat) (i : Fin n)
    (h : ∃ x : Fin n → Bool,
      (wiresFrom gs (List.ofFn (Function.update x i (!x i)))).getD o false ≠
        (wiresFrom gs (List.ofFn x)).getD o false) :
    i ∈ (suppsFrom gs (inputSupps n)).getD o ∅ := by
  by_contra hi
  obtain ⟨x, hx⟩ := h
  apply hx
  have hA := agree_wiresFrom (Function.update x i (!x i)) x gs _ _ _
    (agree_inputs (Function.update x i (!x i)) x)
  apply hA.2.2
  intro a ha
  have hh : a ≠ i := by
    intro e
    subst a
    contradiction
  exact Function.update_of_ne hh _ _

theorem tight_false_reader {n bound : Nat} (gs : List Gate) (o : Nat) (hcl : CleanL (n + 1) gs)
    (i : Fin (n + 1)) (hs : gs.length ≤ bound + 1)
    (hfloor : bound ≤ (passG n gs i false).length)
    (hdep : i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ c, stF n gs i false o ≠ Stat.const c) :
    ∃ (p : Nat) (g : Gate), gs[p]? = some g ∧ (i : Nat) ∈ g.inputs ∧ g.op = GateOp.or ∧
      ∀ (q : Nat) (h : Gate), gs[q]? = some h → (i : Nat) ∈ h.inputs → q = p := by
  have oi : o ≠ i := fun h => hout false (h ▸ stF_self n gs i false)
  obtain ⟨p, g, hp, _, a, ha, hai⟩ :=
    exists_reader (n + 1) i (fun x => x = i) rfl gs o oi hdep
  change a = i at hai
  subst a
  have rc_p : RC n gs i false p := ⟨g, hp, i, ha, false, stF_self n gs i false⟩
  have one : ∀ (q : Nat) (h : Gate), gs[q]? = some h → (i : Nat) ∈ h.inputs → q = p := by
    intro q h hq hi
    by_contra hn
    have hh := two_readers_save n gs hcl i false p q (Ne.symm hn) rc_p
      ⟨h, hq, i, hi, false, stF_self n gs i false⟩
    omega
  refine ⟨p, g, hp, ha, ?_, one⟩
  by_contra nor
  have hfix : fixBit g = false := by
    rcases hcl p g hp with h | h
    · simp [fixBit, h.1]
    · rcases h.1 with h | h
      · simp [fixBit, h]
      · exact False.elim (nor h)
  have hL : (statAt n i false, ([] : List Gate)).1.length = n + 1 := statAt_length n i false
  have hilt : (i : Nat) < (statAt n i false, ([] : List Gate)).1.length + p := by
    rw [hL]
    omega
  have hwire : (elim n gs (statAt n i false, [])).1.getD i (Stat.const false) =
      Stat.const (fixBit g) := by
    rw [hfix]
    exact stF_self n gs i false
  obtain ⟨c, houtp⟩ := const_of_read n gs (statAt n i false, []) p g hp
    (clean_nok _ gs hcl g (List.mem_of_getElem? hp)) i ha hilt hwire
  rw [hL] at houtp
  have houtp' : stF n gs i false (n + 1 + p) = Stat.const c := houtp
  have op : o ≠ n + 1 + p := fun h => hout c (h ▸ houtp')
  let B (x : Nat) := x = i ∨ x = n + 1 + p
  obtain ⟨q,h,hq,hno,w,hw,hwB⟩ :=
    exists_reader (n + 1) i B (Or.inl rfl) gs o (fun e => e.elim oi op) hdep
  have hqp : q ≠ p := fun e => hno (Or.inr (by rw [e]))
  have hconst : ∃ d, stF n gs i false w = Stat.const d := by
    rcases hwB with hw0 | hwq
    · exact ⟨false, hw0 ▸ stF_self n gs i false⟩
    · exact ⟨c, hwq ▸ houtp'⟩
  have hh := two_readers_save n gs hcl i false p q hqp.symm rc_p ⟨h,hq,w,hw,hconst⟩
  omega

end PEqualNP.Outside.V_meta_112285__k11_aux.Reader

namespace PEqualNP.Outside.V_meta_112285__k11_aux.Reader
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_112285__k11_aux.Elimination

theorem exists_semantic_clean {n cap : Nat} (f : (Fin n → Bool) → Bool)
    (hnc : ∃ u v, f u ≠ f v) (h : HasCircuitSize n f cap) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ cap ∧ o < n + gs.length ∧
      (∀ x, vl gs x o = f x) ∧
      (∀ p < gs.length, ∀ c : Bool, ¬ ∀ x : Fin n → Bool, vl gs x (n+p) = c) ∧
      (∀ p < gs.length, ∀ a < n + p, ¬ ∀ x : Fin n → Bool, vl gs x (n+p) = vl gs x a) := by
  classical
  have e : ∃ t, HasClean n f t := ⟨cap, clean_of n f cap hnc h⟩
  obtain ⟨gs,o,hcl,hlen,hev⟩ := Nat.find_spec e
  have hmin : ∀ t < Nat.find e, ¬ HasClean n f t := fun _ h => Nat.find_min e h
  have hc : ∃ (x y : Fin n → Bool), vl gs x o ≠ vl gs y o := by
    obtain ⟨x,y,hxy⟩ := hnc
    exact ⟨x,y,by simpa only [show ∀ x, vl gs x o = f x from hev] using hxy⟩
  have ho : o < n + gs.length := by
    by_contra! hno
    have hz (x : Fin n → Bool) : vl gs x o = false := by
      unfold vl
      apply List.getD_eq_default
      rw [length_wiresFrom]
      simpa using hno
    obtain ⟨x,y,hxy⟩ := hc
    exact hxy ((hz x).trans (hz y).symm)
  refine ⟨gs,o,hcl, hlen.trans (Nat.find_min' e (clean_of n f cap hnc h)), ho, hev, ?_, ?_⟩
  · intro p hp c hconst
    obtain ⟨gs',o',hc',hs',he'⟩ := drop_const n gs hcl o p c hp hconst hc
    exact hmin _ (by omega) ⟨gs',o',hc',le_rfl,fun x => (he' x).trans (hev x)⟩
  · intro p hp a ha hcopy
    obtain ⟨gs',o',hc',hs',he'⟩ := drop_alias n gs hcl o p a hp ha hcopy hc
    exact hmin _ (by omega) ⟨gs',o',hc',le_rfl,fun x => (he' x).trans (hev x)⟩

lemma agree_excluding (B : Nat → Prop) (gs : List Gate) :
    ∀ w w' : List Bool,
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ B a) → w.length = w'.length →
    (∀ j, ¬ B j → w.getD j false = w'.getD j false) →
    ∀ j, ¬ B j → (wiresFrom gs w).getD j false = (wiresFrom gs w').getD j false := by
  induction gs with
  | nil => intro w w' _ _ h; exact h
  | cons g gs ih =>
    intro w w' hno hl h
    have hs := hno g List.mem_cons_self
    have e : (g.inputs.map fun i => w.getD i false) = (g.inputs.map fun i => w'.getD i false) :=
      List.map_congr_left (fun a ha => h a (hs a ha))
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
      (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) (by simp [hl])
    intro j hj
    by_cases hjl : j = w.length
    · rw [hjl, getD_snoc_eq, hl, getD_snoc_eq, e]
    · rw [getD_snoc_ne _ _ _ _ hjl, getD_snoc_ne _ _ _ _ (by omega)]
      exact h j hj

theorem same_or_reader {n : Nat} (gs : List Gate) (o : Nat) (hcl : CleanL n gs)
    (i j : Fin n) (hij : i ≠ j) (p : Nat) (g : Gate) (hp : gs[p]? = some g)
    (hg : g.op = GateOp.or) (hi : (i : Nat) ∈ g.inputs) (hj : (j : Nat) ∈ g.inputs)
    (hun : ∀ q (h : Gate), gs[q]? = some h →
      ((i : Nat) ∈ h.inputs ∨ (j : Nat) ∈ h.inputs) → q = p)
    (ho : o ≠ i ∧ o ≠ j)
    (x y : Fin n → Bool) (hrest : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (hxi : x i = y j) (hxj : x j = y i) :
    vl gs x o = vl gs y o := by
  have hn : (i : Nat) ≠ j := fun e => hij (Fin.ext e)
  have hform : g.inputs = [(i : Nat), (j : Nat)] ∨ g.inputs = [(j : Nat), (i : Nat)] := by
    rcases hcl p g hp with h | h
    · have hn := h.1
      rw [hg] at hn
      cases hn
    · obtain ⟨_,a,b,_,_,hAB⟩ := h
      rw [hAB] at hi hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact False.elim (hn (hi.trans hj.symm))
      · exact Or.inl (by simp [hAB, ← hi, ← hj])
      · exact Or.inr (by simp [hAB, ← hi, ← hj])
      · exact False.elim (hn (hi.trans hj.symm))
  obtain ⟨pre,post,rfl,rfl⟩ := split_at gs p g hp
  let B (k : Nat) := k = i ∨ k = j
  have hpre : ∀ h ∈ pre, ∀ a ∈ Gate.inputs h, ¬ B a := by
    intro h hpre a ha hB
    obtain ⟨q,hq,rfl⟩ := List.getElem_of_mem hpre
    have hfound : (pre ++ g :: post)[q]? = some pre[q] := by
      rw [List.getElem?_append_left hq, List.getElem?_eq_getElem hq]
    have hqeq := hun q _ hfound (hB.elim (fun e => Or.inl (e ▸ ha)) (fun e => Or.inr (e ▸ ha)))
    omega
  have hpost : ∀ h ∈ post, ∀ a ∈ Gate.inputs h, ¬ B a := by
    intro h hpost a ha hB
    obtain ⟨q,hq,rfl⟩ := List.getElem_of_mem hpost
    have hfound : (pre ++ g :: post)[pre.length+1+q]? = some post[q] := by
      rw [List.getElem?_append_right (by omega)]
      rw [show pre.length + 1 + q - pre.length = q+1 by omega]
      simp [List.getElem?_eq_getElem hq]
    have hqeq := hun _ _ hfound (hB.elim (fun e => Or.inl (e ▸ ha)) (fun e => Or.inr (e ▸ ha)))
    omega
  have inputsAgree : ∀ a, ¬ B a → (List.ofFn x).getD a false = (List.ofFn y).getD a false := by
    intro a ha
    by_cases hlt : a < n
    · rw [List.getD_eq_getElem _ _ (by simpa using hlt),
        List.getD_eq_getElem _ _ (by simpa using hlt)]
      simpa using hrest ⟨a,hlt⟩
        (fun h => ha (Or.inl (congrArg Fin.val h)))
        (fun h => ha (Or.inr (congrArg Fin.val h)))
    · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]
  let w := wiresFrom pre (List.ofFn x)
  let w' := wiresFrom pre (List.ofFn y)
  have hw : w.length = w'.length := by simp [w,w',length_wiresFrom]
  have off : ∀ a, ¬ B a → w.getD a false = w'.getD a false :=
    agree_excluding B pre _ _ hpre (by simp) inputsAgree
  have evalGate : g.op.eval (g.inputs.map fun a => w.getD a false) =
      g.op.eval (g.inputs.map fun a => w'.getD a false) := by
    have rx (k : Fin n) : w.getD k false = x k := vl_input pre x k k.isLt
    have ry (k : Fin n) : w'.getD k false = y k := vl_input pre y k k.isLt
    rw [hg]
    rcases hform with e | e
    · rw [e]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id]
      change (w.getD i false || w.getD j false) = (w'.getD i false || w'.getD j false)
      rw [rx i, rx j, ry i, ry j, hxi, hxj]
      exact Bool.or_comm _ _
    · rw [e]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id]
      change (w.getD j false || w.getD i false) = (w'.getD j false || w'.getD i false)
      rw [rx i, rx j, ry i, ry j, hxi, hxj]
      exact Bool.or_comm _ _
  let z := g.op.eval (g.inputs.map fun a => w.getD a false)
  let z' := g.op.eval (g.inputs.map fun a => w'.getD a false)
  have postInput : ∀ a, ¬ B a → (w ++ [z]).getD a false = (w' ++ [z']).getD a false := by
    intro a ha
    by_cases he : a = w.length
    · rw [he, getD_snoc_eq, hw, getD_snoc_eq]
      exact evalGate
    · rw [getD_snoc_ne _ _ _ _ he, getD_snoc_ne _ _ _ _ (by omega)]
      exact off a ha
  have final := agree_excluding B post (w ++ [z]) (w' ++ [z']) hpost (by simp [hw]) postInput o
    (fun h => h.elim ho.1 ho.2)
  unfold vl
  rw [wiresFrom_append,wiresFrom_append]
  exact final

end PEqualNP.Outside.V_meta_112285__k11_aux.Reader

namespace PEqualNP.Outside.V_meta_112285__k11_aux.BaseA

def rowPairs : List (Nat × Nat) := [(1, 17), (2, 18), (3, 11), (3, 19), (4, 12), (4, 20), (5, 13), (5, 21), (6, 14), (6, 22), (7, 15), (7, 23), (8, 12), (8, 24), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (16, 17), (16, 18), (16, 20), (16, 24)]
def k : Nat := 24
def low : Nat := 16777215
def care : Nat := 281474976710655
def target : Nat := 281474959933440
def roots : List Nat := [21770333703373, 50917073096462, 75453717024752, 158283840090112, 273961668575232]
def samePositive : Array Nat := #[1048577, 2097154, 147460, 8, 4112, 4194336, 32832, 128, 262400, 512, 1024, 2048, 4112, 8396800, 147460, 32832, 65536, 147460, 262400, 524288, 1048577, 2097154, 4194336, 8396800]
def sameNegative : Array Nat := #[1, 2, 12, 12, 48, 48, 192, 192, 768, 768, 3072, 3072, 12288, 12288, 114688, 114688, 114688, 917504, 917504, 917504, 15728640, 15728640, 15728640, 15728640]

def unsigned (w : Nat) : Nat := low &&& (w ^^^ (w >>> k))
def signed (w : Nat) : Nat := (w >>> k) &&& (low ^^^ (w &&& low))

def union (p : Nat → Nat) (ws : List Nat) : Nat :=
  ws.foldl (fun soFar w => soFar ||| p w) 0

def uniqueMasks (ws : List Nat) : List Nat :=
  let sigs := ws.map signed
  let repeated := (sigs.foldl (fun (once, twice) w =>
    (once ||| w, twice ||| (once &&& w))) (0, 0)).2
  (sigs.map (fun w => w &&& (low ^^^ repeated))).filter (· != 0)

def findCommonAux (groups : Array Nat) (u v : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | fuel + 1 =>
      if u == 0 then none else
      let i := u.log2
      let vs := v &&& groups[i]!
      if vs == 0 then findCommonAux groups (u ^^^ (1 <<< i)) v fuel
      else some (i, vs.log2)

def findCommon (groups : Array Nat) (u v : Nat) : Option (Nat × Nat) :=
  findCommonAux groups u v k

def scoreWindow (u v : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let (i, j) ← findCommon samePositive u v
  let (p, q) ← findCommon sameNegative u v
  some (k + i, k + p, k + q, p, i, j)

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

def eval6 (a b c d e f v : Nat) : Nat :=
  value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

def rejectsPair (ws : List Nat) (u v : Nat) : Bool :=
  match scoreWindow u v with
  | none => false
  | some (a, b, c, d, e, f) =>
      (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f target

def pairAny (check : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | u :: us => us.any (check u) || pairAny check us

def rejects (ws : List Nat) : Bool :=
  pairAny (rejectsPair ws) (uniqueMasks ws)

def covers (fuel : Nat) (ws : List Nat) : Bool :=
  if ws.length == fuel + 1 then union signed ws == low && !rejects ws
  else union unsigned ws == low

def stateBlocks : Array Nat := #[
  0xfffffffff000ddbff9000ff02e4f0e0e0f0e13cccd01cccd4000000000000000000000000000000000000000000000000fffffffff000edbffa000ff02e4f0e0e0f0e13cccd01cccd4,
  0xfdbffbf00000cffff40ffff02e4f0e0e0f0e13cccd01cccd4000000000000000000000000000000000000000000000000f92aabf00000912001f1f0018ff5540ff00057dffd01cffd4000000000000000000000000000000000000f92aabf00000edbffa000ff08ff5540ff0002e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000000000000000fdbffbf000008ff5540ff00057dffd01cffd2e4f0e0e0f0e4000000000000000000000000000000000000000000000000f92aabf000008ff5540ff00057dffd01cffd2edf5e0e0f0e4000000000000000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe17cfcd01cfcd4000000000000000000000000000000000000000000000000fffffffff000cdbff0000ff02e4f0e0e0f0e13cccd01cccd4000000000000000000000000000000000000000000000000f92aabf00000a82002fe30028ff5540ff0006edffe0e0ffe4000000000000000000000000000000000000000000000000f92aabf000008ff5540ff00057dffd01cffd2ecfce0e0fce4000000000000000000000000000000000000000000000000fdbffbf00ff0cffff40ff0002e4f0e0e0f0e13cccd01cccd4000000000000000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe57dffd01cffd4000000000000000000000000000000000000fffffffff000a92a0a000000449ff0000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000000000000000f92aabf000008ff5540ff00057dffd000ffc2e4f0e0e0f0e4000000000000000000000000000000000000f92aabf00000ddbff9000ff08ff5540ff0002e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000000000000000fdbffbf000008ff5540ff0006edffe0e0ffe13cccd01cccd4000000000000000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe17dddd01cccd4,
  0xfffffffff000992889000000449ff0000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000000000000000f92aabf00000700aabf00fff6edffe0e0ffe57dffd01cffd40000000000000000000000000000000000000000000000008ff5540ff0006edffe0e0ffe57dffd01cffd06d5540fffff4000000000000000000000000000000000000000000000000f92aabf000008ff5540ff00046dffc000ffc3fcfcf0fcfcf4000000000000000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe000ffc13cccd01cccd4,
  0xfdbffbf00ff0f92aabf000008ff5540ff00057dffd01cffd2e4f0e0e0f0e5000000000000000000000000000000000000f92aabf000009beccd01cccd8ff5540ff000449ff0000ff02e4f0e0e0f0e5000000000000000000000000000000000000f92aabf00000afff5e0ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf00000bb600ffff00f8ff5540ff00057dffd01cffd2e4f0e0e0f0e5000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13400d01c00d5000000000000000000000000000000000000f92aabf000008ff5540ff00046dffc000ffc2e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff0006e4fae0e0f0e449ff0000ff013cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01c0005000000000000000000000000000000000000f92aabf00000cffff40ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf00000ec3332fe3332700aabf00fff449ff0000ff02e4f0e0e0f0e5000000000000000000000000000000000000ec3332fe33328ff5540ff000449ff0000ff02e4f0e0e0f0e06d5540fffff5000000000000000000000000000000000000fbeeeff1cccd8ff5540ff000449ff0000ff02e4f0e0e0f0e1108890000005000000000000000000000000000000000000f92aabf000008ff5540ff00057dffd01cffd2e4f0e0e0f0e008cc0000cc05000000000000000000000000000000000000f92aabf00000d1b0f1f1f0f18ff5540ff000449ff0000ff013cccd01cccd5000000000000000000000000fffffffff000f92aabf000009ffddd0ffccd449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000000000000000f92aabf00000ec3332fe3332bb600ffff00f8ff5540ff0002e4f0e0e0f0e5,
  0xf92aabf000008ff5540ff000449ff0000ff02edf5e0e0f0e13cccd01cccd5000000000000000000000000f92aabf000009928890000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000000000000000f92aabf00000af6f0e0e0f0e8ff5540ff000449ff0000ff013cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe13cccd01cccd0495500000005000000000000000000000000000000000000700aabf00fff449ff0000ff02e4f0e0e0f0e13cccd01cccd06d5540fffff5000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02a400e0e000e13cccd01cccd5000000000000000000000000000000000000f92aabf00000ec3332fe3332d1b0f1f1f0f18ff5540ff000449ff0000ff05000000000000000000000000000000000000f92aabf00000bb600ffff00f700aabf00fff2e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000bb600ffff00f8ff5540ff0002e4f0e0e0f0e13cccd01cccd06d5540fffff5000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02ecfce0e0fce13cccd01cccd5000000000000000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe57dffd01cffd4000000000000000000000000000000000000f92aabf00000700aabf00fff57dffd01cffd449ff0000ff02e4f0e0e0f0e50000000000000000000000000000000000008ff5540ff00057dffd01cffd449ff0000ff02e4f0e0e0f0e06d5540fffff5000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe449ff0000ff013cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff000449ff00000002e4f0e0e0f0e13cccd01cccd5,
  0xf92aabf000008ff5540ff0006c9ffa000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf00000912001f1f0018ff5540ff000449ff0000ff013cccd01cccd5000000000000000000000000fffffffff000f92aabf00000afff5e0fff0e449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000000000000000f92aabf000009ffddd0ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf00000d1b0f1f1f0f1bb600ffff00f8ff5540ff00013cccd01cccd5000000000000000000000000000000000000fdbffbf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf00000ec3332fe33328ff5540ff0006edffe0e0ffe449ff0000ff05000000000000000000000000000000000000f92aabf00000d1b0f1f1f0f18ff5540ff00057dffd01cffd449ff0000ff05000000000000000000000000000000000000f92aabf00000afff5e0fff0e449ff0000ff013cccd01cccd0e45040e00005000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e17dddd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff03bcecf01cccd2e4f0e0e0f0e5000000000000000000000000000000000000f92aabf00000ec3332fe33328ff5540ff000449ff0000ff02e4f0e0e0f0e5000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e000013cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e134c8d000c0c5000000000000000000000000000000000000f92aabf000009ffddd0ffccd449ff0000ff02e4f0e0e0f0e03c44401c0005000000000000000000000000000000000000f92aabf000008ff5540ff00053ceed01cccd449ff0000ff02e4f0e0e0f0e5,
  0xf92aabf000008ff5540ff0006edffe0e0ffe57dffd01cffd2e4f0e0e0f0e5000000000000000000000000000000000000fdbffbf00ff0f92aabf000008ff5540ff0006edffe0e0ffe13cccd01cccd5000000000000000000000000ff6faffe0f0ef92aabf00000afff5e0fff0e8ff5540ff000449ff0000ff013cccd01cccd6000000000000000000000000000000000000f92aabf00000bb600ffff00f8ff5540ff0006edffe0e0ffe13cccd01cccd5000000000000000000000000000000000000f92aabf00000a82002fe30028ff5540ff000449ff0000ff02e4f0e0e0f0e5000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe57dffd01cffd449ff0000ff05000000000000000000000000000000000000f92aabf00000bb600ffff00f8ff5540ff0002e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff000559ff9000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff00057dffd01cffd449ff0000ff02e4f0e0e0f0e5000000000000000000000000f92aabf00000a92a0a0000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02a4e0e000c0c13cccd01cccd5000000000000000000000000000000000000f92aabf00000bb600ffff00f8ff5540ff0002e4f0e0e0f0e13400d01c00d5000000000000000000000000000000000000f92aabf00000d1b0f1f1f0f1700aabf00fff449ff0000ff013cccd01cccd5000000000000000000000000000000000000d1b0f1f1f0f18ff5540ff000449ff0000ff013cccd01cccd06d5540fffff5000000000000000000000000000000000000fdbffbf00ff08ff5540ff000400aa00000002e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe13cccd01cccd040f00000f005,
  0xf92aabf00000cdbff0000ff08ff5540ff0002e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff03f4f8f0e0f0e13cccd01cccd5000000000000000000000000000000000000fffffffff000892000000000449ff0000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000000000000000f92aabf00000d5bff1f1fff18ff5540ff000449ff0000ff013cccd01cccd5000000000000000000000000000000000000f92aabf00000cffff40ffff02e4f0e0e0f0e13cccd01cccd0495500000005000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e17cfcd01cfcd5000000000000000000000000000000000000ff6faffe0f0e8ff5540ff000449ff0000ff0280a0a00000013cccd01cccd5000000000000000000000000000000000000f92aabf000008ff5540ff00057dffd01cffd2e4f0e0e0f0e0495500000005000000000000000000000000000000000000f92aabf00000700aabf00fff6edffe0e0ffe449ff0000ff013cccd01cccd5000000000000000000000000000000000000f92aabf00000bb600ffff00f8ff5540ff0002a400e0e000e13cccd01cccd50000000000000000000000000000000000008ff5540ff0006edffe0e0ffe449ff0000ff013cccd01cccd06d5540fffff5000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe57dffd01cffd13cccd01cccd5000000000000000000000000000000000000f92aabf00000700aabf00fff449ff0000ff02e4f0e0e0f0e13cccd01cccd50000000000000000000000000000000000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd06d5540fffff5000000000000000000000000fbeeeff1cccdf92aabf000009ffddd0ffccd8ff5540ff000449ff0000ff02e4f0e0e0f0e6000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff03fcfcf0fcfcf024c0c000c0c5,
  0xf92aabf00000ecbff2fe3ff28ff5540ff000449ff0000ff02e4f0e0e0f0e5,
  0xfbeeeff1cccdf92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff000700aabf00fff449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe449ff0000ff013cccd01cccd5000000000000000000000000f92aabf00000cffff40ffff08ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff00057dffd01cffd449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd5000000000000000000000000f92aabf000009ffddd0ffccd8ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000fdbffbf00ff0f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e280a0a00000013cccd01cccd6000000000000000000000000f92aabf00000bb600ffff00f8ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd06d5540fffff6000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd024c0c000c0c6000000000000000000000000000000000000f92aabf00000d1b0f1f1f0f18ff5540ff000449ff0000ff013cccd01cccd5000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd008cc0000cc06000000000000000000000000f92aabf00000ec3332fe33328ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd040f00000f006,
  0xf92aabf00000afff5e0fff0e8ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff0006edffe0e0ffe449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000000000000000f92aabf00000bb600ffff00f8ff5540ff0002e4f0e0e0f0e13cccd01cccd5000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e2e4f0e0e0f0e13cccd01cccd6000000000000000000000000ff6faffe0f0ef92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff0008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000000000000000f92aabf000008ff5540ff00057dffd01cffd449ff0000ff02e4f0e0e0f0e5000000000000000000000000f92aabf000008ff5540ff000449ff0000ff0449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf00000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf00000d1b0f1f1f0f18ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd03c44401c0006000000000000000000000000fffffffff000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000000000000000f92aabf00000ec3332fe33328ff5540ff000449ff0000ff02e4f0e0e0f0e5000000000000000000000000f92aabf000008ff5540ff000892000000000449ff0000ff02e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff000449ff0000ff0400aa00000002e4f0e0e0f0e13cccd01cccd6,
  0xf92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd0e45040e00006000000000000000000000000f92aabf000008ff5540ff000449ff0000ff03fcfcf0fcfcf2e4f0e0e0f0e13cccd01cccd6000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd0495500000006000000000000000000000000000000000000f92aabf00000700aabf00fff449ff0000ff02e4f0e0e0f0e13cccd01cccd50000000000000000000000000000000000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd06d5540fffff5000000000000000000000000f92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd1108890000006,
  0xf92aabf000008ff5540ff000449ff0000ff02e4f0e0e0f0e13cccd01cccd5
]
def hashBlocks : Array Nat := #[
  0xa6345a6d19fcd9e4,
  0xa73c8c4b9e224dbf9c94592197266bc68092db517b86bb277980013158c35d175690f66352b7433c4f1619ae34c34591346186fd28cbd9af2599b3ce1f3f7709,
  0xf458c84be4ed8785e36be271d935ea63c9836be8,
  0x3c18bbbf3a1b097937607c1f36d37e6c36be7b562ed901d02a48bfb8219b2bfb1f98d7d51a9aaff719190ae3179adbf5175a122012f13366037a0931025d6154,
  0x792968de76f0478d74ed5abb702a02356aa074945eff6d535741378c53e4cb05526325f14f2783f04f1619ae4f10cd0f4d8f27fb47aca73b40733df54061f5b7,
  0x9e2e5c3696b8db4c9644eaaf95ba8434908b529a8fbcf9538bfcab618bb754a4897d1cc98962bc8e888d639984c3421b83016a938224d50481cf315a7bdade7c,
  0xcbf5959fca8c03c2c705768ac546c66fc2e6a29cc072c879be0d5d29bd65d711b9395f33b75ac4ceb6155bc7b4589a8aa8c8a13da746fc29a1732bc5a124d965,
  0xfc17806ef8b53942f7ce1d95f388e632f1ccdab2e5aa00ace20c78b3e1b6ba2ddd841512dc998c87dc026ffed6f3cf97d64aabccd4c906b8d0883754ce67ea0d,
  0xfefea8a1,
  0x628893e950e317f747aca73b43e7ebe34117152140733df53650974e34af494c33e36c1a2f6a0bf92489f7dd240b017a12f133660ff09fad0ca0f8090b481eef,
  0xc91b78ccc850f3dec48c232cbe0d5d29bd52b9e6bb3cb7a4bb0baa1bb9395f33b1cfecc090342f158fd0af578e67fa1588351bfe84c3421b7a659cd76e54c05e,
  0xf84cca09ef8d5867da4d47bad64aabccd4c906b8cd242d0a,
  0x40733df5
]
def layerOffset : Array Nat := #[
  0,
  0,
  0,
  0,
  1,
  3,
  9,
  12
]
def layerCount : Array Nat := #[
  0,
  0,
  0,
  2,
  21,
  81,
  38,
  1
]
def field (w a i : Nat) := (a >>> (w*i)) &&& (2^w-1)

def dagWord (payload : Array Nat) (width fuel id : Nat) :=
  field width payload[layerOffset[fuel]! + id / 16]! (id % 16)

def hashAt (fuel id : Nat) : Nat := dagWord hashBlocks 32 fuel id

def stateAt (fuel id : Nat) : List Nat :=
  let d := dagWord stateBlocks 388 fuel id
  (List.range (d % 16)).map fun j => field 48 (d >>> 4) j

def wordHash (w : Nat) :=
  (w % 11400714819323198549 + 317)^3 % 11400714819323198549 + 1

def bankHash (ws : List Nat) :=
  (ws.foldl (fun total w => total + wordHash w) 0) % 4294967291

def binSearch (fuel key : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if lo+1 < hi then
      let m := (lo+hi)/2
      if hashAt fuel m ≤ key then binSearch fuel key n m hi
      else binSearch fuel key n lo m
    else lo

def lookup (fuel : Nat) (ws : List Nat) : Bool :=
  let count := layerCount[fuel]!
  if count == 0 then false else
  let id := binSearch fuel (bankHash ws) 10 0 count
  ws.isPerm (stateAt fuel id)

def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | a :: as => (a, as) :: (picks as).map (fun (b, bs) => (b, a :: bs))

def moves (slack : Nat) (bank : List Nat) (good : List Nat → Bool) : Bool :=
  (slack ≥ 1 && (picks bank).any (fun (a, as) =>
    let add (z : Nat) := good (z :: as) || (slack ≥ 2 && good (z :: bank))
    add a || add (a ^^^ care))) ||
  (picks bank).any (fun (a, as) => (picks as).any fun (b, bs) =>
    let add (z : Nat) :=
      good (z :: bs) || (slack ≥ 1 && (good (z :: a :: bs) || good (z :: b :: bs))) ||
        (slack ≥ 2 && good (z :: bank))
    add (a &&& b) || add (a ||| b))

def closed (fuel id : Nat) : Bool :=
  let bank := stateAt fuel id
  match fuel with
  | 0 => bank != [target]
  | t + 1 =>
      let slack := t + 2 - bank.length
      !(moves slack bank (fun ws => covers t ws && !lookup t ws))

def block (fuel : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | days+1, start => closed fuel start && block fuel days (start+1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk3_0 : block 3 2 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk4_0 : block 4 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk4_6 : block 4 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk4_12 : block 4 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk4_18 : block 4 3 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_0 : block 5 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_6 : block 5 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_12 : block 5 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_18 : block 5 6 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_24 : block 5 6 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_30 : block 5 6 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_36 : block 5 6 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_42 : block 5 6 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_48 : block 5 6 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_54 : block 5 6 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_60 : block 5 6 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_66 : block 5 6 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_72 : block 5 6 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_78 : block 5 3 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_0 : block 6 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_6 : block 6 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_12 : block 6 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_18 : block 6 6 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_24 : block 6 6 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_30 : block 6 6 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_36 : block 6 2 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_0 : block 7 1 0 = true := by decide +kernel

open PEqualNP.Outside.V_meta_112285__k11_aux.General
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem rejectPair_false {s : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) s ws) (ht : ws.length = s + 1) (u v : Nat) :
    rejectsPair ws u v = false := by
  cases he : scoreWindow u v with
  | none => simp [rejectsPair, he]
  | some window =>
    rcases window with ⟨a,b,c,d,e,f⟩
    simp only [rejectsPair, he]
    exact decide_eq_false (Nat.not_lt_of_ge (eval6_bound h ht a b c d e f))

private theorem pairAny_false (check : Nat → Nat → Bool) (xs : List Nat)
    (h : ∀ u v, check u v = false) : pairAny check xs = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [pairAny, ih, h]

private theorem rejects_false {s : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) s ws) (ht : ws.length = s + 1) :
    rejects ws = false :=
  pairAny_false _ _ (rejectPair_false h ht)

private theorem union_cons (p : Nat → Nat) (a : Nat) (ws : List Nat) :
    union p (a :: ws) = p a ||| union p ws := by
  have hf : ∀ acc ws, List.foldl (fun x w => x ||| p w) acc ws =
      acc ||| List.foldl (fun x w => x ||| p w) 0 ws := by
    intro acc ws
    induction ws generalizing acc with
    | nil => simp
    | cons u us ih =>
      simp only [List.foldl_cons, Nat.zero_or]
      rw [ih (acc ||| p u), ih (p u), Nat.or_assoc]
  unfold union
  simp only [List.foldl_cons, Nat.zero_or]
  exact hf _ _

private theorem union_projections (b : Bool) (ws : List Nat) :
    union (if b then signed else unsigned) ws =
      (if b then covUp k ws else cov k ws) &&& low := by
  have he : low = lo k := rfl
  have hs (a : Nat) : signed a = diffUp k a &&& low := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [signed, diffUp, ← he, Nat.testBit_and, Nat.testBit_xor]
    cases hw : low.testBit i <;> cases ha : a.testBit i <;> simp [hw, ha]
  induction ws with
  | nil => cases b <;> simp [union, cov, covUp]
  | cons a ws ih =>
    rw [union_cons, ih]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, cov, covUp]
    · rw [unsigned, diff, Nat.and_comm low]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_or, Nat.testBit_and]
      cases low.testBit i <;> simp
    · rw [hs]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_or, Nat.testBit_and]
      cases low.testBit i <;> simp

private theorem covers_of_run {s : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) s ws) : covers s ws = true := by
  have he : low = lo k := rfl
  by_cases ht : ws.length = s + 1
  · have hp := required_up h ht
    have hu : union signed ws = covUp k ws &&& low := union_projections true ws
    simp [covers, ht, hu, he, hp, rejects_false h ht]
  · have hp := required h
    have hu : union unsigned ws = cov k ws &&& low := union_projections false ws
    simp [covers, ht, hu, he, hp]

private theorem picks_erase {a : Nat} {ws : List Nat} (ha : a ∈ ws) :
    (a, ws.erase a) ∈ picks ws := by
  induction ws with
  | nil => simp at ha
  | cons b bs ih =>
    by_cases eq : a = b
    · subst b
      simp [picks]
    · have hab : a ∈ bs := (List.mem_cons.mp ha).resolve_left eq
      have he : (b == a) = false := by simp [Ne.symm eq]
      simp only [List.erase_cons, he, Bool.false_eq_true, if_false]
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨(a, bs.erase a), ih hab, rfl⟩

private theorem moves_run {t : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) t ws) :
    ∀ u, t = u + 1 → ∀ zs, ws.Perm zs → ∀ good : List Nat → Bool,
      (∀ ys, NatRun (mask k) (goal k) u ys → good ys = true) →
      moves (u + 2 - zs.length) zs good = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih =>
    intro u e zs q good hg
    exact ih u e _ (p.trans q) good hg
  | @one s a rest neg keep h _ =>
    intro u he zs p good hg
    cases he
    have ha := p.mem_iff.mp (List.mem_cons_self (a := a) (l := rest))
    have pr : rest.Perm (zs.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
    have hlen := p.length_eq
    have hw := run_len h
    have step : 1 ≤ s + 2 - zs.length := by cases keep <;> simp_all [kept] <;> omega
    have hh : NatRun (mask k) (goal k) s
        ((if neg then a ^^^ mask k else a) :: kept keep a (zs.erase a)) :=
      Run.perm ((keep_perm pr keep a).cons _) h
    have hh' := hg _ hh
    have hc : care = mask k := rfl
    unfold moves
    rw [Bool.or_eq_true]
    left
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true step, List.any_eq_true.mpr ⟨_, picks_erase ha, ?_⟩⟩
    have hextra (ht : keep = true) : good ((if neg then a ^^^ mask k else a) :: zs) = true := by
      subst keep
      exact hg _ (Run.perm (p.cons _) h)
    have htwo (ht : keep = true) : 2 ≤ s + 2 - zs.length := by
      subst keep
      simp only [kept, if_true, List.length_cons] at hw hlen
      omega
    cases neg <;> cases keep <;>
      simp [hc, kept] at hh' hextra htwo <;> simp [hc, hh', hextra, htwo]
  | @two s a b rest conj ka kb h _ =>
    intro u he zs p good hg
    cases he
    have ha := p.mem_iff.mp (List.mem_cons_self (a := a) (l := b :: rest))
    have pr : (b :: rest).Perm (zs.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
    have hb := pr.mem_iff.mp (List.mem_cons_self (a := b) (l := rest))
    have pr' : rest.Perm ((zs.erase a).erase b) := (pr.trans (List.perm_cons_erase hb)).cons_inv
    have hw := run_len h
    have hlen := p.length_eq
    have hh : NatRun (mask k) (goal k) s
        ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b ((zs.erase a).erase b))) :=
      Run.perm ((keep_perm (keep_perm pr' kb b) ka a).cons _) h
    have hh' := hg _ hh
    unfold moves
    rw [Bool.or_eq_true]
    right
    apply List.any_eq_true.mpr
    refine ⟨_, picks_erase ha, List.any_eq_true.mpr ⟨_, picks_erase hb, ?_⟩⟩
    have hextra (ha' : ka = true) (hb' : kb = true) :
        good ((if conj then a &&& b else a ||| b) :: zs) = true := by
      subst ka
      subst kb
      exact hg _ (Run.perm (p.cons _) h)
    have hone (ht : ka = true ∨ kb = true) : 1 ≤ s + 2 - zs.length := by
      simp only [List.length_cons] at hlen
      cases ka <;> cases kb <;> simp [kept] at ht hw <;> omega
    have htwo (ha' : ka = true) (hb' : kb = true) : 2 ≤ s + 2 - zs.length := by
      subst ka
      subst kb
      simp only [kept, if_true, List.length_cons] at hw hlen
      omega
    dsimp only
    cases conj <;> cases ka <;> cases kb <;>
      simp [kept] at hh' hextra hone htwo <;> simp [hh', hextra, hone, htwo]

private theorem binSearch_lt (fuel key depth lo hi : Nat) (h : lo < hi) :
    binSearch fuel key depth lo hi < hi := by
  induction depth generalizing lo hi with
  | zero => exact h
  | succ d ih =>
    rw [binSearch]
    split
    · dsimp only
      split
      · exact ih _ _ (by omega)
      · exact lt_trans (ih _ _ (by omega)) (by omega)
    · exact h

private theorem lookup_run {t : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) t ws) (hl : lookup t ws = true) :
    ∃ i < layerCount[t]!, NatRun (mask k) (goal k) t (stateAt t i) := by
  by_cases hn : layerCount[t]! = 0
  · simp [lookup, hn] at hl
  · have hm : ws.isPerm (stateAt t (binSearch t (bankHash ws) 10 0 layerCount[t]!)) = true := by
      simpa [lookup, hn] using hl
    exact ⟨_, binSearch_lt _ _ _ _ _ (Nat.pos_of_ne_zero hn), Run.perm (List.isPerm_iff.mp hm) h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem barrier_no (hc : ∀ t ≤ 7, ∀ i < layerCount[t]!, closed t i = true) :
    ∀ t ≤ 7, ∀ i < layerCount[t]!, ¬ NatRun (mask k) (goal k) t (stateAt t i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht i hi h
    have hh := hc t ht i hi
    cases t with
    | zero =>
      simp [closed, zero_done h rfl, show target = goal k from rfl] at hh
    | succ t =>
      have hbad (ys) (hy : NatRun (mask k) (goal k) t ys) :
          (covers t ys && !lookup t ys) = true := by
        rw [covers_of_run hy, Bool.true_and]
        cases hl : lookup t ys with
        | false => rfl
        | true =>
          obtain ⟨j, hj, hr⟩ := lookup_run hy hl
          exact False.elim (ih _ (by omega) (by omega) _ hj hr)
      have hm := moves_run h t rfl _ (List.Perm.refl _) _ hbad
      simp [closed, hm] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hardFive (x : Fin 5 → Bool) : Bool :=
  (4294899712 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rows := rowPairs.map Prod.fst ++ rowPairs.map Prod.snd

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hardFive_lower (hc : ∀ t ≤ 7, ∀ i < layerCount[t]!, closed t i = true) :
    ∀ s, HasCircuitSize 5 hardFive s → 8 ≤ s := by
  intro s h
  by_contra! hs
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run hardFive
    ⟨fun _ => false, fun _ => true, by decide⟩ s h
  have hm : mask k = 2 ^ rows.length - 1 := by decide
  have hr : NatRun (mask k) (encL hardFive rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn 5 => encL a rows)
      (fun a => by rw [hm]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  have hg : encL hardFive rows = goal k := by decide
  rw [hg] at hr
  have he : (List.ofFn fun (i : Fin 5) => (fun x : Fin 5 → Bool => x i)).map
      (fun a => encL a rows) = roots := by decide
  have hsub' : (ws.map fun a => encL a rows).Sublist roots := by rw [← he]; exact hsub.map _
  have hprop : ∀ zs ∈ roots.sublists, zs ≠ roots → (cov k zs &&& lo k) ≠ lo k := by decide +kernel
  have hr_eq : (ws.map fun a => encL a rows) = roots := by
    by_contra he
    exact hprop _ (List.mem_sublists.mpr hsub') he (required hr)
  rw [hr_eq] at hr
  have hnonempty : roots = 21770333703373 :: [50917073096462, 75453717024752, 158283840090112, 273961668575232] := rfl
  have hcap : NatRun (mask k) (goal k) 7 roots := by
    rw [hnonempty] at hr ⊢
    exact extend_run hr (by omega)
  have hp : roots.Perm (stateAt 7 0) := List.isPerm_iff.mp (by decide +kernel)
  exact barrier_no hc 7 (by decide) 0 (by decide) (Run.perm hp hcap)

private theorem block_join {fuel a start b : Nat}
    (ha : block fuel a start = true) (hb : block fuel b (start+a) = true) :
    block fuel (a+b) start = true := by
  induction a generalizing start with
  | zero => simpa using hb
  | succ a ih =>
    simp only [block, Bool.and_eq_true] at ha
    rw [Nat.succ_add, block, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

private theorem block_at {fuel n start : Nat} (h : block fuel n start = true) :
    ∀ i, start ≤ i → i < start+n → closed fuel i = true := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    simp only [block, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer3 : block 3 2 0 = true := chk3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer4 : block 4 21 0 = true := (@block_join 4 12 0 9 (@block_join 4 6 0 6 chk4_0 chk4_6) (@block_join 4 6 12 3 chk4_12 chk4_18))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer5 : block 5 81 0 = true := (@block_join 5 42 0 39 (@block_join 5 18 0 24 (@block_join 5 6 0 12 chk5_0 (@block_join 5 6 6 6 chk5_6 chk5_12)) (@block_join 5 12 18 12 (@block_join 5 6 18 6 chk5_18 chk5_24) (@block_join 5 6 30 6 chk5_30 chk5_36))) (@block_join 5 18 42 21 (@block_join 5 6 42 12 chk5_42 (@block_join 5 6 48 6 chk5_48 chk5_54)) (@block_join 5 12 60 9 (@block_join 5 6 60 6 chk5_60 chk5_66) (@block_join 5 6 72 3 chk5_72 chk5_78))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer6 : block 6 38 0 = true := (@block_join 6 18 0 20 (@block_join 6 6 0 12 chk6_0 (@block_join 6 6 6 6 chk6_6 chk6_12)) (@block_join 6 12 18 8 (@block_join 6 6 18 6 chk6_18 chk6_24) (@block_join 6 6 30 2 chk6_30 chk6_36)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer7 : block 7 1 0 = true := chk7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_dag : ∀ t ≤ 7, ∀ i < layerCount[t]!, closed t i = true := by
  intro t ht i hi
  interval_cases t
  · change i < 0 at hi
    omega
  · change i < 0 at hi
    omega
  · change i < 0 at hi
    omega
  · change i < 2 at hi
    exact block_at layer3 i (Nat.zero_le _) hi
  · change i < 21 at hi
    exact block_at layer4 i (Nat.zero_le _) hi
  · change i < 81 at hi
    exact block_at layer5 i (Nat.zero_le _) hi
  · change i < 38 at hi
    exact block_at layer6 i (Nat.zero_le _) hi
  · change i < 1 at hi
    exact block_at layer7 i (Nat.zero_le _) hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lower : ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 5 hardFive s → 8 ≤ s := hardFive_lower checked_dag

end PEqualNP.Outside.V_meta_112285__k11_aux.BaseA

namespace PEqualNP.Outside.V_meta_112285__k11_aux.BaseB

def rowPairs : List (Nat × Nat) := [(2, 18), (3, 11), (3, 19), (4, 20), (5, 13), (5, 21), (6, 14), (6, 22), (7, 15), (7, 23), (8, 24), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (12, 28), (16, 18), (16, 20), (16, 24), (17, 19), (17, 21), (17, 25)]
def k : Nat := 26
def low : Nat := 67108863
def care : Nat := 4503599627370495
def target : Nat := 4503599560261632
def roots : List Nat := [3951562573495094, 658809798378439, 1330752131040248, 2603597498940416, 4473477812715520]
def samePositive : Array Nat := #[1048577, 18434, 8388612, 2097160, 135184, 16777248, 294976, 128, 256, 512, 4195328, 18434, 135184, 33562624, 18434, 294976, 65536, 135184, 294976, 524288, 1048577, 2097160, 4195328, 8388612, 16777248, 33562624]
def sameNegative : Array Nat := #[1, 6, 6, 8, 48, 48, 192, 192, 768, 768, 1024, 14336, 14336, 14336, 114688, 114688, 114688, 917504, 917504, 917504, 7340032, 7340032, 7340032, 58720256, 58720256, 58720256]

def unsigned (w : Nat) : Nat := low &&& (w ^^^ (w >>> k))
def signed (w : Nat) : Nat := (w >>> k) &&& (low ^^^ (w &&& low))

def union (p : Nat → Nat) (ws : List Nat) : Nat :=
  ws.foldl (fun soFar w => soFar ||| p w) 0

def uniqueMasks (ws : List Nat) : List Nat :=
  let sigs := ws.map signed
  let repeated := (sigs.foldl (fun (once, twice) w =>
    (once ||| w, twice ||| (once &&& w))) (0, 0)).2
  (sigs.map (fun w => w &&& (low ^^^ repeated))).filter (· != 0)

def findCommonAux (groups : Array Nat) (u v : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | fuel + 1 =>
      if u == 0 then none else
      let i := u.log2
      let vs := v &&& groups[i]!
      if vs == 0 then findCommonAux groups (u ^^^ (1 <<< i)) v fuel
      else some (i, vs.log2)

def findCommon (groups : Array Nat) (u v : Nat) : Option (Nat × Nat) :=
  findCommonAux groups u v k

def scoreWindow (u v : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let (i, j) ← findCommon samePositive u v
  let (p, q) ← findCommon sameNegative u v
  some (k + i, k + p, k + q, p, i, j)

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

def eval6 (a b c d e f v : Nat) : Nat :=
  value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

def rejectsPair (ws : List Nat) (u v : Nat) : Bool :=
  match scoreWindow u v with
  | none => false
  | some (a, b, c, d, e, f) =>
      (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f target

def pairAny (check : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | u :: us => us.any (check u) || pairAny check us

def rejects (ws : List Nat) : Bool :=
  pairAny (rejectsPair ws) (uniqueMasks ws)

def covers (fuel : Nat) (ws : List Nat) : Bool :=
  if ws.length == fuel + 1 then union signed ws == low && !rejects ws
  else union unsigned ws == low

def stateBlocks : Array Nat := #[
  0xfe49ab7f00000e1befdb803bf693ff5480ffc006ff6ffc0fc3ff40000000000000000000000000000000000000000000000000000fe49ab7f00000ebbeffb8e3bfe93ff5480ffc0065f6fdc01c3f740000000000000000000000000000000000000000000000000000fe49ab7f00000e5fefdf81fbf793ff5480ffc006bb6ff80e03fe4,
  0x93ff5480ffc00809e4480038004ba4fe00e03f82572f1c01c3c701b65480fffff5000000000000000000000000000000000000000fe49ab7f00000e5fefdf81fbf793ff5480ffc004ba4fe00e03f82012c180003065000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36b7fff5c0ffc004ba4fe00e03f82572f1c01c3c7500000000000000000000000000000000000000093ff5480ffc004ba4fe00e03f82572f1c01c3c71f613247fc4c901b65480fffff5000000000000000000000000000000000000000fedfefff03b36fe49ab7f0000093ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000c09ecc8003b3093ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000e09ecdb803b366c00ab7f003ff4ba4fe00e03f82572f1c01c3c701b65480fffff5000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36dbfffe80ffff82572f1c01c3c703a45400e00005000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36dbedfe00e03f893ff5480ffc002572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000ec9eefff03bff93ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000f2dfcdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000809e4480038006c00ab7f003ff4ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fedfefff03b36fe49ab7f00000b45b01ff1fc0793ff5480ffc002572f1c01c3c7500000000000000000000000000ffedff7fe03f8fe49ab7f00000e09ecdb803b3693ff5480ffc006ff6ffc0fc3ff2572f1c01c3c76000000000000000000000000000000000000000fe49ab7f0000093ff5480ffc006096cd80003364ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f0000093ff5480ffc004ba4fe00e03f82572f1c01c3c713611000fc4005,
  0xfe49ab7f00000e09ecdb803b3693ff5480ffc006f72fbc01c3c74ba4fe00e03f85000000000000000000000000000000000000000fe49ab7f00000ebbeffb8e3bfe93ff5480ffc004084cc00003302572f1c01c3c75000000000000000000000000000000000000000fe49ab7f0000093ff5480ffc00809e4480038004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000e09ecdb803b36b45b01ff1fc0793ff5480ffc002572f1c01c3c701b65480fffff5000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc006bb6ff80e03fe2572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000b45b01ff1fc0793ff5480ffc00809e4480038002572f1c01c3c75000000000000000000000000000000000000000fe49ab7f0000093ff5480ffc004ba4fe00e03f82572f1c01c3c71f613247fc4c95000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e00002572f1c01c3c75000000000000000000000000000000000000000fedfefff03b36fe49ab7f00000da8d0e3fe3c3893ff5480ffc004ba4fe00e03f85000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36b77bf1c01c3c793ff5480ffc004ba4fe00e03f85000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b366c00ab7f003ff4ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000b45b01ff1fc0793ff5480ffc002572f1c01c3c71f613247fc4c95000000000000000000000000000000000000000fe49ab7f00000e4deedf803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36b45b01ff1fc076c00ab7f003ff2572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc0065f6fdc01c3f74ba4fe00e03f8500000000000000000000000000000000000000093ff5480ffc004ba4fe00e03f82572f1c01c3c701b65480fffff0096448003b365,
  0xfe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000ec9eefff03bff6c00ab7f003ff4ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000da8d0e3fe3c3893ff5480ffc00809e4480038004ba4fe00e03f85000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc006ff6ffc0fc3ff0120f000003c05000000000000000000000000000000000000000ffffffffffc00e09ecdb803b3692490000000004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36dbfffe80ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36b45b01ff1fc0793ff5480ffc002572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000da8d0e3fe3c3893ff5480ffc004ba4fe00e03f81f613247fc4c95000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc006fe4ff40e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36da8d0e3fe3c386c00ab7f003ff4ba4fe00e03f85000000000000000000000000000000000000000fe49ab7f00000a09ec58003b0693ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f0000093ff5480ffc004ba4fe00e03f82572f1c01c3c701201000fc4c95000000000000000000000000000000000000000fe49ab7f00000e1befdb803bf693ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fedfefff03b36e00889380000093ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c701b65480fffff5000000000000000000000000000000000000000fe49ab7f0000093ff5480ffc004ba4fe00e03f82572f1c01c3c70096448003b365,
  0xfe49ab7f00000e09ecdb803b36b7fff5c0fffc74ba4fe00e03f8017250801c0005000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36da8d0e3fe3c3893ff5480ffc004ba4fe00e03f85000000000000000000000000000000000000000fe49ab7f0000093ff5480ffc0092df4480038004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000f3ffddb8fff36809e4480038004ba4fe00e03f82572f1c01c3c7500000000000000000000000000ff7bfbff1c3c7fe49ab7f00000e09ecdb803b3693ff5480ffc006ff6ffc0fc3ff4ba4fe00e03f86000000000000000000000000000000000000000fedfefff03b3693ff5480ffc004ba4fe00e03f82572f1c01c3c701b65480fffff5000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36da8d0e3fe3c38b45b01ff1fc0793ff5480ffc005000000000000000000000000000000000000000fe49ab7f0000093ff5480ffc007f61bb7ffc7ff4ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000ffedff7fe03f8e09ecdb803b3693ff5480ffc004a00aa00000002572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000ea9eefb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000ff7bfbff1c3c7e09ecdb803b3693ff5480ffc004ba4fe00e03f82440a140000005000000000000000000000000000000000000000fedfefff03b36fe49ab7f000006c00ab7f003ff4ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c0005000000000000000000000000000000000000000ff69bb7ffc4c9fe49ab7f0000093ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000e09ecdb803b36da8d0e3fe3c3893ff5480ffc004ba4fe00e03f801b65480fffff5000000000000000000000000000000000000000fedfefff03800fe49ab7f0000093ff5480ffc004ba4fe00e03f82572f1c01c3c75,
  0xfe49ab7f000006c00ab7f003ff4ba4fe00e03f82572f1c01c3c71f613247fc4c95000000000000000000000000000000000000000fe49ab7f00000e09ecdb80380093ff5480ffc004ba4fe00e03f82572f1c01c3c75,
  0xfe49ab7f00000e09ecdb803b3693ff5480ffc006ff6ffc0fc3ff4ba4fe00e03f82572f1c01c3c7600000000000000000000000000ffedff7fe03f8fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c7600000000000000000000000000fedfefff03b36fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c7600000000000000000000000000fe49ab7f00000f3ffddb8fff36e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c76000000000000000000000000000000000000000fe49ab7f0000093ff5480ffc004ba4fe00e03f82572f1c01c3c71f613247fc4c9500000000000000000000000000fe49ab7f00000e09ecdb803b36da8d0e3fe3c3893ff5480ffc004ba4fe00e03f82572f1c01c3c76000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b366c00ab7f003ff4ba4fe00e03f82572f1c01c3c7500000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c701b65480fffff600000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c7017250801c0006000000000000000000000000000000000000000fedfefff03b36fe49ab7f0000093ff5480ffc004ba4fe00e03f82572f1c01c3c7500000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c72012c18000306600000000000000000000000000fe49ab7f00000e09ecdb803b36b7fff5c0fffc793ff5480ffc004ba4fe00e03f82572f1c01c3c7600000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c72572f1c01c3c7600000000000000000000000000fe49ab7f00000e09ecdb803b36dbfffe80ffff893ff5480ffc004ba4fe00e03f82572f1c01c3c7600000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c703a45400e0000600000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c72440a140000006,
  0xfe49ab7f00000e09ecdb803b3693ff5480ffc0092490000000004ba4fe00e03f82572f1c01c3c7600000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f84ba4fe00e03f82572f1c01c3c7600000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc00809e4480038004ba4fe00e03f82572f1c01c3c7600000000000000000000000000fe49ab7f00000e09ecdb803b36b45b01ff1fc0793ff5480ffc004ba4fe00e03f82572f1c01c3c76000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c75000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36b45b01ff1fc0793ff5480ffc002572f1c01c3c7500000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c71f613247fc4c9600000000000000000000000000ff7bfbff1c3c7fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c7600000000000000000000000000ffffffffffc00fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c7600000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc006c00ab7f003ff4ba4fe00e03f82572f1c01c3c7600000000000000000000000000fe49ab7f00000ebbeffb8e3bfee09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c76000000000000000000000000000000000000000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c701b65480fffff500000000000000000000000000fe49ab7f00000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c76000000000000000000000000000000000000000fe49ab7f0000093ff5480ffc00809e4480038004ba4fe00e03f82572f1c01c3c7500000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c70120f000003c0600000000000000000000000000fe49ab7f00000e5fefdf81fbf7e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c76,
  0xfe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f84084cc00003302572f1c01c3c7600000000000000000000000000fe49ab7f00000e09ecdb803b36e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c76000000000000000000000000000000000000000fe49ab7f00000e09ecdb803b36da8d0e3fe3c3893ff5480ffc004ba4fe00e03f8500000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc0093ff5480ffc004ba4fe00e03f82572f1c01c3c7600000000000000000000000000fe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f84a00aa00000002572f1c01c3c7600000000000000000000000000fe49ab7f00000e09ecdb803b36e00889380000093ff5480ffc004ba4fe00e03f82572f1c01c3c76,
  0xfe49ab7f00000e09ecdb803b3693ff5480ffc004ba4fe00e03f82572f1c01c3c75
]
def hashBlocks : Array Nat := #[
  0xc7fef474b5aca05d75b10ab2,
  0x397a91c12915654827bc42522698dca01d4e3d8f1d3297591c074df11b46c2d81ad16314127035a6120f0b6712087e820e01faf8077de5d00662540b05d7653f,
  0x76801b9071f5bc7771d12cef6c83b9c768ac42546284ea585eef77ce5cf1810d5b6edbea57155ac2545de91f4fa335374b8475744511a688433595ea3fef1272,
  0xb426978cb2a78734aff1cb4aafe49e16ae6eb5f0a6b5cfeea4da54f59d101629941481b8927e877a9266db968a807951890ada6d8410a39c7bcffc5e7845ada0,
  0xf7a3bebaf24735e7f179ab19e81aefe1e6e46411e4f7a25ce2faf350e1999e9bc374f637c3262711bfbbe037bd858f1dbd5f4a3dbcdc5654b9f09ab9b98ad1e6,
  0xff26c95cfb82a408,
  0x694448a46482450162cf7b4e5f5f7bf35eef77ce564ebcaf545de91f3f5c9daf2c7ae5291d4e3d8f1c109cea1846195a182e1e540fa5260606d9661c05a8661b,
  0xcdf56bacc648a7d5b7526aaeb6fc653eb426978ca4da54f5a470b58d95ce39c18d1ba491894d0a8f7e40f00c7bcffc5e77b338dd71d12cef70f0840f6ab42471,
  0xff7eb1fff9a7d54bf24735e7e915b8fce8c7fa5cde759eea,
  0xb426978c
]
def layerOffset : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  1,
  6,
  9
]
def layerCount : Array Nat := #[
  0,
  0,
  0,
  0,
  3,
  66,
  38,
  1
]
def field (w a i : Nat) := (a >>> (w*i)) &&& (2^w-1)

def dagWord (payload : Array Nat) (width fuel id : Nat) :=
  field width payload[layerOffset[fuel]! + id / 16]! (id % 16)

def hashAt (fuel id : Nat) : Nat := dagWord hashBlocks 32 fuel id

def stateAt (fuel id : Nat) : List Nat :=
  let d := dagWord stateBlocks 420 fuel id
  (List.range (d % 16)).map fun j => field 52 (d >>> 4) j

def wordHash (w : Nat) :=
  (w % 11400714819323198549 + 317)^3 % 11400714819323198549 + 1

def bankHash (ws : List Nat) :=
  (ws.foldl (fun total w => total + wordHash w) 0) % 4294967291

def binSearch (fuel key : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if lo+1 < hi then
      let m := (lo+hi)/2
      if hashAt fuel m ≤ key then binSearch fuel key n m hi
      else binSearch fuel key n lo m
    else lo

def lookup (fuel : Nat) (ws : List Nat) : Bool :=
  let count := layerCount[fuel]!
  if count == 0 then false else
  let id := binSearch fuel (bankHash ws) 10 0 count
  ws.isPerm (stateAt fuel id)

def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | a :: as => (a, as) :: (picks as).map (fun (b, bs) => (b, a :: bs))

def moves (slack : Nat) (bank : List Nat) (good : List Nat → Bool) : Bool :=
  (slack ≥ 1 && (picks bank).any (fun (a, as) =>
    let add (z : Nat) := good (z :: as) || (slack ≥ 2 && good (z :: bank))
    add a || add (a ^^^ care))) ||
  (picks bank).any (fun (a, as) => (picks as).any fun (b, bs) =>
    let add (z : Nat) :=
      good (z :: bs) || (slack ≥ 1 && (good (z :: a :: bs) || good (z :: b :: bs))) ||
        (slack ≥ 2 && good (z :: bank))
    add (a &&& b) || add (a ||| b))

def closed (fuel id : Nat) : Bool :=
  let bank := stateAt fuel id
  match fuel with
  | 0 => bank != [target]
  | t + 1 =>
      let slack := t + 2 - bank.length
      !(moves slack bank (fun ws => covers t ws && !lookup t ws))

def block (fuel : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | days+1, start => closed fuel start && block fuel days (start+1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk4_0 : block 4 3 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_0 : block 5 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_6 : block 5 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_12 : block 5 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_18 : block 5 6 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_24 : block 5 6 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_30 : block 5 6 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_36 : block 5 6 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_42 : block 5 6 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_48 : block 5 6 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_54 : block 5 6 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_60 : block 5 6 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_0 : block 6 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_6 : block 6 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_12 : block 6 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_18 : block 6 6 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_24 : block 6 6 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_30 : block 6 6 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_36 : block 6 2 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_0 : block 7 1 0 = true := by decide +kernel

open PEqualNP.Outside.V_meta_112285__k11_aux.General
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem rejectPair_false {s : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) s ws) (ht : ws.length = s + 1) (u v : Nat) :
    rejectsPair ws u v = false := by
  cases he : scoreWindow u v with
  | none => simp [rejectsPair, he]
  | some window =>
    rcases window with ⟨a,b,c,d,e,f⟩
    simp only [rejectsPair, he]
    exact decide_eq_false (Nat.not_lt_of_ge (eval6_bound h ht a b c d e f))

private theorem pairAny_false (check : Nat → Nat → Bool) (xs : List Nat)
    (h : ∀ u v, check u v = false) : pairAny check xs = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [pairAny, ih, h]

private theorem rejects_false {s : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) s ws) (ht : ws.length = s + 1) :
    rejects ws = false :=
  pairAny_false _ _ (rejectPair_false h ht)

private theorem union_cons (p : Nat → Nat) (a : Nat) (ws : List Nat) :
    union p (a :: ws) = p a ||| union p ws := by
  have hf : ∀ acc ws, List.foldl (fun x w => x ||| p w) acc ws =
      acc ||| List.foldl (fun x w => x ||| p w) 0 ws := by
    intro acc ws
    induction ws generalizing acc with
    | nil => simp
    | cons u us ih =>
      simp only [List.foldl_cons, Nat.zero_or]
      rw [ih (acc ||| p u), ih (p u), Nat.or_assoc]
  unfold union
  simp only [List.foldl_cons, Nat.zero_or]
  exact hf _ _

private theorem union_projections (b : Bool) (ws : List Nat) :
    union (if b then signed else unsigned) ws =
      (if b then covUp k ws else cov k ws) &&& low := by
  have he : low = lo k := rfl
  have hs (a : Nat) : signed a = diffUp k a &&& low := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [signed, diffUp, ← he, Nat.testBit_and, Nat.testBit_xor]
    cases hw : low.testBit i <;> cases ha : a.testBit i <;> simp [hw, ha]
  induction ws with
  | nil => cases b <;> simp [union, cov, covUp]
  | cons a ws ih =>
    rw [union_cons, ih]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, cov, covUp]
    · rw [unsigned, diff, Nat.and_comm low]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_or, Nat.testBit_and]
      cases low.testBit i <;> simp
    · rw [hs]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_or, Nat.testBit_and]
      cases low.testBit i <;> simp

private theorem covers_of_run {s : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) s ws) : covers s ws = true := by
  have he : low = lo k := rfl
  by_cases ht : ws.length = s + 1
  · have hp := required_up h ht
    have hu : union signed ws = covUp k ws &&& low := union_projections true ws
    simp [covers, ht, hu, he, hp, rejects_false h ht]
  · have hp := required h
    have hu : union unsigned ws = cov k ws &&& low := union_projections false ws
    simp [covers, ht, hu, he, hp]

private theorem picks_erase {a : Nat} {ws : List Nat} (ha : a ∈ ws) :
    (a, ws.erase a) ∈ picks ws := by
  induction ws with
  | nil => simp at ha
  | cons b bs ih =>
    by_cases eq : a = b
    · subst b
      simp [picks]
    · have hab : a ∈ bs := (List.mem_cons.mp ha).resolve_left eq
      have he : (b == a) = false := by simp [Ne.symm eq]
      simp only [List.erase_cons, he, Bool.false_eq_true, if_false]
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨(a, bs.erase a), ih hab, rfl⟩

private theorem moves_run {t : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) t ws) :
    ∀ u, t = u + 1 → ∀ zs, ws.Perm zs → ∀ good : List Nat → Bool,
      (∀ ys, NatRun (mask k) (goal k) u ys → good ys = true) →
      moves (u + 2 - zs.length) zs good = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih =>
    intro u e zs q good hg
    exact ih u e _ (p.trans q) good hg
  | @one s a rest neg keep h _ =>
    intro u he zs p good hg
    cases he
    have ha := p.mem_iff.mp (List.mem_cons_self (a := a) (l := rest))
    have pr : rest.Perm (zs.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
    have hlen := p.length_eq
    have hw := run_len h
    have step : 1 ≤ s + 2 - zs.length := by cases keep <;> simp_all [kept] <;> omega
    have hh : NatRun (mask k) (goal k) s
        ((if neg then a ^^^ mask k else a) :: kept keep a (zs.erase a)) :=
      Run.perm ((keep_perm pr keep a).cons _) h
    have hh' := hg _ hh
    have hc : care = mask k := rfl
    unfold moves
    rw [Bool.or_eq_true]
    left
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true step, List.any_eq_true.mpr ⟨_, picks_erase ha, ?_⟩⟩
    have hextra (ht : keep = true) : good ((if neg then a ^^^ mask k else a) :: zs) = true := by
      subst keep
      exact hg _ (Run.perm (p.cons _) h)
    have htwo (ht : keep = true) : 2 ≤ s + 2 - zs.length := by
      subst keep
      simp only [kept, if_true, List.length_cons] at hw hlen
      omega
    cases neg <;> cases keep <;>
      simp [hc, kept] at hh' hextra htwo <;> simp [hc, hh', hextra, htwo]
  | @two s a b rest conj ka kb h _ =>
    intro u he zs p good hg
    cases he
    have ha := p.mem_iff.mp (List.mem_cons_self (a := a) (l := b :: rest))
    have pr : (b :: rest).Perm (zs.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
    have hb := pr.mem_iff.mp (List.mem_cons_self (a := b) (l := rest))
    have pr' : rest.Perm ((zs.erase a).erase b) := (pr.trans (List.perm_cons_erase hb)).cons_inv
    have hw := run_len h
    have hlen := p.length_eq
    have hh : NatRun (mask k) (goal k) s
        ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b ((zs.erase a).erase b))) :=
      Run.perm ((keep_perm (keep_perm pr' kb b) ka a).cons _) h
    have hh' := hg _ hh
    unfold moves
    rw [Bool.or_eq_true]
    right
    apply List.any_eq_true.mpr
    refine ⟨_, picks_erase ha, List.any_eq_true.mpr ⟨_, picks_erase hb, ?_⟩⟩
    have hextra (ha' : ka = true) (hb' : kb = true) :
        good ((if conj then a &&& b else a ||| b) :: zs) = true := by
      subst ka
      subst kb
      exact hg _ (Run.perm (p.cons _) h)
    have hone (ht : ka = true ∨ kb = true) : 1 ≤ s + 2 - zs.length := by
      simp only [List.length_cons] at hlen
      cases ka <;> cases kb <;> simp [kept] at ht hw <;> omega
    have htwo (ha' : ka = true) (hb' : kb = true) : 2 ≤ s + 2 - zs.length := by
      subst ka
      subst kb
      simp only [kept, if_true, List.length_cons] at hw hlen
      omega
    dsimp only
    cases conj <;> cases ka <;> cases kb <;>
      simp [kept] at hh' hextra hone htwo <;> simp [hh', hextra, hone, htwo]

private theorem binSearch_lt (fuel key depth lo hi : Nat) (h : lo < hi) :
    binSearch fuel key depth lo hi < hi := by
  induction depth generalizing lo hi with
  | zero => exact h
  | succ d ih =>
    rw [binSearch]
    split
    · dsimp only
      split
      · exact ih _ _ (by omega)
      · exact lt_trans (ih _ _ (by omega)) (by omega)
    · exact h

private theorem lookup_run {t : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) t ws) (hl : lookup t ws = true) :
    ∃ i < layerCount[t]!, NatRun (mask k) (goal k) t (stateAt t i) := by
  by_cases hn : layerCount[t]! = 0
  · simp [lookup, hn] at hl
  · have hm : ws.isPerm (stateAt t (binSearch t (bankHash ws) 10 0 layerCount[t]!)) = true := by
      simpa [lookup, hn] using hl
    exact ⟨_, binSearch_lt _ _ _ _ _ (Nat.pos_of_ne_zero hn), Run.perm (List.isPerm_iff.mp hm) h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem barrier_no (hc : ∀ t ≤ 7, ∀ i < layerCount[t]!, closed t i = true) :
    ∀ t ≤ 7, ∀ i < layerCount[t]!, ¬ NatRun (mask k) (goal k) t (stateAt t i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht i hi h
    have hh := hc t ht i hi
    cases t with
    | zero =>
      simp [closed, zero_done h rfl, show target = goal k from rfl] at hh
    | succ t =>
      have hbad (ys) (hy : NatRun (mask k) (goal k) t ys) :
          (covers t ys && !lookup t ys) = true := by
        rw [covers_of_run hy, Bool.true_and]
        cases hl : lookup t ys with
        | false => rfl
        | true =>
          obtain ⟨j, hj, hr⟩ := lookup_run hy hl
          exact False.elim (ih _ (by omega) (by omega) _ hj hr)
      have hm := moves_run h t rfl _ (List.Perm.refl _) _ hbad
      simp [closed, hm] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hardFive (x : Fin 5 → Bool) : Bool :=
  (4294764544 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rows := rowPairs.map Prod.fst ++ rowPairs.map Prod.snd

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hardFive_lower (hc : ∀ t ≤ 7, ∀ i < layerCount[t]!, closed t i = true) :
    ∀ s, HasCircuitSize 5 hardFive s → 8 ≤ s := by
  intro s h
  by_contra! hs
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run hardFive
    ⟨fun _ => false, fun _ => true, by decide⟩ s h
  have hm : mask k = 2 ^ rows.length - 1 := by decide
  have hr : NatRun (mask k) (encL hardFive rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn 5 => encL a rows)
      (fun a => by rw [hm]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  have hg : encL hardFive rows = goal k := by decide
  rw [hg] at hr
  have he : (List.ofFn fun (i : Fin 5) => (fun x : Fin 5 → Bool => x i)).map
      (fun a => encL a rows) = roots := by decide
  have hsub' : (ws.map fun a => encL a rows).Sublist roots := by rw [← he]; exact hsub.map _
  have hprop : ∀ zs ∈ roots.sublists, zs ≠ roots → (cov k zs &&& lo k) ≠ lo k := by decide +kernel
  have hr_eq : (ws.map fun a => encL a rows) = roots := by
    by_contra he
    exact hprop _ (List.mem_sublists.mpr hsub') he (required hr)
  rw [hr_eq] at hr
  have hnonempty : roots = 3951562573495094 :: [658809798378439, 1330752131040248, 2603597498940416, 4473477812715520] := rfl
  have hcap : NatRun (mask k) (goal k) 7 roots := by
    rw [hnonempty] at hr ⊢
    exact extend_run hr (by omega)
  have hp : roots.Perm (stateAt 7 0) := List.isPerm_iff.mp (by decide +kernel)
  exact barrier_no hc 7 (by decide) 0 (by decide) (Run.perm hp hcap)

private theorem block_join {fuel a start b : Nat}
    (ha : block fuel a start = true) (hb : block fuel b (start+a) = true) :
    block fuel (a+b) start = true := by
  induction a generalizing start with
  | zero => simpa using hb
  | succ a ih =>
    simp only [block, Bool.and_eq_true] at ha
    rw [Nat.succ_add, block, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

private theorem block_at {fuel n start : Nat} (h : block fuel n start = true) :
    ∀ i, start ≤ i → i < start+n → closed fuel i = true := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    simp only [block, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer4 : block 4 3 0 = true := chk4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer5 : block 5 66 0 = true := (@block_join 5 30 0 36 (@block_join 5 12 0 18 (@block_join 5 6 0 6 chk5_0 chk5_6) (@block_join 5 6 12 12 chk5_12 (@block_join 5 6 18 6 chk5_18 chk5_24))) (@block_join 5 18 30 18 (@block_join 5 6 30 12 chk5_30 (@block_join 5 6 36 6 chk5_36 chk5_42)) (@block_join 5 6 48 12 chk5_48 (@block_join 5 6 54 6 chk5_54 chk5_60))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer6 : block 6 38 0 = true := (@block_join 6 18 0 20 (@block_join 6 6 0 12 chk6_0 (@block_join 6 6 6 6 chk6_6 chk6_12)) (@block_join 6 12 18 8 (@block_join 6 6 18 6 chk6_18 chk6_24) (@block_join 6 6 30 2 chk6_30 chk6_36)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer7 : block 7 1 0 = true := chk7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_dag : ∀ t ≤ 7, ∀ i < layerCount[t]!, closed t i = true := by
  intro t ht i hi
  interval_cases t
  · change i < 0 at hi
    omega
  · change i < 0 at hi
    omega
  · change i < 0 at hi
    omega
  · change i < 0 at hi
    omega
  · change i < 3 at hi
    exact block_at layer4 i (Nat.zero_le _) hi
  · change i < 66 at hi
    exact block_at layer5 i (Nat.zero_le _) hi
  · change i < 38 at hi
    exact block_at layer6 i (Nat.zero_le _) hi
  · change i < 1 at hi
    exact block_at layer7 i (Nat.zero_le _) hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lower : ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 5 hardFive s → 8 ≤ s := hardFive_lower checked_dag

end PEqualNP.Outside.V_meta_112285__k11_aux.BaseB

namespace PEqualNP.Outside.V_meta_112285__k11_aux.MinorLower

def rowPairs : List (Nat × Nat) := [(2, 34), (3, 19), (3, 35), (4, 36), (5, 21), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 24), (16, 48), (17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (18, 22), (18, 26), (18, 50), (20, 21), (20, 22), (20, 28), (20, 52), (32, 34), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49), (0, 34), (1, 34), (2, 51), (2, 53), (2, 54), (2, 55), (2, 56), (2, 57), (2, 58), (2, 59), (2, 60), (2, 61), (2, 62), (2, 63)]
def k : Nat := 62
def low : Nat := 4611686018427387903
def care : Nat := 21267647932558653966460912964485513215
def target : Nat := 21267647932558653961849226946058125312
def roots : List Nat := [14181380020771212649416984949626712886, 17019138160763476389680822837032764359, 20011289289362849680593047556292609016, 21184917336234846999713099584204962816, 21263150308022720853291220320382877696, 21267645566442592223098295292421734400]
def samePositive : Array Nat := #[845524441759745, 4563402754, 17592186044420, 2199023255560, 69256347664, 35184372088864, 146028888128, 128, 256, 512, 67109888, 4398046513152, 1073745920, 70368744185856, 17179885568, 32768, 65536, 131072, 274878169088, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67109888, 8796227239936, 4563402754, 69256347664, 1073745920, 140739635838976, 4563402754, 146028888128, 17179885568, 34359738368, 69256347664, 146028888128, 274878169088, 549755813888, 845524441759745, 2199023255560, 4398046513152, 8796227239936, 17592186044420, 35184372088864, 70368744185856, 140739635838976, 845524441759745, 845524441759745, 1125899906842624, 2251799813685248, 4503599627370496, 9007199254740992, 18014398509481984, 36028797018963968, 72057594037927936, 144115188075855872, 288230376151711744, 576460752303423488, 1152921504606846976, 2305843009213693952]
def sameNegative : Array Nat := #[4610560118520545281, 6, 6, 8, 48, 48, 192, 192, 768, 768, 3072, 3072, 12288, 12288, 49152, 49152, 196608, 196608, 786432, 786432, 3145728, 3145728, 12582912, 12582912, 50331648, 50331648, 201326592, 201326592, 4026531840, 4026531840, 4026531840, 4026531840, 64424509440, 64424509440, 64424509440, 64424509440, 1030792151040, 1030792151040, 1030792151040, 1030792151040, 16492674416640, 16492674416640, 16492674416640, 16492674416640, 263882790666240, 263882790666240, 263882790666240, 263882790666240, 281474976710656, 562949953421312, 4610560118520545281, 4610560118520545281, 4610560118520545281, 4610560118520545281, 4610560118520545281, 4610560118520545281, 4610560118520545281, 4610560118520545281, 4610560118520545281, 4610560118520545281, 4610560118520545281, 4610560118520545281]

def unsigned (w : Nat) : Nat := low &&& (w ^^^ (w >>> k))
def signed (w : Nat) : Nat := (w >>> k) &&& (low ^^^ (w &&& low))

def union (p : Nat → Nat) (ws : List Nat) : Nat :=
  ws.foldl (fun soFar w => soFar ||| p w) 0

def uniqueMasks (ws : List Nat) : List Nat :=
  let sigs := ws.map signed
  let repeated := (sigs.foldl (fun (once, twice) w =>
    (once ||| w, twice ||| (once &&& w))) (0, 0)).2
  (sigs.map (fun w => w &&& (low ^^^ repeated))).filter (· != 0)

def findCommonAux (groups : Array Nat) (u v : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | fuel + 1 =>
      if u == 0 then none else
      let i := u.log2
      let vs := v &&& groups[i]!
      if vs == 0 then findCommonAux groups (u ^^^ (1 <<< i)) v fuel
      else some (i, vs.log2)

def findCommon (groups : Array Nat) (u v : Nat) : Option (Nat × Nat) :=
  findCommonAux groups u v k

def scoreWindow (u v : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let (i, j) ← findCommon samePositive u v
  let (p, q) ← findCommon sameNegative u v
  some (k + i, k + p, k + q, p, i, j)

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

def eval6 (a b c d e f v : Nat) : Nat :=
  value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

def rejectsPair (ws : List Nat) (u v : Nat) : Bool :=
  match scoreWindow u v with
  | none => false
  | some (a, b, c, d, e, f) =>
      (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f target

def pairAny (check : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | u :: us => us.any (check u) || pairAny check us

def rejects (ws : List Nat) : Bool :=
  pairAny (rejectsPair ws) (uniqueMasks ws)

def covers (fuel : Nat) (ws : List Nat) : Bool :=
  if ws.length == fuel + 1 then union signed ws == low && !rejects ws
  else union unsigned ws == low

def first : Nat := 14181380020771212649416984949626712886
def second : Nat := 21184917336234846999713099584204962816
def stateBlocks : Array Nat := #[
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddffddffffffc000000003fffff63fffffffffffffffc000fffffc000000fff333bb3ffff500000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f33333364fffffffffffffffc000fffffc000000fff333bb3fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f33333364fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f64,
  0xfffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffffffffffffc000fffffc000000ffff77bf7fffff1fffc000f03ffffc7fff3f377fffffcd8002f000f3ffff36f0e08bc88ff00fe000000f003fc03f840000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddffddfffffffffc00ff03fffffffff3d1dfdfffffd8002f000f3fffff64fffffe222aaaaab4000ff0000000000fff333bb3fffff00000000003ffffc0fff223fff555554800000fffc000000fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f33333365fffffffffffffffc000fffffc000000fff333bb3ffff500000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19bd99fffffe0000000003fffff0ccdc44244e0e0e1c00000000303030640000000000000000000000000000000fffffffffffffffc000fffffc000000fff3bbfbbfffffe000000f003fffff8ffff77bf7fffff1fffc000f03ffffc7aab3c047ccccccd8002f000f33333364fffffffffffffffc000fffffc000000fff222aa25000500000000000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddf75dffffefc000000003ffff36c0c000880f000f00000000003c003c04fffffffffffffffc000fffffc000000fff2222220000000000000000000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f33333365fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b519ffffee0000000003ffff30ccdc44ac4f0e0f1c000000003c303c64fffffffffffffffc000fffffc000000fff333bb3fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333365fffffe222aaaaab4000ff0000000000fff333bb3ffff500000000003fffc00fff223fff555554800000fffc000000fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff1d1dddfffffd8000000003fffff6fcfccffccfff0fffffc00ff03ffc3ff40000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55355ffffe1c000000003ffff06f0e08ac88fe00fe0000000003f003f04,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55bd5fffff1c000000003ffffc6f0e08a408ee00ee000000000330033040000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0fcfcce64ceee0efc0000000033303364fffffffffffffffc000fffffc000000fff222aa2f000f00000000003c003c0ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f33333365fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffffffffffffc000fffffc000000fff3bbfbbfffffe000000f003fffff8fff3f377fffffcd8002f000f3ffff36ccdc44bc4f0f0f1fffc000f03c3c3c74fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfcceeccfee0ffc000000003f303f64,
  0xfff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff50000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f12a8377aa55aa8000000ffffc03f850000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe67eeeeeefc002ff00f3333336fffe66be6f0f0f1fffc000f03c3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f85fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19bd99fffffe000000f003fffff8fff3d1dfdfffffd8002f000f3fffff6ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffeffefefefffffeff0ff3f3f3f7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfeccffe0ffc00000f003ff03fe50000000000000000000000000000000fffffeefefeeeffc002ff00f3f333f6fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ff50000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccd198bc45a5a5a8003ff0f003c3c38aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fffaf3cacfcfeccff8002f000f3f333f650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ff150c3f3030333027ffd0fff0c0ccc0950000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00fffe66be6f0f0f1fffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a408ee00ee0000000003300330ccdc44ac4f0e0f1c000000003c303c650000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8aab3c047ccccccd8002f000f33333365fffffe222aaaaab4000ff0000000000fff333bb3ffff500000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddff99ffffff400000f003fffff8ffffd577dffffedc002f000f3ffff36ccdc44bc4f0f0f1fffc000f03c3c3c75,
  0xfffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0ed57c8855aa557ffffff00003fc07ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddffddfffffffffc00ff03ffffffffc111991fffff00000000003ffffc0aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffffffffffffc000fffffc000000fff3bbfbbfffffe000000f003fffff8fff333333ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333365fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffff77bf7fffff1fffc000f03ffffc7fff3f377fffffcd8002f000f3ffff36fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f850000000000000000000000000000000ffffffefeffeeffc002fff0f3ff33fefffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccefccfef0fffffc000f03f3c3f750000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe67eeeeeefc002ff00f3333336fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f850000000000000000000000000000000fffffffffffffffc000fffffc000000fffe66be6f0f0f1fffc000f03c3c3c7fff3e267ecccccd8002f000f3333336ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f850000000000000000000000000000000fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360000000000000003fff000003ffffff50000000000000000000000000000000fffffffffffffffc000fffffc000000ffff77bf7fffff1fffc000f03ffffc7fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeeffc4efcfcecfdc002f000f3f333f650000000000000000000000000000000ffffffefeffeeffc002fff0f3ff33fefffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b519ffffee0000000003ffff30ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f3333336003eee66e00000ffffffffffc00003f50000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddff99ffffff400000f003fffff8ffdd55bd5fffff1fffc000f03ffffc7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b991fffffa0000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c385,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfcce64ceee0efc000000003330336c0c000880f000f00000000003c003c05fffffffffffffffc000fffffc000000fff222aa25000500000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff3d1dfdfffffd8002f000f3fffff6ffdd55bd5fffff1fffc000f03ffffc7f0e08bc88ff00fe000000f003fc03f850000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0aab3c047ccccccd8002f000f3333336030330033000f000003ff00fc003c0050000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19bd99fffffe000000f003fffff8ffdd55bd5fffff1fffc000f03ffffc7aab3c047ccccccd8002f000f33333365fffffe222aaaaab4000ff0000000000fff222aa2f000f00000000003c003c0fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc075fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffebe6fafafbc000ff0f00000000fffffe67eeeeeefc002ff00f3333336fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f850000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f650000000000000000000000000000000fffffebe6fafafbc000ff0f00000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8aab3c047ccccccd8002f000f333333650000000000000000000000000000000ffffffeaaffaaff4000fff000000000fffffe67eeeeeefc002ff00f3333336fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3bbfbbfffffe000000f003fffff8fff3f377fffffcd8002f000f3ffff36fff223fff555554800000fffc000000ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff5fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f66fffffffffffffffc000fffffc000000fff2222220000000000000000000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333366,
  0xfff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323ba9e65a5a5abffcff0f03c3c3c750000000000000000000000000000000fffffffffffffffc000fffffc000000fff3f377fffffcd8002f000f3ffff36fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c75fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffffd577dffffedc002f000f3ffff36ffdd55bd5fffff1fffc000f03ffffc7f0e08bc88ff00fe000000f003fc03f850000000000000000000000000000000fffffffffffffffc000fffffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000cccccc0000fffffffffffc0003ff50000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcdcccdd8002f000f333333650000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe67eeeeeefc002ff00f3333336fff2abeaaff00fe000000f003fc03f8ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f3333336332e6743ba5a5a57ffc00f0ffc3c3c750000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00faf3ca47ceeccef8002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc467cececedc002f000f333333650000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00fff2abeaaff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a155aa55aabfff000ffc03fc07ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fff2222220000003fff000003ffffffff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff3db57dffffef8002f000f3ffff36ffe19bd99fffffe000000f003fffff8ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddfbd5fffffbfffc000f03ffffc7ffe19bd99fffffe000000f003fffff8aab3c047ccccccd8002f000f333333650000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff2abfffff55fe800000fffc000000ffe19b111ffffaa0000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333365,
  0xfffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffeaa2faaafb4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991ffff500000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55bd5fffff1c000000003ffffc6f0e08bc88ff00fe000000f003fc03f850000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08ac88fe00fe0000000003f003f0ccdc44244e0e0e1c00000000303030650000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00fff3e267ecccccd8002f000f3333336f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55b91fffff14000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddf75dffffefc000000003ffff36f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffe8f0c0cccfcc0fd8000000003f303f650000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f6000001ddd555554bfff00ffffffffff50000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f65fffffe222aaaaab4000ff0000000000fff333bb3fffff00000000003ffffc0fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffffffffffffc000fffffc000000fff2abeaaff00fe000000f003fc03f8fff3e267ecccccd8002f000f3333336ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe67eeeeeefc002ff00f3333336fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe67eeeeeefc002ff00f3333336fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c75,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00eaf3c0cfcfcccfd8002f000f3f333f6030330033000f000003ff00fc003c0050000000000000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddddddffffffc000fffffc0000005fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f33333366fffffffffffffffc000fffffc000000fff222aa2f000f00000000003c003c0ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333366fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f33333366fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffffffffffffc000fffffc000000fff3bb333ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000ffffffeaaffaaff4000fff000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf200cfc54445480000000f000000050000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffe67ffff5f5f5c00000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f6000ddc000aaaaab7fffff0003ffffff50000000000000000000000000000000fffffffffffffffc000fffffc000000ffff77333ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333365fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff3d1dfdfffffd8002f000f3fffff6ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ff5fffffffffffffffc000fffffc000000fffffeaa2faaafb4000ff0003c003c0fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddfbd5fffffbfffc000f03ffffc7fff3db57dffffef8002f000f3ffff36f0e08bc88ff00fe000000f003fc03f85,
  0xfffffebe6fafafbc000ff0f00000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333650000000000000000000000000000000ffffffeaaffaaff4000fff000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00aab3c047ccccccd8002f000f33333363c3ccf74c0ff00ffffc00ff003fc03f50000000000000000000000000000000fffffeffefefefffffeff0ff3f3f3f7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55355ffffe1c000000003ffff06f0e08bc88ff00fe000000f003fc03f85fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f660000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000000000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ff50000000000000000000000000000000fffffffffffffffc000fffffc000000fff2abeaaff00fe000000f003fc03f8fffe66be6f0f0f1fffc000f03c3c3c7ff0111111ffff000000000003fffc00aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19bd99fffffe0000000003fffff0ccdc44bc4f0f0f1fffc000f03c3c3c750000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f333333650000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc45619a5a5a5400300f0fc3c3c38aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3bbfbbfffffe000000f003fffff8ffff77bf7fffff1fffc000f03ffffc7fff223fff555554800000fffc000000aab3c047ccccccd8002f000f333333650000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f75eaa55aa554000fff003fc03f85fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff222aa25000500000000000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00c3c3308b3f00ff00003ff00ffc03fc0aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333365,
  0xfffffe222aaaaab4000ff0000000000fffeefeaaffa0ff400000f003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffe19b111ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eef3c067ccccccd8002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdddc200aaaaab7fffff0003ffffffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360000000000000003fff000003ffffff60000000000000000000000000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000089c88ff00fe000000f003fc03f860000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3ea67eeeccef8002f000f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc467cececedc002f000f3333336ccdc44200a0a0a1400000000000000060000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f75fff55ff55ffffffffffffffff60000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffe66222a0a0a14000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333366,
  0xfffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffff77333ffffa14000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f3333336000c449c4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff6fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7554023b83111110000000ff0c000000000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eef20067c44444480000000f0000000ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0fffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7afbff467ecceecdc002ff00f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffebe6fafafbc000ff0f00000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c700000045c44444480020000f33333366,
  0xfffffffffffffffc000fffffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddddddffffffffffffffffffffff60000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc003323bb43b0f0f0e0003fff0fc3c3c380f1f7437700ff01ffffff0ffc03fc076fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3bb333ffffaa0000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00faf3ca47ceeccef8002f000f3333336f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefffffff00f3ffffffaab20047c44444480000000f000000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abeaaff00fe000000f003fc03f8ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07600000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0eccfc88ffa0ff7ffc00f003ffc3ffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c847ceeccef8002f000f3ff33fe60000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1ffc377aaffabffffff0fffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefffffff00f3ffffff0f1f7437700ff01ffffff0ffc03fc07000ddc000aaaaab7fffff0003ffffff6,
  0xfffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b519ffffee0000000003ffff30f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336001e64eee000055fffffffffc0003ff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00faf3c247ccccccd8002f000f3333336f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc467cececedc002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c76fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe3fff00f003ffffffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff22267e44444480000000f0000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f83323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333360001994190f0f0e0003fff0fc3c3c386fffffe222aaaaab4000ff0000000000fff222aa2f000f00000000003c003c0fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdddcbc4fafafbffffff0f03ffffffaab3c047ccccccd8002f000f3333336000c44000a0a0a17ffc000003c3c3c76,
  0xfffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffffffffffffc002ffffff333336fffffe222aaaaab4000ff0000000000fff22267e44444480000000f0000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc885f005e000000f0003c0038ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0eddfc88ffaaff7ffffff003ffffffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000088000aa00aa0000000003fc03f860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360022aacee00005ebffffffffc0003ff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe66be6f0f0f1fffc000f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fff3e267ecccccd8002f000f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3e267ecccccd8002f000f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f33333363f3fff77f0fff0ffffffffffc3ffc3f60000000000000000000000000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff6,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc450f051fffc000f0003c007aab3c047ccccccd8002f000f333333660000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c380f1f7437700ff01ffffff0ffc03fc07000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c380f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccefccfef0fffffc000f03f3c3f7f0e08bc88ff00fe000000f003fc03f860000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fffe66be6f0f0f1fffc000f03c3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00f0e003c88550054000000f000000000aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffffffffffffc000fffffc000000fff2abeaaff00fe000000f003fc03f8fff2222220000000000000000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c847ceeccef8002f000f3ff33fe000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e3ffffff0ffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1ffff000f03ffffffaab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00faf20247c44444480000000f0000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000d5400000aa017fffff000003fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfc447cececedfffef000f3f3f3f76,
  0xfffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc467cececedc002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c7000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abeaaff00fe000000f003fc03f8fffe66be6f0f0f1fffc000f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc467cececedc002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2aa67eee44ee80000000f3300330fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223ffff555f4800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe377aaffabffffff0ffc03fc07fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7422200aa014000ff000000000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe113111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08a880fa00fa0000000003c003c0aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336332223dff555554800000fffc00000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00fcfccfe88ffa0ff400000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00faf3ca47ceeccef8002f000f3333336f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcdcccdd8002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336030330177005f00bfffff0ffc03fc076,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff22267e44444480000000f0000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f0000000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f3e3bb43baf0fae0003fff0fc3c3c38f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff2aa222aa00aa0000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003300330ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c386fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefffffff00f3ffffff000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0000fff0fc00000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefffffff00f3ffffff60000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfcce200aaa0ab4000000000000000f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333366,
  0xfffffffffffffffc000fffffc000000fffe66222a0a0a14000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff003fff000003fffffff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abeaaff00fe000000f003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000001ddd555554bfff00ffffffffff0000019811111103ffd00ff0cccccc960000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c70000019811111103ffd00ff0cccccc960000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffffd577dffffedc002f000f3ffff36ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefffffff00f3fffffffffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f33333360001980000a0a0a0003ff00003c3c3860000000000000000000000000000000fffffeaa2faaafb4000ff0003c003c0fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffaab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00fff2222220000000000000000000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000001ddd555554bfff00ffffffffff00000045c44444480020000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c700000045c44444480020000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3e267ecccccd8002f000f3333336ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff6,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e003c88550054000000f000000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffffe667eececedc002f000f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff22267e44444480000000f0000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe67eeeeeefc002ff00f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fffe66be6f0f0f1fffc000f03c3c3c7fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe67eeeeeefc002ff00f3333336fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55355ffffe1c000000003ffff06f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfc447cececedfffef000f3f3f3f7000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00faf3ca47ceeccef8002f000f3333336f0e08bc88ff00fe000000f003fc03f83323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccd000bc45050508000000f000000006,
  0xfffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55b91fffff14000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc467cececedc002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000ffffffeaaffaaff4000fff000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffffffffffffc000fffffc000000fff2aa222aa00aa0000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fff223fff555554bfff00ffffffffffff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554800000fffc00000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7afbff467ecceecdc002ff00f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fffe66be6f0f0f1fffc000f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f860000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bdddff55febfff00ffffffffffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001c88550054000000f003fc03f860000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c380f1f7437700ff01ffffff0ffc03fc07000ddc000aaaaab7fffff0003ffffff6fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffff77fff55ff55fffffffffc03fc07ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f12203770055008000000ffc00000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffc0c0008805000500000000000000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c7000001ddd555554bfff00ffffffffff6,
  0xfff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3d847ccececf8003ff00f33f3f3e60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc000ff00f0000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffebe6fafafbc000ff0f00000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55bd5fffff1fffc000f03ffffc7ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19bd99fffffe000000f003fffff8ffe19b111ffffaa0000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefffffff00f3ffffff000ddc000aaaaab7fffff0003ffffff000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffccdc44a80f0a0f14000000003c003c0aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfeccffe0ffc00000f003ff03feccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefffffff00f3ffffff000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e08a000aa00aa0000000000000000aab3c047ccccccd8002f000f33333366,
  0xfffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff0000019811111103ffd00ff0cccccc960000000000000000000000000000000fffffe67eeeeeefffffff00f3fffffffffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7bbb3fa47ecececf8002ff00f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19bd99fffffe000000f003fffff8ffc111991fffff00000000003ffffc0ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f83323bb43b0f0f0e0003fff0fc3c3c38000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f83323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffeaa2faaafb4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffffffffffffc000fffffc000000fff3e267ecccccd8002f000f3333336fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991ffff500000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3bb63b0f0f0e0003fff0fc3c3c38fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfcce64ceee0efc000000003330336f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01c000ff0ffc00000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111111ffffa00000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333366,
  0xfffffe222aaaaab7fffff0003ffffffff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab4000ff000000000060000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f0303030660000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000ddd981bbbbbb7fffffff0fffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1221fff555554800000fffc00000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff3d1dfdfffffd8002f000f3fffff6ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c76fffffffffffffffc000fffffc000000fffffeaa2faaafb4000ff0003c003c0fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe66be6f0f0f1fffc000f03c3c3c7fff3e267ecccccd8002f000f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f860000000000000000000000000000000fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffff77bf7fffff1fffc000f03ffffc7fff333333ffff000000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f33333366,
  0xfffffebe6fafafbfffcff0f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f33333366fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3ffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffe66be6f0f0f1fffc000f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe66be6f0f0f1fffc000f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f3333336600000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f650000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3bbfbbfffffe000000f003fffff8fff333333ffff000000000003fffc00fff223fff555554800000fffc000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffeffefefefffffeff0ff3f3f3f7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44244e0e0e1c00000000303030660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00faf3ca47ceeccef8002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00feffce67ceeecefc002f000f3333336f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360001980000a0a0a3fffff0003ffffff60000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfcce200aaa0ab4000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0199111ffffaa0000000003fffff8f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf200cfc54445480000000f0000000ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff6,
  0xffffffeaaffaaff4000fff000000000fffffe67eeeeeefc002ff00f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc885f005e000000f0003c0038aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff2abeaaff00fe000000f003fc03f8ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00faf3ca47ceeccef8002f000f3333336f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c76fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333670000000000000000000000000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3bbfff5f5f5e8003fffffc3c3c38ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333633222343b050504000000f0fc00000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7abb3f047fcccfcd8003ff00ff333f3660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7fff222be65050508000000f00000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffeefffffff5ffc00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfc46bc4f0f0f1fffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3e267ecccccd8002f000f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f83323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccdbffff000f3ffffff6,
  0xfffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44ac4f0e0f1c000000003c303c6600000000000000000000000000000000000000000000000000000000000000fffffffffffffffc000fffffc000000fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333650000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000d5400000aa017fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0edde000aaaaab7fffff0003fffffff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffeaf3c0cfcfcccfd8002f000f3f333f6c0c000880f000f00000000003c003c060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffd111311ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000ffffff63bafafaf4003fff0fc3c3c38fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323ba0220a0a0a0000ff000000000060000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f83323bb43b0f0f0e0003fff0fc3c3c38000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000d5415500ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000c1d9813333327ffd0fff0cccccc960000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f33333366,
  0xfffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fff223fff555554800000fffc000000fff22267e44444480000000f0000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c047ceccced8002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0199111ffffaa0000000003fffff8f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff22267e44444480000000f0000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f3333336030330033000f000003ff00fc003c0060000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff6fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff222aa25000500000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc07000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc467cececedc002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffeeebe6faf0fbfffc000f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336ffffffba3bbbbbb7ffdffff0cccccc9fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc076,
  0xfffffe222aaaaab4000ff0000000000fffe6667ee4e4e5c0000000f3030306fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55bd5fffff1fffc000f03ffffc7ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff2abeaaff00fe000000f003fc03f8fff223fff555554800000fffc000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0d55111ffffa17ffc000003ffffc7f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdcccbc4faf0fbfffc000f03ffc3ffaab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aabfdc47ceeeeefffffff00f3ffffff3323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe66be6f0f0f1fffc000f03c3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc467cececedc002f000f33333363323bb43b0f0f0e0003fff0fc3c3c386,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddfbd5fffffbfffc000f03ffffc7ffe19b111ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38000ddc000aaaaab7fffff0003ffffff000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bbdff5f5f5ebfffffffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff2abeaaff00fe000000f003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3e267ecccccd8002f000f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc076fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f83323bb43b0f0f0e0003fff0fc3c3c380000019811111103ffd00ff0cccccc960000000000000000000000000000000fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000001981111110000000ff0c00000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefc002ff00f333333660000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe67eeeeeefc002ff00f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a1400000000000000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc076,
  0xffffffeaaffaaff4000fff000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00cfdf74bf7f0fff1ffffff0fffc3ffc7aab3c047ccccccd8002f000f33333360c1c4434400f001fffc000f0003c00760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcf08be88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc07000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07000001ddd555554bfff00ffffffffff60000000000000000000000000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ffe19b111ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000ffffffefeffeeffc002fff0f3ff33fefffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a408ee00ee0000000003300330ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f63323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003c003c0ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000cccccc0000fffffffffffc0003ff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7050c35b831133107ffd0fff0cccccc960000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab20047c44444480000000f000000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff3db57dffffef8002f000f3ffff36ffe19b111ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c76,
  0xfffffffffffffffc000fffffc000000fffe66be6f0f0f1fffc000f03c3c3c7fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aabfdc47ceeeeefffffff00f3ffffff3323bb43b0f0f0e0003fff0fc3c3c38000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc450f051fffc000f0003c007aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00cfdf74377a0ffa1ffffff0ffc03fc07ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffeefefeeeffc002ff00f3f333f6fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f03c003c0aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3f377fffffcd8002f000f3ffff36fff333333ffff000000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00faf3cacfcfeccff8002f000f3f333f6f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7faf3ca47ceeccef8002f000f3333336f0e08bc88ff00fe000000f003fc03f860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7150c3f3030333027ffd0fff0c0ccc0960000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff22267e44444480000000f0000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff6fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f33333367,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c76fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00eeffc467cececedc002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7554023b83111110000000ff0c00000060000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfd447ccceecdffffff00f333ff3760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333360c1c44bc450f051fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0d55111ffffa17ffc000003ffffc7f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f3333336000001419050504000300f0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abeaaff00fe000000f003fc03f8fff3e267ecccccd8002f000f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddf311ffffab4000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00faf3ca47ceeccef8002f000f3333336f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdcccbc4faf0fbfffc000f03ffc3ffaab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333630208bc885f005e000000f003fc03f860000000000000000000000000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff6,
  0xfffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f3333336332fff43bafafaf7ffffff0ffffffff60000000000000000000000000000000fffffebe6fafafbc000ff0f00000000fffffe67eeeeeefc002ff00f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00faf3ca47ceeccef8002f000f3333336f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fff2abeaaff00fe000000f003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abeaaff00fe000000f003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336003eee66e00000ffffffffffc00003f60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0eccfc88ffa0ff7ffc00f003ffc3ffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefc002ff00f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8bbb3fa47ecececf8002ff00f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333603033143b050f040003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b991fffffa0000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffff7637700ff01ffffff0ffc03fc07fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefffffff00f3ffffff0f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc45fddf5f5f5ffff00ffffffffffaab3c047ccccccd8002f000f33333360000009c4505050bffc000f03c3c3c76,
  0xfffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff3e267ecccccd8002f000f3333336fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f860000000000000000000000000000000ffffffba3bbbbbb7ffdffff0cccccc9fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c70000019811111103ffd00ff0cccccc960000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc070000019811111103ffd00ff0cccccc960000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c711003b9831313123ffd0fff0cccccc960000000000000000000000000000000ffffffba3bbbbbb7ffdffff0cccccc9fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08ac88fe00fe0000000003f003f0ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f3e3bbcbbff0ffe0003fff0fffc3ff8aab3c047ccccccd8002f000f333333630208b4080f000e000000f0003c003860000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000000155005500bfff000ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab20047c44444480000000f0000000000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8eeffc467cececedc002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc4efcfcecfdc002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8fff223eaa550054000000f000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00faf3ca47ceeccef8002f000f3333336f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000001ddd555554bfff00ffffffffff6,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fffddff99ffffff400000f003fffff8ffdd55311ffffa14000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07000ddc000aaaaab7fffff0003ffffff000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07000ddc000aaaaab7fffff0003ffffff6,
  0xfffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccd000bc45050508000000f0000000070000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfcce200aaa0ab4000000000000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3870000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff000ddc000aaaaab4000ff000000000070000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000ffffff63bafafaf4003fff0fc3c3c38fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333363f3fff77f0fff0ffffffffffc3ffc3f70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001419050504000300f0fc3c3c387,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0eddfc88ffaaff7ffffff003fffffff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3870000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff700000000000000000000000000000000000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe66be6f0f0f1fffc000f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7600000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffeefffffff5fffffc00ffffffc3fffff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdddcbc4fafafbffffff0f03ffffffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3bbfff5f5f5e8003fffffc3c3c38fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c387,
  0xfffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefffffff00f3ffffff000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c070000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffebe6fafafbc000ff0f00000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3870000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a14000000000000000ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c70000019811111103ffd00ff0cccccc970000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a880fa00fa0000000003c003c0ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360000000000000003fff000003ffffff7,
  0xfff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000ffffffffffffffffffcffffffc3c3c7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe377aaffabffffff0ffc03fc07fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc45fddf5f5f5ffff00ffffffffffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc45fddf5f5f5ffff00ffffffffffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffeaa2faaafb4000ff0003c003c0fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3e267ecccccd8002f000f3333336fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c76,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333680000000000000000000000000000000fff2abfffff55fe800000fffffc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00cfdf74bf7f0fff1ffffff0fffc3ffc7ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c380f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0eddfc88ffaaff7ffffff003fffffff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc070c1c4434400f001fffc000f0003c00770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f12203770055008000000ffc00000070000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe66be6f0f0f1fffc000f03c3c3c7fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffffffffffffc000fffffc000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c0008805000500000000000000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07700000000000000000000000000000000000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff6,
  0xfffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff223eaa550054000000f000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefffffff00f3ffffff60000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc070f1f7422200aa014000ff0000000000700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc467cececedc002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44a80f0a0f14000000003c003c0aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcf08bfccff50fe800000ff03fc03f8f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffffffffffffc002ffffff333336fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff222be65050508000000f00000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333367,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f3e3bbcbbff0ffe0003fff0fffc3ff8f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333633222343b050504000000f0fc00000070000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffff77fff55ff55fffffffffc03fc07fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3830208b4080f000e000000f0003c0038700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333363323ba0220a0a0a0000ff0000000000700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336600000000000000000000000000000000000000000000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff000001ddd555554bfff00ffffffffff600000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c70000019811111103ffd00ff0cccccc960000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c77,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eaf3c0cfcfcccfd8002f000f3f333f6ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c070000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f75fff55ff55ffffffffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddddddffffffffffffffffffffff700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f3333336600000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffc0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff22267e44444480000000f0000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aabfdc47ceeeeefffffff00f3ffffff000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1ffc377aaffabffffff0fffffffff70000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3870000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3870000000000000000000000000000000ffffff63bafafaf4003fff0fc3c3c38fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3870000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f33333367,
  0xfffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffffffffffffc000fffffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff000001ddd555554800000fffc00000070000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333363323bbdff5f5f5ebfffffffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554800000fffc000000700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a1400000000000000070000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f83323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff0000009c4505050bffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360000009c4505050bffc000f03c3c3c770000000000000000000000000000000ffffffefeffeeffc002fff0f3ff33fefffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c77,
  0xfffffffffffffffc000fffffc000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffdd55311ffffa14000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe377aaffabffffff0ffc03fc07fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360001980000a0a0a0003ff00003c3c3870000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe66be6f0f0f1fffc000f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333366,
  0xffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff700000000000000000000000000000000000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38000001ddd555554bfff00ffffffffff60000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff000001c88550054000000f003fc03f870000000000000000000000000000000fffffe222aaaaab7fffff0003fffffffffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8cfdf74bf7f0fff1ffffff0fffc3ffc7ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3860000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001c88550054000000f003fc03f870000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360c1c4434400f001fffc000f0003c00770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e003c88550054000000f000000000aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3870000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336332fff43bafafaf7ffffff0ffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3870000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3bbfff5f5f5e8003fffffc3c3c38fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abeaaff00fe000000f003fc03f8fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333367,
  0xfffffffeefffafffffcffff03ffc3fffffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff22267e44444480000000f0000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c760000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff333333ffff000000000003fffc00fff223fff555554800000fffc000000fff2222220000000000000000000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c387fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333680000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c70f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7422200aa014000ff000000000070000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abeaaff00fe000000f003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000d5400000aa017fffff000003fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000c44000a0a0a17ffc000003c3c3c77,
  0xfffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c380f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bdddff55febfff00fffffffffff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffe67ffff5f5f5fffc00ffffc3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bdddff55febfff00fffffffffff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccd000bc4f050f08000000f03c003c0aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00faf3ca47ceeccef8002f000f3333336f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8eeffc467cececedc002f000f3333336ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a1400000000000000070000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e0020000000000000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe66222a0a0a14000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000088000aa00aa0000000003fc03f870000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c387,
  0xffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffffffffffffc000fffffffc03f8fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000ffffffeaaffaaff4000fff000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c383323ba0220a0a0a0000ff000000000070000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcf003fcc555054800000ff00000000f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff000c44000a0a0a17ffc000003c3c3c770000000000000000000000000000000fffffe222aaaaab7fffff0003fffffffffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223ffff555f4800000ffffc003c0fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2aa222aa00aa0000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000ffff77fff55ff55fffffffffc03fc07fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000000a000a00000000000000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5c00000fffc000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333367,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc070f12203770055008000000ffc00000070000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fff223fff555554bfff00fffffffffffff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab4000ff000000000070000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554bfff00fffffffffffff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f3e3bbcbbff0ffe0003fff0fffc3ff8f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3870000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff3e267ecccccd8002f000f3333336fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c3833222343b050504000000f0fc000000700000000000000000000000000000000000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07000001ddd555554bfff00ffffffffff600000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0760000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336030330033000f000003ff00fc003c00700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333366,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffc111991fffff00000000003ffffc0f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffeffefefefffffeff0ff3f3f3f7fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c770000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdddcbc4fafafbffffff0f03ffffffccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ffe19b111ffffaa0000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc0770000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfc47fccf5f0f5fffc00ff03c3c3c7f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a408ee00ee0000000003300330ccdc44bc4f0f0f1fffc000f03c3c3c7700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccfe88ffa0ff400000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff000088000aa00aa0000000003fc03f870000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07000001ddd555554bfff00ffffffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccd0002000000000000000000000000aab3c047ccccccd8002f000f33333367,
  0xfffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44244e0e0e1c00000000303030670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333630208b4080f000e000000f0003c003870000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f33333367fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333680000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44bc4f0f0f1c000000f00000000aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3ffccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e003c88f500f4000000f003c003c0ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333670000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00faf3ca47ceeccef8002f000f3333336f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7600000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abeaaff00fe000000f003fc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccebc4faf0fbfffc000f03c3c3c7f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f333333660000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7000ddc000aaaaab7fffff0003ffffff70000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000000155005500bfff000ffc03fc0770000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c387,
  0xfffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f333333680000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c73323bb43b0f0f0e0003fff0fc3c3c38700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07000ddc000aaaaab7fffff0003ffffff60000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c380f1f7437700ff01ffffff0ffc03fc077,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00fcfccffccfff0fffffc00ff03ffc3fff0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07700000000000000000000000000000000000000000000000000000000000000ffffffeaaffaaff4000fff003fc03f8fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333367000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff600000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7c0c000880f000f00000000003c003c0aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff2abfffff55fe800000fffffc03f8fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000001ddd555554bfff00ffffffffff6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336600000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e003c88550054000000f000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccd000bc45050508000000f00000000aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336000ddc000aaaaab7fffff0003ffffff7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffe67eeeeeefc002ff00f3333336fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7600000000000000000000000000000000000000000000000000000000000000fffffebe6fafafbfffcff0f03c3c3c7fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8f0e08a000aa00aa0000000000000000ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333367,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000fff2222220000000000000000000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333367000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333360f1f7437700ff01ffffff0ffc03fc07600000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fffe67ffff5f5f5fffc00ffffc3c3c7fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f3333336700000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7ccdc44200a0a0a14000000000000000aab3c047ccccccd8002f000f33333367000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8aab3c047ccccccd8002f000f33333363323bb43b0f0f0e0003fff0fc3c3c38600000000000000000000000000000000000000000000000000000000000000fffffffffffffffc000fffffc000000fffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333367,
  0xfffffe222aaaaab4000ff0000000000fff223fff555554800000fffc000000ff0111111ffff000000000003fffc00f0e08bc88ff00fe000000f003fc03f8ccdc44bc4f0f0f1fffc000f03c3c3c7aab3c047ccccccd8002f000f33333366
]
def hashBlocks : Array Nat := #[
  0xfb2b8d86d0f7a3f560e653f50795d079,
  0xdbd02297dadc57b7c7fee77abc1e486fa531f61896f8366c8d52261382604c82798f0b1168e9c70262cdc4f34d87596d3520a6182c2f9874115d829708141f6f,
  0xfe339af7f9f76391f14784f4ed8e5fcce5bc9f80e3ec5447df29611c,
  0x19209fa0182caceb154ebe0c129e356a0ee620a90e65ea920e608dc20d489c2b0ad6f4c40a814a1a0a05f07508186d9a0526f01d008197e80069ea97002ec089,
  0x3ccbc3dc3a13e3bd37936d4f3708171636144c3635d3e7a3300c722f2dc4df472cdd9e842cb3258621cd841b1db997a31d94d95a1b0f65fb1ae1169b19bd8752,
  0x5af28033569a9ea5559a0d1f53b7e3d94cb5e1744c7f79734af2b8c748c6544b48a8f7f247719bb44565720d427244bf40f493ff3f9892653f2448c63d241925,
  0x85e5447a851d9ef37c66ad0f79095e8f76ef91bb71c9acb870d9b4d56d6cee216b9c9f136a630a5f6653ed055f179cc85e30b35f5d8e00ab5bef0d195b83bbed,
  0xac8b33ceaa718bd9a8a498f0a6a5e60ba1e10adda1d6303ea043988f9ae6cbe99a9265239618ae5594232ce5932f3a3090589a928c005eb28a1f779a86af8661,
  0xceba711eca365cf0c9e4e39fc581d717c421bb7cc1c8b1efc07c17c3bb8952a9badfc125bac9ae38ba9b1faab9bfadeab826a66ab524c058b4f3656ab3fb4edd,
  0xffad885dfa97fbdffa7d8c23f8b78c0ff7693a54f68bf082f250ff79f2429c09eeb2bc2cee530446eba3c10ce88a1a8ddf0e1339dd9840fcdb2f2966d54bec01,
  0xb6382e40b1919ea0b0acac00a9e52df0a387faa0a29fb500934225708b71b0207c3284d05d1114c05bca10204917c4503542a7b033ad1ab01b0a07e001dd954,
  0x150469ce14f7a26914582de213d2e488135e9ae9133ce2d2124d65ae1248f01d124781dd1242542d114e61780fd340710ebb45550ce9aab70ccd84fb0ca97945,
  0x1eea1f1a1de2c8951d00a66e1bb40c421babedd71b31fd101a92248d19593c3b1853f2fb182caceb1821993d175383e216b74e77162bcc62159a6c2915068fb3,
  0x2b25302e2a6d29b22a2cb61e290cc1b527aa581927493c9a25c94c3b251cd81e249225d82468a78523afd05b234ac57722bbdda620dbb91420b9cb96203d9c65,
  0x39b4d5973918903f38249d8a37bab376366c76723434d7bf32d804b13251897232195c4a31fd70ad2f2f0dc72e638caf2d6f99fa2d6a2b0c2c2a55c72b611c67,
  0x44efd1c544b268b743be7602433f802e431f7f8a4303b4b742aa70d83e2333f13d6884e73bd1f61f3b6db11f3b09a8503aca60ea3aa8c84c39f0477039ceaa2d,
  0x4da519a04d937b024d7a90884c9f884d4c91d12e4b27e4fa4b2223214ad4880c4aa64db04a27c32049af7073484bbf01479fa472468559984603fedb45ffd10f,
  0x547ff6ec5410c09553eb939053a17584534c1c1b532de1e5531631f0513b1a60510bbdd650df87ef50a0ff32502717f54ff069554f99e3fe4f3325404e95658f,
  0x604c26b15f9083045f39543d5f1faa405ed25f1f5dde6c6a5d6d91085d0b6d8d5bf459cb5b9f99d35b5f01f95999528d5880426456cbfa5855d807a354db7f74,
  0x681b6aeb67698c53668a8f1765861a2c6508321f6350621463060a3461d9487261578bbe6156b8b8613a8fa760f86b1560e555bd608dbc4f608475b9604ef372,
  0x74f57bcc747deab2740b6dc773e0cc7872f38edf70752a8c6fccb6f76efa73f96e8225be6dd629e46c748c906b2a5b7c6a1e152369c37abb68c3870d685d7f08,
  0x7ae060b77a1bbc3d79f85e1e79ec6e027936684d792a42127927c988784e367a77c11c327792fd6f776b2f3c772a7eb976ffba66769f0aba762ff014757b1fa8,
  0x854a51e483603f45832c546b8214b964807ae6d0806f36517f7b439c7eabddfc7e80b4f77e2cb4117d2c6bb47cdeeb137cb931cf7c4a410b7b1657e87b116b7b,
  0x8de679c38db9de4e8d276bdc8c4530eb8be059558b9bb92f8ae3df8c8ace8402895f127b892db78d88fcd3c188e1b7a188513b3787eb1a00871e9394862aa0df,
  0x99595f2f985c0d9f979f7d31974ad86494a5ca0693b1d751932f3a3092cb61c992847782922d9c8a90923a068f9a31998f89a2c08f1bee718f1a13488ed571cd,
  0xa19c21d6a1672b3ea15afef5a158537ca093af029f4eae779e1f35c29dfa1edb9d4654ce9d1ddd709d062c269c23c1199bd4604a9b32203a9aa1ed799a5f4678,
  0xaff5b3c6afb5e66cad993b2cac8b33ceaa581fb5a9951624a86cb851a843d4c7a775a7cfa6e72916a64ae3bea62aad41a55cf603a556f109a35d223ca2ad2635,
  0xb9328c21b730d081b70c64a8b6d3d4f2b687d3ebb61871f3b4b30076b2ef75aeb24fc506b1d2931fb1a467c6b1a26fd4b18116e9b127fc88b0c01d93b0b07511,
  0xc802da19c7e9aad1c7af095dc68b519cc47211a0c18be17fc159cda9c123629abe57c17abdd186febce26864bc6578bfbbe7d9bfbb1dbccbbaa0c1bab9d1dbcc,
  0xcfa3c066ce447487ce2e6a64ce17a93ccdb6c938cd3d7695ccc2d683cc11a94fcbd71eeecba38c77cb10bfe9caa98819c9e5aaddc8fdfec0c8e43976c8d4aea6,
  0xdd320270dbf5f904dbd6a7c5d81c5a8bd7801533d6c553e8d68c227ed5f5c093d5d16133d5592e4ed49bdfd2d322add8d2278635d12d0e9cd0fd3900cfcd5df6,
  0xe46ef168e3d15e39e3b20886e3ad346be35756b9e3153b49e2be15d1e1e77adbe182ee49e0a962e3e055936ddebb9c38de5d57adde404293dd84576ddd61c9ac,
  0xec66ff09ec4586fdeb72b406eb3ca477eb070d41eadb9c5eea66d86ae9847637e8c5b323e856f1c4e738532ce6c72e4de60ea3b9e5c3a6f4e4c93544e4a12720,
  0xf4b69189f40e77cdf3c61791f2e14971f1ed56bcf1cf2b78f0b5b3bef069e43af05ea7eaf030a97bef1b68b9eebfe6e3ee8a1908ed9aaa34ed5af1beed3d5f3d,
  0xfd0e24b8fce03034fc5599e0fc45f15efb284782f9eeabf1f99b909df8ab856af8721e2af8691e7af816330bf7390094f6140b20f607d639f5300812f4ba0a46,
  0xff73986ffeebfaadfdf807f8,
  0xbb473520b85919a09fba76b0990f13207c3284d07b1dde40776169406b94dc2068223df0649d6ec0555e4370548cc5d04fe740001a47d2f0064a7ea00192ec0,
  0x1c3e4e05185c693d17587c431550cda914cce21c145cdaf4133ce2d212d002cf1248f01d114e61780fe8fbef0f1f90e20f07b7600d50b5450c0f77c10bb9148f,
  0x2cc1c9b12b6b62aa2ab3226d2a6d29b227866e3e25690f3c248fc1f224751c872473807b22bbdda61f627e711f557abf1e36ce0b1de9c2961de27f851cb10864,
  0x3918903f38e70f5938249d8a35ef31043573267e351b208a34fb3e4f3284137431942cd9319020bf30a03a24309edd082f99541c2dee09592ddbf4972d6f99fa,
  0x467498f646321e93453e2bde4474f72043be760243be2cf243aa337f4309e85942b4fd27425af30c3fa6e5e73dae0f913cfdd9303af6f8cf3ac622a739b4d597,
  0x58fc063954bfa10b5459e52e514bff9f4f3325404e560e604d621bab4d175a414c9f884d4be102014ba5815f4ab5717c48f8f7f648b7898b488dadb8478940f9,
  0x6cb164ae6caa11586b2a126c6aceb4b669de0b826827889167e650c367698c53645f998a60e555bd608475b95f9083045f11260c5dde6c6a5c6723c959f39ba5,
  0x7ca70a747c22a5247a22139479ec6e027927c988778f8048769f0aba7682f04174ce012574c4494074a3dcf373b4775e728837b67230c77f7017494c6dde1261,
  0x8a9db92388e1b7a188c9685b88a3b87187d575a6862aa0df844a7b52834fecad82813114818f2e7380c33bc77fcf49127f7b439c7f797d897e858ad47dcb7962,
  0x9d5290639d062c269c5e9dae9b737d159acdf3a69a7f8a609a35295196b39b91961e9a0795897c3f93b1d751938754548ef728b38e0335fe8d4874b38ae3df8c,
  0xa73b2e8ca64ae3bea63004f5a62fa3a8a60d7227a556f109a53c1240a4e9a8d3a4a26360a3bd692ba22d91cea1da091fa01c11699ec2743e9e86c10b9de26552,
  0xba27364fb61871f3b56f1b78b3b836deb2c45fe8b2707f5db19c1bcfb0f08071b0de7b18b0b07511aeafd548ab1a1b74aa2628bfa9646a3ca95d1216a7a92b11,
  0xc51f55e1c3ca8328c2dca17bc26dbabdc1eb6fdac19d93c8c179c808c11d1ddac0f75e3ec0a9a113bea11382be3dfeaebc038a0abb841b2bbb01bfa1ba946f2a,
  0xd571c3e6d434b357d362c343d21d6bf6d1920e39d191ed09d10c7d9bcff7a5b3cf15108bcd9b8922ccd3ad12ccc2d683cbad1f06cb768689ca89e1eac61ab963,
  0xe11c821be0a6766ddfdf17a5dfaf8330df7a36c5df4d6843df39819ddebb907bde266e26d9e3b82dd964a88bd8010835d7801533d68c227ed60ac14ed5d16133,
  0xec66ff09ebc9a09fea3efd42e9bee537e815868de50d9ed0e4a39242e419ac1be3ad346be3a5b0d2e31dbc66e2c4c6d9e2be15d1e26da51be225b1e6e1434573,
  0xfb23a426fab3fd3ff9658396f9572a3cf90a997bf845f501f79e705af73c0fe0f4abd412f3c61791f1ed56bcefed244eeebfe6e3ee812d82ed5d87b0ed019c91,
  0xfeb98a84fe996f15fdf807f8fb35897d,
  0x9a7f8a608e0335fe7fcf49125f9083044d621bab453e2bde43be2cf23918903f38249d8a34fb3e4f319020bf24751c87145cdaf41248f01d068223df0555e437,
  0xe419ac1bd68c227ec0a9a113aa2628bfa556f1099c5e9dae,
  0x38249d8a
]
def layerOffset : Array Nat := #[
  0,
  0,
  0,
  0,
  1,
  3,
  10,
  36,
  54,
  56
]
def layerCount : Array Nat := #[
  0,
  0,
  0,
  4,
  23,
  112,
  403,
  276,
  22,
  1
]
def field (w a i : Nat) := (a >>> (w*i)) &&& (2^w-1)

def dagWord (payload : Array Nat) (width fuel id : Nat) :=
  field width payload[layerOffset[fuel]! + id / 16]! (id % 16)

def hashAt (fuel id : Nat) : Nat := dagWord hashBlocks 32 fuel id

def stateAt (fuel id : Nat) : List Nat :=
  let d := dagWord stateBlocks (4 + 124 * (fuel + 1)) fuel id
  (List.range (d % 16)).map fun j => field 124 (d >>> 4) j

def wordHash (w : Nat) :=
  (w % 11400714819323198549 + 317)^3 % 11400714819323198549 + 1

def bankHash (ws : List Nat) :=
  (ws.foldl (fun total w => total + wordHash w) 0) % 4294967291

def binSearch (fuel key : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if lo+1 < hi then
      let m := (lo+hi)/2
      if hashAt fuel m ≤ key then binSearch fuel key n m hi
      else binSearch fuel key n lo m
    else lo

def lookup (fuel : Nat) (ws : List Nat) : Bool :=
  let count := layerCount[fuel]!
  if count == 0 then false else
  let id := binSearch fuel (bankHash ws) 10 0 count
  ws.isPerm (stateAt fuel id)

def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | a :: as => (a, as) :: (picks as).map (fun (b, bs) => (b, a :: bs))

def marked (w : Nat) : Bool :=
  w == first || w == second

def proper (bank : List Nat) (z : Nat) : Bool :=
  z != 0 && z != care && !bank.contains z

def mayRead (a b : Nat) (join keepA keepB : Bool) : Bool :=
  (!marked a || (join && !keepA && !marked b)) &&
  (!marked b || (join && !keepB))

def moves (slack : Nat) (bank : List Nat) (good : List Nat → Bool) : Bool :=
  (slack ≥ 1 && (picks bank).any (fun (a, as) =>
    let z := a ^^^ care
    !marked a && proper bank z &&
      (good (z :: as) || (slack ≥ 2 && good (z :: bank))))) ||
  (picks bank).any (fun (a, as) => (picks as).any fun (b, bs) =>
    let add (join : Bool) (z : Nat) :=
      let f (ka kb : Bool) (rest : List Nat) :=
        mayRead a b join ka kb && good (z :: rest)
      proper bank z && (f false false bs ||
        (slack ≥ 1 && (f true false (a :: bs) || f false true (b :: bs))) ||
        (slack ≥ 2 && f true true bank))
    add false (a &&& b) || add true (a ||| b))

def closed (fuel id : Nat) : Bool :=
  let bank := stateAt fuel id
  match fuel with
  | 0 => bank != [target]
  | t + 1 =>
      let slack := t + 2 - bank.length
      !( (slack ≥ 1 && covers t bank && !lookup t bank) ||
         moves slack bank (fun ws => covers t ws && !lookup t ws))

def block (fuel : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | d+1, start => closed fuel start && block fuel d (start+1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk3_0 : block 3 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk4_0 : block 4 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk4_6 : block 4 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk4_12 : block 4 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk4_18 : block 4 5 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_0 : block 5 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_6 : block 5 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_12 : block 5 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_18 : block 5 6 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_24 : block 5 6 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_30 : block 5 6 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_36 : block 5 6 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_42 : block 5 6 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_48 : block 5 6 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_54 : block 5 6 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_60 : block 5 6 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_66 : block 5 6 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_72 : block 5 6 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_78 : block 5 6 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_84 : block 5 6 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_90 : block 5 6 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_96 : block 5 6 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_102 : block 5 6 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk5_108 : block 5 4 108 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_0 : block 6 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_6 : block 6 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_12 : block 6 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_18 : block 6 6 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_24 : block 6 6 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_30 : block 6 6 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_36 : block 6 6 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_42 : block 6 6 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_48 : block 6 6 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_54 : block 6 6 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_60 : block 6 6 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_66 : block 6 6 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_72 : block 6 6 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_78 : block 6 6 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_84 : block 6 6 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_90 : block 6 6 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_96 : block 6 6 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_102 : block 6 6 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_108 : block 6 6 108 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_114 : block 6 6 114 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_120 : block 6 6 120 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_126 : block 6 6 126 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_132 : block 6 6 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_138 : block 6 6 138 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_144 : block 6 6 144 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_150 : block 6 6 150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_156 : block 6 6 156 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_162 : block 6 6 162 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_168 : block 6 6 168 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_174 : block 6 6 174 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_180 : block 6 6 180 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_186 : block 6 6 186 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_192 : block 6 6 192 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_198 : block 6 6 198 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_204 : block 6 6 204 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_210 : block 6 6 210 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_216 : block 6 6 216 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_222 : block 6 6 222 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_228 : block 6 6 228 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_234 : block 6 6 234 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_240 : block 6 6 240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_246 : block 6 6 246 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_252 : block 6 6 252 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_258 : block 6 6 258 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_264 : block 6 6 264 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_270 : block 6 6 270 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_276 : block 6 6 276 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_282 : block 6 6 282 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_288 : block 6 6 288 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_294 : block 6 6 294 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_300 : block 6 6 300 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_306 : block 6 6 306 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_312 : block 6 6 312 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_318 : block 6 6 318 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_324 : block 6 6 324 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_330 : block 6 6 330 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_336 : block 6 6 336 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_342 : block 6 6 342 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_348 : block 6 6 348 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_354 : block 6 6 354 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_360 : block 6 6 360 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_366 : block 6 6 366 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_372 : block 6 6 372 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_378 : block 6 6 378 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_384 : block 6 6 384 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_390 : block 6 6 390 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_396 : block 6 6 396 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk6_402 : block 6 1 402 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_0 : block 7 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_6 : block 7 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_12 : block 7 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_18 : block 7 6 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_24 : block 7 6 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_30 : block 7 6 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_36 : block 7 6 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_42 : block 7 6 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_48 : block 7 6 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_54 : block 7 6 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_60 : block 7 6 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_66 : block 7 6 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_72 : block 7 6 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_78 : block 7 6 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_84 : block 7 6 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_90 : block 7 6 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_96 : block 7 6 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_102 : block 7 6 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_108 : block 7 6 108 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_114 : block 7 6 114 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_120 : block 7 6 120 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_126 : block 7 6 126 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_132 : block 7 6 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_138 : block 7 6 138 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_144 : block 7 6 144 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_150 : block 7 6 150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_156 : block 7 6 156 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_162 : block 7 6 162 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_168 : block 7 6 168 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_174 : block 7 6 174 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_180 : block 7 6 180 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_186 : block 7 6 186 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_192 : block 7 6 192 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_198 : block 7 6 198 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_204 : block 7 6 204 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_210 : block 7 6 210 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_216 : block 7 6 216 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_222 : block 7 6 222 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_228 : block 7 6 228 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_234 : block 7 6 234 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_240 : block 7 6 240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_246 : block 7 6 246 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_252 : block 7 6 252 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_258 : block 7 6 258 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_264 : block 7 6 264 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk7_270 : block 7 6 270 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk8_0 : block 8 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk8_6 : block 8 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk8_12 : block 8 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk8_18 : block 8 4 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chk9_0 : block 9 1 0 = true := by decide +kernel

open PEqualNP.Outside.V_meta_112285__k11_aux.General

inductive GuardRun : Nat → List Nat → Prop
  | done : GuardRun 0 [target]
  | perm {s a b} : a.Perm b → GuardRun s a → GuardRun s b
  | skip {s ws} : GuardRun s ws → GuardRun (s+1) ws
  | one {s a r} (save : Bool) :
      marked a = false → proper (a :: r) (a ^^^ care) = true →
      GuardRun s ((a ^^^ care) :: kept save a r) → GuardRun (s+1) (a :: r)
  | two {s a b r} (join ka kb : Bool) :
      mayRead a b join ka kb = true →
      proper (a :: b :: r) (if join then a ||| b else a &&& b) = true →
      GuardRun s ((if join then a ||| b else a &&& b) :: kept ka a (kept kb b r)) →
      GuardRun (s+1) (a :: b :: r)

lemma GuardRun.nonempty {s ws} (h : GuardRun s ws) : ws ≠ [] := by
  induction h with
  | done => simp
  | perm p _ ih =>
    intro hh
    exact ih (List.perm_nil.mp (hh ▸ p))
  | skip _ ih => exact ih
  | one => simp
  | two => simp

lemma GuardRun.unrestricted {s ws} (h : GuardRun s ws) : NatRun (mask k) (goal k) s ws := by
  induction h with
  | done => exact Run.done
  | perm p _ ih => exact Run.perm p ih
  | skip hu ih =>
    rename_i _ bank
    cases bank with
    | nil => exact False.elim (GuardRun.nonempty hu rfl)
    | cons a as => exact Run.one false false ih
  | one keep _ _ _ ih => exact Run.one true keep ih
  | two join ka kb _ _ _ ih =>
    cases join
    · exact Run.two true ka kb ih
    · exact Run.two false ka kb ih

lemma proper_perm {a b : List Nat} (p : a.Perm b) (z : Nat) : proper a z = proper b z := by
  unfold proper
  have hl : a.contains z = b.contains z := by
    apply Bool.eq_iff_iff.mpr
    exact List.contains_iff_mem.trans (p.mem_iff.trans List.contains_iff_mem.symm)
  rw [hl]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def frontier (t : Nat) (bank : List Nat) (good : List Nat → Bool) : Bool :=
  let slack := t + 2 - bank.length
  (slack ≥ 1 && good bank) || moves slack bank good

private theorem picks_erase {a : Nat} {ws : List Nat} (ha : a ∈ ws) :
    (a, ws.erase a) ∈ picks ws := by
  induction ws with
  | nil => simp at ha
  | cons b bs ih =>
    by_cases eq : a = b
    · subst b
      simp [picks]
    · have hab : a ∈ bs := (List.mem_cons.mp ha).resolve_left eq
      have he : (b == a) = false := by simp [Ne.symm eq]
      simp only [List.erase_cons, he, Bool.false_eq_true, if_false]
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨(a, bs.erase a), ih hab, rfl⟩

lemma frontier_complete {t : Nat} {ws : List Nat} (h : GuardRun t ws) :
    ∀ u, t = u+1 → ∀ zs, ws.Perm zs → ∀ good : List Nat → Bool,
      (∀ y, GuardRun u y → good y = true) → frontier u zs good = true := by
  induction h with
  | done => simp
  | perm p _ ih =>
    intro u he zs q good hg
    exact ih u he _ (p.trans q) good hg
  | @skip s ws h _ =>
    intro u he zs p good hg
    cases he
    have hh := run_len (GuardRun.unrestricted (GuardRun.perm p h))
    have hsl : 1 ≤ s + 2 - zs.length := by omega
    simp [frontier, hsl, hg _ (GuardRun.perm p h)]
  | @one s a r keep hmark hproper h _ =>
    intro u he zs p good hg
    cases he
    have ha := p.mem_iff.mp (List.mem_cons_self (a := a) (l := r))
    have pr : r.Perm (zs.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
    have hh : GuardRun s ((a ^^^ care) :: kept keep a (zs.erase a)) :=
      GuardRun.perm ((keep_perm pr keep a).cons _) h
    have hh' := hg _ hh
    have hlen := p.length_eq
    have hw := run_len (GuardRun.unrestricted h)
    have step : 1 ≤ s + 2 - zs.length := by cases keep <;> simp [kept] at hw hlen <;> omega
    have hextra (ht : keep = true) : good ((a ^^^ care) :: zs) = true := by
      subst keep
      exact hg _ (GuardRun.perm (p.cons _) h)
    have htwo (ht : keep = true) : 2 ≤ s + 2 - zs.length := by
      subst keep
      simp only [kept, if_true, List.length_cons] at hw hlen
      omega
    have hproper' : proper zs (a ^^^ care) = true := proper_perm p (a ^^^ care) ▸ hproper
    unfold frontier moves
    rw [Bool.or_eq_true]
    right
    rw [Bool.or_eq_true]
    left
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true step, List.any_eq_true.mpr ⟨_, picks_erase ha, ?_⟩⟩
    cases keep <;> simp [kept] at hh' hextra htwo <;>
      simp [hmark, hproper', hh', hextra, htwo]
  | @two s a b r join ka kb hmark hproper h _ =>
    intro u he zs p good hg
    cases he
    let z := if join then a ||| b else a &&& b
    have ha := p.mem_iff.mp (List.mem_cons_self (a := a) (l := b :: r))
    have pr : (b :: r).Perm (zs.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
    have hb := pr.mem_iff.mp (List.mem_cons_self (a := b) (l := r))
    have pr' : r.Perm ((zs.erase a).erase b) := (pr.trans (List.perm_cons_erase hb)).cons_inv
    have hh : GuardRun s (z :: kept ka a (kept kb b ((zs.erase a).erase b))) :=
      GuardRun.perm ((keep_perm (keep_perm pr' kb b) ka a).cons _) h
    have hh' := hg _ hh
    have hlen := p.length_eq
    have hw := run_len (GuardRun.unrestricted h)
    have hextra (ha' : ka = true) (hb' : kb = true) : good (z :: zs) = true := by
      subst ka
      subst kb
      exact hg _ (GuardRun.perm (p.cons _) h)
    have hone (ht : ka = true ∨ kb = true) : 1 ≤ s + 2 - zs.length := by
      simp only [List.length_cons] at hlen
      cases ka <;> cases kb <;> simp [kept] at ht hw <;> omega
    have htwo (ha' : ka = true) (hb' : kb = true) : 2 ≤ s + 2 - zs.length := by
      subst ka
      subst kb
      simp only [kept, if_true, List.length_cons] at hw hlen
      omega
    have hproper' : proper zs z = true := proper_perm p z ▸ hproper
    unfold frontier moves
    rw [Bool.or_eq_true]
    right
    rw [Bool.or_eq_true]
    right
    refine List.any_eq_true.mpr ⟨_, picks_erase ha, List.any_eq_true.mpr ⟨_, picks_erase hb, ?_⟩⟩
    dsimp only [z] at hh' hextra hproper'
    dsimp only
    cases join <;> cases ka <;> cases kb <;>
      simp [kept] at hh' hextra hone htwo hproper' <;>
      simp [hmark, hproper', hh', hextra, hone, htwo]

open PEqualNP.CircuitLowerBounds in
open Classical in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run_live_guarded (n : Nat) (gs : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hcl : CleanL n gs) (ho : o < n + gs.length) (enc : BFn n → Nat)
    (inv_enc : ∀ w, enc (invF w) = enc w ^^^ care)
    (and_enc : ∀ u v, enc (meetF u v) = enc u &&& enc v)
    (or_enc : ∀ u v, enc (joinF u v) = enc u ||| enc v)
    (out_enc : enc (val gs n o) = target)
    (hp_all : ∀ p < gs.length,
      proper ((liveList gs n o p).map (enc ∘ val gs n)) (enc (val gs n (n+p))) = true)
    (hn_guard : ∀ (p : Nat) (g : Gate) (a : Nat), gs[p]? = some g → g.op = .not → g.inputs = [a] →
      marked (enc (val gs n a)) = false)
    (hb_guard : ∀ (p : Nat) (g : Gate) (a b : Nat), gs[p]? = some g → (g.op = .and ∨ g.op = .or) →
      g.inputs = [a,b] →
      mayRead (enc (val gs n a)) (enc (val gs n b)) (decide (g.op = .or))
        (decide (Live n gs o (p+1) a)) (decide (Live n gs o (p+1) b)) = true) :
    ∀ d p, p + d = gs.length →
      GuardRun d ((liveList gs n o p).map (enc ∘ val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    apply GuardRun.perm (hperm.map (enc ∘ val gs n))
    simpa [out_enc] using GuardRun.done
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    have IH := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : Nat), g.op = .not → g.inputs = [j] →
          GuardRun (d+1) ((liveList gs n o p).map (enc ∘ val gs n)) := by
        intro j hop hinp
        have hmem (a : Nat) : a ∈ g.inputs ↔ a = j := by simp [hinp]
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have hval : enc (val gs n (n+p)) = enc (val gs n j) ^^^ care := by
          rw [← inv_enc]
          congr 1
          funext x
          rw [hvg x, hop, hinp]
          simp [GateOp.eval]
        have IH' := GuardRun.perm (hp2.map (enc ∘ val gs n)) IH
        rw [List.map_cons, kept_map, Function.comp_apply, hval] at IH'
        have hprop := hp_all p hplt
        rw [proper_perm (hp1.map (enc ∘ val gs n)), hval] at hprop
        exact GuardRun.perm (hp1.map (enc ∘ val gs n)).symm
          (GuardRun.one _ (hn_guard p g j hg hop hinp) hprop IH')
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · exact single j hop hinp
      · by_cases hjk : j = k
        · subst hjk
          have hsame : val gs n (n+p) = val gs n j := by
            funext x
            rw [hvg x, hinp]
            rcases hop with e | e <;> rw [e] <;> simp [GateOp.eval]
          have hmem : enc (val gs n j) ∈ ((liveList gs n o p).map (enc ∘ val gs n)) :=
            List.mem_map_of_mem (hin j (by simp [hinp]))
          have hfail := hp_all p hplt
          rw [hsame] at hfail
          simp [proper, hmem] at hfail
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have hval : enc (val gs n (n + p)) =
              (if decide (g.op = GateOp.or) then enc (val gs n j) ||| enc (val gs n k)
                else enc (val gs n j) &&& enc (val gs n k)) := by
            rcases hop with h | h <;> rw [h]
            · have hv : val gs n (n+p) = meetF (val gs n j) (val gs n k) := by
                funext x; rw [hvg x, h, hinp]; simp [GateOp.eval, meetF]
              simpa [hv] using and_enc (val gs n j) (val gs n k)
            · have hv : val gs n (n+p) = joinF (val gs n j) (val gs n k) := by
                funext x; rw [hvg x, h, hinp]; simp [GateOp.eval, joinF]
              simpa [hv] using or_enc (val gs n j) (val gs n k)
          have IH' := GuardRun.perm (hp2.map (enc ∘ val gs n)) IH
          rw [List.map_cons, kept_map, kept_map, Function.comp_apply, hval] at IH'
          have hprop := hp_all p hplt
          rw [proper_perm (hp1.map (enc ∘ val gs n)), hval] at hprop
          exact GuardRun.perm (hp1.map (enc ∘ val gs n)).symm
            (GuardRun.two _ _ _ (hb_guard p g j k hg hop hinp) hprop IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact GuardRun.skip (GuardRun.perm (hp.map (enc ∘ val gs n)) IH)

private theorem rejectPair_false {s : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) s ws) (ht : ws.length = s + 1) (u v : Nat) :
    rejectsPair ws u v = false := by
  cases he : scoreWindow u v with
  | none => simp [rejectsPair, he]
  | some window =>
    rcases window with ⟨a,b,c,d,e,f⟩
    simp only [rejectsPair, he]
    exact decide_eq_false (Nat.not_lt_of_ge (eval6_bound h ht a b c d e f))

private theorem pairAny_false (check : Nat → Nat → Bool) (xs : List Nat)
    (h : ∀ u v, check u v = false) : pairAny check xs = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [pairAny, ih, h]

private theorem rejects_false {s : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) s ws) (ht : ws.length = s + 1) :
    rejects ws = false :=
  pairAny_false _ _ (rejectPair_false h ht)

private theorem union_cons (p : Nat → Nat) (a : Nat) (ws : List Nat) :
    union p (a :: ws) = p a ||| union p ws := by
  have hf : ∀ acc ws, List.foldl (fun x w => x ||| p w) acc ws =
      acc ||| List.foldl (fun x w => x ||| p w) 0 ws := by
    intro acc ws
    induction ws generalizing acc with
    | nil => simp
    | cons u us ih =>
      simp only [List.foldl_cons, Nat.zero_or]
      rw [ih (acc ||| p u), ih (p u), Nat.or_assoc]
  unfold union
  simp only [List.foldl_cons, Nat.zero_or]
  exact hf _ _

private theorem union_projections (b : Bool) (ws : List Nat) :
    union (if b then signed else unsigned) ws =
      (if b then covUp k ws else cov k ws) &&& low := by
  have he : low = lo k := rfl
  have hs (a : Nat) : signed a = diffUp k a &&& low := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [signed, diffUp, ← he, Nat.testBit_and, Nat.testBit_xor]
    cases hw : low.testBit i <;> cases ha : a.testBit i <;> simp [hw, ha]
  induction ws with
  | nil => cases b <;> simp [union, cov, covUp]
  | cons a ws ih =>
    rw [union_cons, ih]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, cov, covUp]
    · rw [unsigned, diff, Nat.and_comm low]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_or, Nat.testBit_and]
      cases low.testBit i <;> simp
    · rw [hs]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_or, Nat.testBit_and]
      cases low.testBit i <;> simp

private theorem covers_of_run {s : Nat} {ws : List Nat}
    (h : NatRun (mask k) (goal k) s ws) : covers s ws = true := by
  have he : low = lo k := rfl
  by_cases ht : ws.length = s + 1
  · have hp := required_up h ht
    have hu : union signed ws = covUp k ws &&& low := union_projections true ws
    simp [covers, ht, hu, he, hp, rejects_false h ht]
  · have hp := required h
    have hu : union unsigned ws = cov k ws &&& low := union_projections false ws
    simp [covers, ht, hu, he, hp]

private theorem binSearch_lt (fuel key depth lo hi : Nat) (h : lo < hi) :
    binSearch fuel key depth lo hi < hi := by
  induction depth generalizing lo hi with
  | zero => exact h
  | succ d ih =>
    rw [binSearch]
    split
    · dsimp only
      split
      · exact ih _ _ (by omega)
      · exact lt_trans (ih _ _ (by omega)) (by omega)
    · exact h

private theorem lookup_run {t : Nat} {ws : List Nat}
    (h : GuardRun t ws) (hl : lookup t ws = true) :
    ∃ i < layerCount[t]!, GuardRun t (stateAt t i) := by
  by_cases hn : layerCount[t]! = 0
  · simp [lookup, hn] at hl
  · have hm : ws.isPerm (stateAt t (binSearch t (bankHash ws) 10 0 layerCount[t]!)) = true := by
      simpa [lookup, hn] using hl
    exact ⟨_, binSearch_lt _ _ _ _ _ (Nat.pos_of_ne_zero hn), GuardRun.perm (List.isPerm_iff.mp hm) h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem barrier_no (hc : ∀ t ≤ 9, ∀ i < layerCount[t]!, closed t i = true) :
    ∀ t ≤ 9, ∀ i < layerCount[t]!, ¬ GuardRun t (stateAt t i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht i hi h
    have hh := hc t ht i hi
    cases t with
    | zero =>
      simp [closed, zero_done (GuardRun.unrestricted h) rfl, show target = goal k from rfl] at hh
    | succ t =>
      have hbad (ys) (hy : GuardRun t ys) :
          (covers t ys && !lookup t ys) = true := by
        rw [covers_of_run (GuardRun.unrestricted hy), Bool.true_and]
        cases hl : lookup t ys with
        | false => rfl
        | true =>
          obtain ⟨j, hj, hr⟩ := lookup_run hy hl
          exact False.elim (ih _ (by omega) (by omega) _ hj hr)
      have hm := frontier_complete h t rfl _ (List.Perm.refl _) _ hbad
      have hb : (!(frontier t (stateAt (t+1) i) (fun ws => covers t ws && !lookup t ws))) = true := by
        simpa only [frontier, closed, Bool.and_assoc] using hh
      rw [hm] at hb
      exact Bool.noConfusion hb

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def minorFn (x : Fin 6 → Bool) : Bool :=
  (18446744060823076864 : Nat).testBit (tableIndex x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def baseA (x : Fin 5 → Bool) : Bool := (4294899712 : Nat).testBit (tableIndex x)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def baseB (x : Fin 5 → Bool) : Bool := (4294764544 : Nat).testBit (tableIndex x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rows := rowPairs.map Prod.fst ++ rowPairs.map Prod.snd

private def firstRow : Array Nat := #[48, 49, 0, 1, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32, 63, 36, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 40, 44, 62, 64, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 93, 97, 112, 101, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123]

private theorem enc_injective : Function.Injective (fun f : BFn 6 => encL f rows) := by
  intro a b hab
  funext x
  have bound : ∀ x : Fin 6 → Bool, tableIndex x < 64 := by decide +kernel
  have encoded : ∀ x : Fin 6 → Bool, pt 6 (tableIndex x) = x := by decide +kernel
  have cell : ∀ r : Fin 64, ∃ h : firstRow[r.val]! < rows.length, rows[firstRow[r.val]!] = r.val := by decide +kernel
  let r : Fin 64 := ⟨tableIndex x,bound x⟩
  obtain ⟨hpos,hrow⟩ := cell r
  have hv := congrArg (fun w : Nat => w.testBit firstRow[r.val]!) hab
  rw [encL_testBit, encL_testBit] at hv
  rw [List.getD_eq_getElem _ _ (by simpa using hpos),
    List.getD_eq_getElem _ _ (by simpa using hpos)] at hv
  simpa only [List.getElem_map, hrow, r, encoded] using hv

private lemma guard_pad {s t : Nat} {ws : List Nat} (h : GuardRun s ws) (hst : s ≤ t) :
    GuardRun t ws := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact GuardRun.skip ih

open PEqualNP.Outside.V_meta_112285__k11_aux.Reader in
open PEqualNP.Outside.V_meta_112285__k11_aux.Elimination in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem minor_lower
    (lowerA : ∀ s, HasCircuitSize 5 baseA s → 8 ≤ s)
    (lowerB : ∀ s, HasCircuitSize 5 baseB s → 8 ≤ s)
    (closure : ∀ s ≤ 9, ∀ i < layerCount[s]!, closed s i = true) :
    ∀ s, HasCircuitSize 6 minorFn s → 10 ≤ s := by
  classical
  intro s hs
  by_contra! hcap
  obtain ⟨gs,o,hcl,hsize,hob,computed,hnconst,hnalias⟩ :=
    exists_semantic_clean minorFn ⟨fun _ => false, fun _ => true, by decide⟩ hs
  have hc0 : gs.length ≤ 9 := by omega
  have hCl : PEqualNP.Outside.V_meta_112285__k11_aux.General.CleanL 6 gs := hcl
  let enc : BFn 6 → Nat := fun w => encL w rows
  have inject : Function.Injective enc := enc_injective
  have hz : enc (fun _ => false) = 0 := by decide +kernel
  have hm : enc (fun _ => true) = care := by decide +kernel
  have heval (r : Nat) (x : Fin 6 → Bool) : val gs 6 r x = vl gs x r := rfl
  have ev : val gs 6 o = minorFn := funext computed
  have houtEnc : enc (val gs 6 o) = target := by rw [ev]; decide +kernel
  have hMarkA : enc (fun x : Fin 6 → Bool => x 0) = first := by decide +kernel
  have hMarkB : enc (fun x : Fin 6 → Bool => x 3) = second := by decide +kernel
  have hsupp (u : Fin 6) (dep : ∃ x : Fin 6 → Bool,
      minorFn (Function.update x u (!x u)) ≠ minorFn x) :
      u ∈ (PEqualNP.Outside.V_meta_112285__k11_aux.Elimination.suppsFrom gs (PEqualNP.Outside.V_meta_112285__k11_aux.Elimination.inputSupps 6)).getD o ∅ := by
    apply support_of_change
    obtain ⟨x,hx⟩ := dep
    refine ⟨x, ?_⟩
    change vl gs (Function.update x u (!x u)) o ≠ vl gs x o
    rw [computed, computed]
    exact hx
  have hFloorA : 8 ≤ (passG 5 gs 0 false).length := by
    apply restriction_count gs o hcl minorFn 0 false computed
    · exact ⟨fun _ => false, fun _ => true, by decide⟩
    · have he : (fun y => minorFn (Fin.insertNth (0 : Fin 6) false y)) = baseA := by decide +kernel
      rw [he]
      exact lowerA
  have hFloorB : 8 ≤ (passG 5 gs 3 false).length := by
    apply restriction_count gs o hcl minorFn 3 false computed
    · exact ⟨fun _ => false, fun _ => true, by decide⟩
    · have he : (fun y => minorFn (Fin.insertNth (3 : Fin 6) false y)) = baseB := by decide +kernel
      rw [he]
      exact lowerB
  have hnotConst (u : Fin 6) (c : Bool) (hn : minorFn (Fin.insertNth u false (fun _ => false)) ≠
      minorFn (Fin.insertNth u false (fun _ => true))) : stF 5 gs u false o ≠ Stat.const c := by
    intro he
    have one (y : Fin 5 → Bool) :
        (stF 5 gs u false o).val (PEqualNP.Outside.V_meta_112285__k11_aux.Elimination.wiresFrom (passG 5 gs u false) (List.ofFn y)) = minorFn (Fin.insertNth u false y) := by
      exact ((inv_stF 5 gs hcl u false y).2 o).2.trans (computed _)
    have e1 := one (fun _ => false)
    have e2 := one (fun _ => true)
    rw [he] at e1 e2
    exact hn (e1.symm.trans e2)
  have noA : ∀ c, stF 5 gs 0 false o ≠ Stat.const c := fun c => hnotConst 0 c (by decide)
  have noB : ∀ c, stF 5 gs 3 false o ≠ Stat.const c := fun c => hnotConst 3 c (by decide)
  obtain ⟨pA,gA,gAt,gAm,gAo,unA⟩ :=
    tight_false_reader gs o hcl 0 hc0 hFloorA (hsupp 0 (by decide +kernel)) noA
  obtain ⟨pB,gB,gBt,gBm,gBo,unB⟩ :=
    tight_false_reader gs o hcl 3 hc0 hFloorB (hsupp 3 (by decide +kernel)) noB
  have noOutA : o ≠ (0 : Fin 6) := fun he => noA false (he ▸ stF_self 5 gs 0 false)
  have noOutB : o ≠ (3 : Fin 6) := fun he => noB false (he ▸ stF_self 5 gs 3 false)
  have readersNe : pA ≠ pB := by
    intro same
    have gg : gA = gB := by
      have hh := gBt
      rw [← same] at hh
      exact Option.some.inj (gAt.symm.trans hh)
    subst pB
    subst gB
    let a := pt 6 17
    let b := pt 6 24
    have he := same_or_reader gs o hcl 0 3 (by decide) pA gA gAt gAo gAm gBm
      (fun p g hg hm => hm.elim (unA p g hg) (unB p g hg)) ⟨noOutA,noOutB⟩
      a b (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [computed, computed] at he
    exact (by decide +kernel : minorFn a ≠ minorFn b) he
  have markID (u : Nat) (hu : u < 6 + gs.length) :
      marked (enc (val gs 6 u)) = true → u = 0 ∨ u = 3 := by
    have identify (j : Fin 6) (hj : val gs 6 u = fun x => x j) : u = j := by
      by_cases hraw : u < 6
      · have hval := val_input gs 6 ⟨u,hraw⟩
        have htest := hval.symm.trans hj
        have hel : ∀ a b : Fin 6, (fun x : Fin 6 → Bool => x a) = (fun x => x b) → a = b := by
          intro a b eq
          by_contra! hab
          have e := congrFun eq (fun k => decide (k = a))
          simp [Ne.symm hab] at e
        exact congrArg Fin.val (hel _ _ htest)
      · have hwin : u = 6 + (u-6) := by omega
        exact False.elim (hnalias (u-6) (by omega) j (by omega) (fun x => by
          rw [← heval, ← hwin, ← heval, hj]
          exact (congrFun (val_input gs 6 j) x).symm))
    intro h
    unfold marked at h
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inl (identify 0 (inject (h.trans hMarkA.symm)))
    · exact Or.inr (identify 3 (inject (h.trans hMarkB.symm)))
  have reader_live {p : Nat} {g : Gate} (hp : gs[p]? = some g) {a : Nat}
      (ha : a ∈ g.inputs) (mark : marked (enc (val gs 6 a)) = true) :
      g.op = .or ∧ ¬ Live 6 gs o (p+1) a := by
    have hlt := cleanG_lt (hCl _ _ hp) a ha
    have hplen := (List.getElem?_eq_some_iff.mp hp).1
    rcases markID a (by omega) mark with rfl | rfl
    · have eq := unA p g hp ha
      subst p
      have eg : g = gA := Option.some.inj (hp.symm.trans gAt)
      refine ⟨eg ▸ gAo, ?_⟩
      rintro (e | ⟨i,hi,w,hw,hr,_⟩)
      · exact noOutA e.symm
      · have := unA i w hw hr
        omega
    · have eq := unB p g hp ha
      subst p
      have eg : g = gB := Option.some.inj (hp.symm.trans gBt)
      refine ⟨eg ▸ gBo, ?_⟩
      rintro (e | ⟨i,hi,w,hw,hr,_⟩)
      · exact noOutB e.symm
      · have := unB i w hw hr
        omega
  have hp_all : ∀ p < gs.length, proper ((liveList gs 6 o p).map (enc ∘ val gs 6))
      (enc (val gs 6 (6+p))) = true := by
    intro p hp
    have hzero : enc (val gs 6 (6+p)) ≠ 0 := fun h =>
      hnconst p hp false (fun x => congrFun (inject (h.trans hz.symm)) x)
    have hone : enc (val gs 6 (6+p)) ≠ care := fun h =>
      hnconst p hp true (fun x => congrFun (inject (h.trans hm.symm)) x)
    have hmem : enc (val gs 6 (6+p)) ∉ ((liveList gs 6 o p).map (enc ∘ val gs 6)) := by
      intro h
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
      have hb := ((mem_liveList _ _ _ _ _).mp hu).1
      apply hnalias p hp u hb
      exact fun x => congrFun (inject eq.symm) x
    simp [proper,hzero,hone,hmem]
  have hn_guard : ∀ (p : Nat) (g : Gate) (a : Nat), gs[p]? = some g →
      g.op = .not → g.inputs = [a] → marked (enc (val gs 6 a)) = false := by
    intro p g a hp hn hi
    cases hm : marked (enc (val gs 6 a))
    · rfl
    · have he := (reader_live hp (by simp [hi]) hm).1
      rw [hn] at he
      cases he
  have hb_guard : ∀ (p : Nat) (g : Gate) (a b : Nat), gs[p]? = some g →
      (g.op = .and ∨ g.op = .or) → g.inputs = [a,b] →
      mayRead (enc (val gs 6 a)) (enc (val gs 6 b)) (decide (g.op = .or))
        (decide (Live 6 gs o (p+1) a)) (decide (Live 6 gs o (p+1) b)) = true := by
    intro p g a b hp hop hi
    have ha : a ∈ g.inputs := by simp [hi]
    have hb : b ∈ g.inputs := by simp [hi]
    have la := cleanG_lt (hCl _ _ hp) a ha
    have lb := cleanG_lt (hCl _ _ hp) b hb
    have lp := (List.getElem?_eq_some_iff.mp hp).1
    have nab : a ≠ b := by
      intro h
      subst b
      apply hnalias p lp a la
      intro x
      rw [← heval, ← heval, val_gate 6 gs p g hp (cleanG_lt (hCl _ _ hp)), hi]
      rcases hop with ho | ho <;> simp [ho,GateOp.eval]
    cases hmA : marked (enc (val gs 6 a)) <;> cases hmB : marked (enc (val gs 6 b))
    · simp [mayRead,hmA,hmB]
    · obtain ⟨ho,hb'⟩ := reader_live hp hb hmB
      simp [mayRead,hmA,hmB,ho,hb']
    · obtain ⟨ho,ha'⟩ := reader_live hp ha hmA
      simp [mayRead,hmA,hmB,ho,ha']
    · rcases markID a (by omega) hmA with rfl | rfl <;>
        rcases markID b (by omega) hmB with rfl | rfl
      · exact (nab rfl).elim
      · exact (readersNe ((unA p g hp ha).symm.trans (unB p g hp hb))).elim
      · exact (readersNe ((unA p g hp hb).symm.trans (unB p g hp ha))).elim
      · exact (nab rfl).elim
  have maskEq : care = 2 ^ rows.length - 1 := by decide +kernel
  have run := run_live_guarded 6 gs o hCl hob enc
    (fun w => by rw [maskEq]; exact encL_inv w rows)
    (fun a b => encL_and a b rows) (fun a b => encL_or a b rows)
    houtEnc hp_all hn_guard hb_guard gs.length 0 (by omega)
  have root_eq : (List.ofFn fun (i : Fin 6) => (fun x : Fin 6 → Bool => x i)).map enc = roots := by
    decide +kernel
  have hroots : ((liveList gs 6 o 0).map (enc ∘ val gs 6)).Sublist roots := by
    have hw : (List.ofFn fun (i : Fin 6) => (fun x : Fin 6 → Bool => x i))
        = (List.range 6).map (val gs 6) := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs 6 ⟨i, by simpa using hi⟩).symm
    rw [← root_eq, hw, List.map_map]
    exact (List.filter_sublist).map _
  have hprop : ∀ zs ∈ roots.sublists, zs ≠ roots → (cov k zs &&& lo k) ≠ lo k := by decide +kernel
  have hr_eq : ((liveList gs 6 o 0).map (enc ∘ val gs 6)) = roots := by
    by_contra he
    exact hprop _ (List.mem_sublists.mpr hroots) he (required (GuardRun.unrestricted run))
  rw [hr_eq] at run
  have hcapRun : GuardRun 9 roots := guard_pad run hc0
  have permRoot : roots.Perm (stateAt 9 0) := List.isPerm_iff.mp (by decide +kernel)
  exact barrier_no closure 9 (by decide) 0 (by decide) (GuardRun.perm permRoot hcapRun)

private theorem block_join {fuel a start b : Nat}
    (ha : block fuel a start = true) (hb : block fuel b (start+a) = true) :
    block fuel (a+b) start = true := by
  induction a generalizing start with
  | zero => simpa using hb
  | succ a ih =>
    simp only [block, Bool.and_eq_true] at ha
    rw [Nat.succ_add, block, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

private theorem block_at {fuel n start : Nat} (h : block fuel n start = true) :
    ∀ i, start ≤ i → i < start+n → closed fuel i = true := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    simp only [block, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer3 : block 3 4 0 = true := chk3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer4 : block 4 23 0 = true := (@block_join 4 12 0 11 (@block_join 4 6 0 6 chk4_0 chk4_6) (@block_join 4 6 12 5 chk4_12 chk4_18))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer5 : block 5 112 0 = true := (@block_join 5 54 0 58 (@block_join 5 24 0 30 (@block_join 5 12 0 12 (@block_join 5 6 0 6 chk5_0 chk5_6) (@block_join 5 6 12 6 chk5_12 chk5_18)) (@block_join 5 12 24 18 (@block_join 5 6 24 6 chk5_24 chk5_30) (@block_join 5 6 36 12 chk5_36 (@block_join 5 6 42 6 chk5_42 chk5_48)))) (@block_join 5 30 54 28 (@block_join 5 12 54 18 (@block_join 5 6 54 6 chk5_54 chk5_60) (@block_join 5 6 66 12 chk5_66 (@block_join 5 6 72 6 chk5_72 chk5_78))) (@block_join 5 12 84 16 (@block_join 5 6 84 6 chk5_84 chk5_90) (@block_join 5 6 96 10 chk5_96 (@block_join 5 6 102 4 chk5_102 chk5_108)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer6 : block 6 403 0 = true := (@block_join 6 204 0 199 (@block_join 6 102 0 102 (@block_join 6 48 0 54 (@block_join 6 24 0 24 (@block_join 6 12 0 12 (@block_join 6 6 0 6 chk6_0 chk6_6) (@block_join 6 6 12 6 chk6_12 chk6_18)) (@block_join 6 12 24 12 (@block_join 6 6 24 6 chk6_24 chk6_30) (@block_join 6 6 36 6 chk6_36 chk6_42))) (@block_join 6 24 48 30 (@block_join 6 12 48 12 (@block_join 6 6 48 6 chk6_48 chk6_54) (@block_join 6 6 60 6 chk6_60 chk6_66)) (@block_join 6 12 72 18 (@block_join 6 6 72 6 chk6_72 chk6_78) (@block_join 6 6 84 12 chk6_84 (@block_join 6 6 90 6 chk6_90 chk6_96))))) (@block_join 6 48 102 54 (@block_join 6 24 102 24 (@block_join 6 12 102 12 (@block_join 6 6 102 6 chk6_102 chk6_108) (@block_join 6 6 114 6 chk6_114 chk6_120)) (@block_join 6 12 126 12 (@block_join 6 6 126 6 chk6_126 chk6_132) (@block_join 6 6 138 6 chk6_138 chk6_144))) (@block_join 6 24 150 30 (@block_join 6 12 150 12 (@block_join 6 6 150 6 chk6_150 chk6_156) (@block_join 6 6 162 6 chk6_162 chk6_168)) (@block_join 6 12 174 18 (@block_join 6 6 174 6 chk6_174 chk6_180) (@block_join 6 6 186 12 chk6_186 (@block_join 6 6 192 6 chk6_192 chk6_198)))))) (@block_join 6 102 204 97 (@block_join 6 48 204 54 (@block_join 6 24 204 24 (@block_join 6 12 204 12 (@block_join 6 6 204 6 chk6_204 chk6_210) (@block_join 6 6 216 6 chk6_216 chk6_222)) (@block_join 6 12 228 12 (@block_join 6 6 228 6 chk6_228 chk6_234) (@block_join 6 6 240 6 chk6_240 chk6_246))) (@block_join 6 24 252 30 (@block_join 6 12 252 12 (@block_join 6 6 252 6 chk6_252 chk6_258) (@block_join 6 6 264 6 chk6_264 chk6_270)) (@block_join 6 12 276 18 (@block_join 6 6 276 6 chk6_276 chk6_282) (@block_join 6 6 288 12 chk6_288 (@block_join 6 6 294 6 chk6_294 chk6_300))))) (@block_join 6 48 306 49 (@block_join 6 24 306 24 (@block_join 6 12 306 12 (@block_join 6 6 306 6 chk6_306 chk6_312) (@block_join 6 6 318 6 chk6_318 chk6_324)) (@block_join 6 12 330 12 (@block_join 6 6 330 6 chk6_330 chk6_336) (@block_join 6 6 342 6 chk6_342 chk6_348))) (@block_join 6 24 354 25 (@block_join 6 12 354 12 (@block_join 6 6 354 6 chk6_354 chk6_360) (@block_join 6 6 366 6 chk6_366 chk6_372)) (@block_join 6 12 378 13 (@block_join 6 6 378 6 chk6_378 chk6_384) (@block_join 6 6 390 7 chk6_390 (@block_join 6 6 396 1 chk6_396 chk6_402)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer7 : block 7 276 0 = true := (@block_join 7 138 0 138 (@block_join 7 66 0 72 (@block_join 7 30 0 36 (@block_join 7 12 0 18 (@block_join 7 6 0 6 chk7_0 chk7_6) (@block_join 7 6 12 12 chk7_12 (@block_join 7 6 18 6 chk7_18 chk7_24))) (@block_join 7 18 30 18 (@block_join 7 6 30 12 chk7_30 (@block_join 7 6 36 6 chk7_36 chk7_42)) (@block_join 7 6 48 12 chk7_48 (@block_join 7 6 54 6 chk7_54 chk7_60)))) (@block_join 7 36 66 36 (@block_join 7 18 66 18 (@block_join 7 6 66 12 chk7_66 (@block_join 7 6 72 6 chk7_72 chk7_78)) (@block_join 7 6 84 12 chk7_84 (@block_join 7 6 90 6 chk7_90 chk7_96))) (@block_join 7 18 102 18 (@block_join 7 6 102 12 chk7_102 (@block_join 7 6 108 6 chk7_108 chk7_114)) (@block_join 7 6 120 12 chk7_120 (@block_join 7 6 126 6 chk7_126 chk7_132))))) (@block_join 7 66 138 72 (@block_join 7 30 138 36 (@block_join 7 12 138 18 (@block_join 7 6 138 6 chk7_138 chk7_144) (@block_join 7 6 150 12 chk7_150 (@block_join 7 6 156 6 chk7_156 chk7_162))) (@block_join 7 18 168 18 (@block_join 7 6 168 12 chk7_168 (@block_join 7 6 174 6 chk7_174 chk7_180)) (@block_join 7 6 186 12 chk7_186 (@block_join 7 6 192 6 chk7_192 chk7_198)))) (@block_join 7 36 204 36 (@block_join 7 18 204 18 (@block_join 7 6 204 12 chk7_204 (@block_join 7 6 210 6 chk7_210 chk7_216)) (@block_join 7 6 222 12 chk7_222 (@block_join 7 6 228 6 chk7_228 chk7_234))) (@block_join 7 18 240 18 (@block_join 7 6 240 12 chk7_240 (@block_join 7 6 246 6 chk7_246 chk7_252)) (@block_join 7 6 258 12 chk7_258 (@block_join 7 6 264 6 chk7_264 chk7_270))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer8 : block 8 22 0 = true := (@block_join 8 12 0 10 (@block_join 8 6 0 6 chk8_0 chk8_6) (@block_join 8 6 12 4 chk8_12 chk8_18))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem layer9 : block 9 1 0 = true := chk9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_dag : ∀ t ≤ 9, ∀ i < layerCount[t]!, closed t i = true := by
  intro t ht i hi
  interval_cases t
  · change i < 0 at hi
    omega
  · change i < 0 at hi
    omega
  · change i < 0 at hi
    omega
  · change i < 4 at hi
    exact block_at layer3 i (Nat.zero_le _) hi
  · change i < 23 at hi
    exact block_at layer4 i (Nat.zero_le _) hi
  · change i < 112 at hi
    exact block_at layer5 i (Nat.zero_le _) hi
  · change i < 403 at hi
    exact block_at layer6 i (Nat.zero_le _) hi
  · change i < 276 at hi
    exact block_at layer7 i (Nat.zero_le _) hi
  · change i < 22 at hi
    exact block_at layer8 i (Nat.zero_le _) hi
  · change i < 1 at hi
    exact block_at layer9 i (Nat.zero_le _) hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cofactorLower : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 minorFn t → 10 ≤ t :=
  minor_lower PEqualNP.Outside.V_meta_112285__k11_aux.BaseA.lower PEqualNP.Outside.V_meta_112285__k11_aux.BaseB.lower checked_dag

end PEqualNP.Outside.V_meta_112285__k11_aux.MinorLower
namespace PEqualNP.Outside.V_meta_112285__k11_aux.Upper

open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[
  ⟨.or, [0, 2]⟩,
  ⟨.or, [1, 4]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.and, [7, 3]⟩,
  ⟨.or, [10, 8]⟩,
  ⟨.or, [9, 4]⟩,
  ⟨.and, [11, 12]⟩,
  ⟨.and, [13, 5]⟩,
  ⟨.or, [14, 6]⟩,
  ⟨.or, [12, 5]⟩,
  ⟨.and, [16, 15]⟩], 17⟩

theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by simp, by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem wit_correct (x : Fin 7 → Bool) : wit.eval (List.ofFn x) =
    (340282366920938463186673444951735402496 : ℕ).testBit
      (PEqualNP.MetaComplexity.tableIndex x) := by
  exact (show ∀ x : Fin 7 → Bool, wit.eval (List.ofFn x) =
    (340282366920938463186673444951735402496 : ℕ).testBit
      (PEqualNP.MetaComplexity.tableIndex x) by decide +kernel) x

theorem upper :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (340282366920938463186673444951735402496 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, wit_basis, by decide, wit_correct⟩

end PEqualNP.Outside.V_meta_112285__k11_aux.Upper

namespace PEqualNP.Outside.V_meta_112285__k11_aux.Final

open PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_112285__k11_aux.General
open PEqualNP.Outside.V_meta_112285__k11_aux.MinorLower

def problem (x : Fin 7 → Bool) : Bool :=
  (340282366920938463186673444951735402496 : Nat).testBit (tableIndex x)

def reorder : Fin 7 → Fin 7 := ![6,0,1,2,3,4,5]

def rotated (x : Fin 7 → Bool) : Bool := problem (x ∘ reorder)

set_option maxRecDepth 100000 in
theorem exactLower (s : Nat) (h : HasCircuitSize 7 problem s) : 11 ≤ s := by
  have h0 : HasCircuitSize 7 rotated s := relabel_size reorder problem s h
  have dep : ∃ x : Fin 7 → Bool, rotated (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ rotated x := by
    decide +kernel
  have nc : ∃ y y' : Fin 6 → Bool, rotated (Fin.snoc y false) ≠ rotated (Fin.snoc y' false) :=
    ⟨fun _ => false, fun _ => true, by decide⟩
  obtain ⟨k, hk, hSmall⟩ := gate_elim_one 6 rotated false s dep nc h0
  have reduction : (fun y : Fin 6 → Bool => rotated (Fin.snoc y false)) = minorFn := by decide +kernel
  rw [reduction] at hSmall
  have original := cofactorLower k hSmall
  omega

end PEqualNP.Outside.V_meta_112285__k11_aux.Final

theorem PEqualNP.Outside.V_meta_112285__k11 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (340282366920938463186673444951735402496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (340282366920938463186673444951735402496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112285__k11_aux.Upper.upper, PEqualNP.Outside.V_meta_112285__k11_aux.Final.exactLower⟩
