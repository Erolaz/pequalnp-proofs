import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_141_aux

private def p (x : ℝ) : ℝ :=
  (((26281829643807 * 1000000000 + 702458406 : ℕ) : ℝ) * x ^ 18 - ((315357758844 * 1000000000 + 690494658 : ℕ) : ℝ) * x ^ 35) * (7705 + 21 * x ^ 25) - (-((150303984092 * 1000000000 + 195142770 : ℕ) : ℝ) + ((673011295193 * 1000000000 + 275874620 : ℕ) : ℝ) * x ^ 4) * (8817 + 375016 * x ^ 13)

private theorem up (a b : ℝ) (ab : a ≤ b) (ha : p a < 0) (hb : 0 < p b) :
    ∃ x ∈ Set.Ioo a b, p x = 0 := by
  have cont : Continuous p := by unfold p; fun_prop
  exact intermediate_value_Ioo ab cont.continuousOn ⟨ha, hb⟩

private theorem down (a b : ℝ) (ab : a ≤ b) (ha : 0 < p a) (hb : p b < 0) :
    ∃ x ∈ Set.Ioo a b, p x = 0 := by
  have cont : Continuous p := by unfold p; fun_prop
  exact intermediate_value_Ioo' ab cont.continuousOn ⟨hb, ha⟩

theorem seven_roots : ∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ p x = 0 := by
  obtain ⟨a, ha, root_a⟩ := down 0 (153/200) (by norm_num) (by norm_num [p]) (by norm_num [p])
  obtain ⟨b, hb, root_b⟩ := up (153/200) (71/80) (by norm_num) (by norm_num [p]) (by norm_num [p])
  obtain ⟨c, hc, root_c⟩ := down (71/80) (47/50) (by norm_num) (by norm_num [p]) (by norm_num [p])
  obtain ⟨d, hd, root_d⟩ := up (47/50) (403/400) (by norm_num) (by norm_num [p]) (by norm_num [p])
  obtain ⟨e, he, root_e⟩ := down (403/400) (91/80) (by norm_num) (by norm_num [p]) (by norm_num [p])
  obtain ⟨f, hf, root_f⟩ := up (91/80) (231/200) (by norm_num) (by norm_num [p]) (by norm_num [p])
  obtain ⟨g, hg, root_g⟩ := down (231/200) (29/25) (by norm_num) (by norm_num [p]) (by norm_num [p])
  have ab : a < b := ha.2.trans hb.1
  have bc : b < c := hb.2.trans hc.1
  have cd : c < d := hc.2.trans hd.1
  have de : d < e := hd.2.trans he.1
  have ef : e < f := he.2.trans hf.1
  have fg : f < g := hf.2.trans hg.1
  have ac : a < c := ab.trans bc
  have ad : a < d := ac.trans cd
  have ae : a < e := ad.trans de
  have af : a < f := ae.trans ef
  have ag : a < g := af.trans fg
  have bd : b < d := bc.trans cd
  have be : b < e := bd.trans de
  have bf : b < f := be.trans ef
  have bg : b < g := bf.trans fg
  have ce : c < e := cd.trans de
  have cf : c < f := ce.trans ef
  have cg : c < g := cf.trans fg
  have df : d < f := de.trans ef
  have dg : d < g := df.trans fg
  have eg : e < g := ef.trans fg
  classical
  refine ⟨{a,b,c,d,e,f,g}, ?_, ?_⟩
  · simp [ab.ne, ac.ne, ad.ne, ae.ne, af.ne, ag.ne, bc.ne, bd.ne, be.ne, bf.ne, bg.ne, cd.ne, ce.ne, cf.ne, cg.ne, de.ne, df.ne, dg.ne, ef.ne, eg.ne, fg.ne]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ha.1, root_a⟩
    · exact ⟨ha.1.trans ab, root_b⟩
    · exact ⟨ha.1.trans ac, root_c⟩
    · exact ⟨ha.1.trans ad, root_d⟩
    · exact ⟨ha.1.trans ae, root_e⟩
    · exact ⟨ha.1.trans af, root_f⟩
    · exact ⟨ha.1.trans ag, root_g⟩

end PEqualNP.Outside.L_gct_141_aux

theorem PEqualNP.Outside.L_gct_141 : (∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (((26281829643807 * 1000000000 + 702458406 : ℕ) : ℝ) * x ^ 18 - ((315357758844 * 1000000000 + 690494658 : ℕ) : ℝ) * x ^ 35) * (7705 + 21 * x ^ 25) - (-((150303984092 * 1000000000 + 195142770 : ℕ) : ℝ) + ((673011295193 * 1000000000 + 275874620 : ℕ) : ℝ) * x ^ 4) * (8817 + 375016 * x ^ 13) = 0) :=
  PEqualNP.Outside.L_gct_141_aux.seven_roots

