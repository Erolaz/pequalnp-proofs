import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_137_aux

private def f (x : ℝ) : ℝ :=
  200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6

private theorem up (a b : ℝ) (ab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  have cont : Continuous f := by unfold f; fun_prop
  exact intermediate_value_Ioo ab cont.continuousOn ⟨ha, hb⟩

private theorem down (a b : ℝ) (ab : a ≤ b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  have cont : Continuous f := by unfold f; fun_prop
  exact intermediate_value_Ioo' ab cont.continuousOn ⟨hb, ha⟩

theorem four_roots : ∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧ f x = 0 := by
  obtain ⟨a, ha, ea⟩ := down 0 (1/2) (by norm_num) (by norm_num [f]) (by norm_num [f])
  obtain ⟨b, hb, eb⟩ := up (1/2) (7/10) (by norm_num) (by norm_num [f]) (by norm_num [f])
  obtain ⟨c, hc, ec⟩ := down (7/10) (9/10) (by norm_num) (by norm_num [f]) (by norm_num [f])
  obtain ⟨d, hd, ed⟩ := up (9/10) 1 (by norm_num) (by norm_num [f]) (by norm_num [f])
  have ab : a < b := ha.2.trans hb.1
  have bc : b < c := hb.2.trans hc.1
  have cd : c < d := hc.2.trans hd.1
  classical
  refine ⟨{a,b,c,d}, ?_, ?_⟩
  · simp [ab.ne, bc.ne, cd.ne, (ab.trans bc).ne, (bc.trans cd).ne, (ab.trans (bc.trans cd)).ne]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨ha.1, (ab.trans (bc.trans cd)).trans hd.2, ea⟩
    · exact ⟨ha.1.trans ab, (bc.trans cd).trans hd.2, eb⟩
    · exact ⟨ha.1.trans (ab.trans bc), cd.trans hd.2, ec⟩
    · exact ⟨ha.1.trans (ab.trans (bc.trans cd)), hd.2, ed⟩

end PEqualNP.Outside.L_gct_137_aux

theorem PEqualNP.Outside.L_gct_137 : (∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0) :=
  PEqualNP.Outside.L_gct_137_aux.four_roots
