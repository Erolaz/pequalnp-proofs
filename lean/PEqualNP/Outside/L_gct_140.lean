import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_140_aux

open PEqualNP.RiffleRank

private def singleton {F : Type} [Zero F] [One F] (u v : Fin 3) : F :=
  if u = v then 1 else 0

private def endpoint {F : Type} [Zero F] [One F] (u v a : Fin 3) : F :=
  if a = u ∨ a = v then 1 else 0

private def opposite {F : Type} [Zero F] [One F] (u v a b : Fin 3) : F :=
  if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0

private def signed {F : Type} [Zero F] [One F] [Neg F] (u b d : Fin 3) : F :=
  if d = u then (if b = u then 1 else -1) else 0

set_option maxHeartbeats 5000000 in
theorem bound (F : Type) [Field F] : RiffleRankLe 6 (pairId (Fin 3) F) := by
  let A : Fin 6 → Fin 3 → F :=
    ![singleton 0, singleton 1, singleton 2, endpoint 0 1, endpoint 0 2, endpoint 1 2]
  let C : Fin 6 → Fin 3 → Fin 3 → F :=
    ![fun _ => singleton 0, fun _ => singleton 1, fun _ => singleton 2,
      opposite 0 1, opposite 0 2, opposite 1 2]
  let D : Fin 6 → Fin 3 → Fin 3 → F :=
    ![signed 0, signed 1, signed 2, opposite 0 1, opposite 0 2, opposite 1 2]
  refine ⟨fun i a b c d => A i a * C i b c * D i b d,
    fun i => ⟨A i, C i, D i, fun _ _ _ _ => rfl⟩, fun a b c d => ?_⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_succ, A, C, D, singleton, endpoint, opposite, signed, pairId]

end PEqualNP.Outside.L_gct_140_aux

theorem PEqualNP.Outside.L_gct_140 : ∀ (F : Type) [Field F],
    PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F) :=
  PEqualNP.Outside.L_gct_140_aux.bound
