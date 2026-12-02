import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7439_aux

open PEqualNP.UniformTemplate

private theorem iterate_add (n r m : ℕ) (T : List Rule) (a b : ℕ) (s : List Nat) :
    iter n r m T (a+b) s = iter n r m T b (iter n r m T a s) := by
  induction a generalizing s with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (round n r m T s)

private theorem iterate_fixed (n r m : ℕ) (T : List Rule) (s : List Nat)
    (h : round n r m T s = s) (k : ℕ) : iter n r m T k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, h, ih]

private theorem answer_of_fixed (n r m : ℕ) (T : List Rule) (k : ℕ) (s : List Nat)
    (bound : k ≤ T.length * n ^ r)
    (reach : iter n r m T k (T.map fun _ => 0) = s) (fixed : round n r m T s = s) :
    answer n r m T = (getRel s T.length == 2 ^ (n ^ r) - 1) := by
  have clock : T.length * n ^ r = k + (T.length * n ^ r - k) := by omega
  unfold answer
  rw [clock, iterate_add, reach, iterate_fixed _ _ _ _ _ fixed]


def rules : List Rule := [PEqualNP.UniformTemplate.Rule.prev 42, PEqualNP.UniformTemplate.Rule.prev 43, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 30, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 21 32, PEqualNP.UniformTemplate.Rule.and 17 33, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 21 25, PEqualNP.UniformTemplate.Rule.and 36 35, PEqualNP.UniformTemplate.Rule.and 17 37, PEqualNP.UniformTemplate.Rule.and 36 29, PEqualNP.UniformTemplate.Rule.and 17 39, PEqualNP.UniformTemplate.Rule.ex 1 40, PEqualNP.UniformTemplate.Rule.or 1 31, PEqualNP.UniformTemplate.Rule.or 2 34, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 4 41, PEqualNP.UniformTemplate.Rule.not 45]

private def s0 : List Nat := rules.map fun _ => 0

private def s1 : List Nat := [0x0, 0x0, 0x0, 0x0, 0x1041041, 0x8639e, 0xbb2332, 0x0, 0x0, 0x0, 0x0, 0x1ffffff, 0x1ffffff, 0x8639e, 0x1ef7bde, 0x108421, 0x108421, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1ffffff, 0x108421, 0x1ffffff, 0x0, 0x0, 0x1ffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x108421, 0x0, 0x0, 0x0, 0x1ffffff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step1 : round 5 2 753 rules s0 = s1 := by
  decide +kernel

private def s2 : List Nat := [0x108421, 0x0, 0x0, 0x0, 0x1041041, 0x8639e, 0xbb2332, 0x108421, 0x108421, 0x1, 0x1f, 0x1ef7bde, 0x1ffffe0, 0x86380, 0x1ce739c, 0x318c63, 0x210842, 0x1, 0x1f, 0x12, 0x1294a52, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xd6b5ad, 0x0, 0x1ffffff, 0x1294a52, 0x210842, 0x1ffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x108421, 0x210842, 0x0, 0x0, 0x1ffffff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step2 : round 5 2 753 rules s1 = s2 := by
  decide +kernel

private def s3 : List Nat := [0x108421, 0x210842, 0x0, 0x0, 0x1041041, 0x8639e, 0xbb2332, 0x318c63, 0x318c63, 0x41, 0x3ff, 0x1ce739c, 0x1fffc00, 0x86000, 0x18c6318, 0x739ce7, 0x421084, 0x1, 0x1f, 0x12, 0x1294a52, 0x40, 0x3e0, 0x320, 0x19ce739, 0x0, 0x0, 0x0, 0x0, 0xd6b5ad, 0x421084, 0x6318c6, 0x210842, 0x0, 0x1ffffff, 0x1084210, 0x1084210, 0x0, 0x0, 0x0, 0x0, 0x5294a5, 0x210842, 0x0, 0x0, 0x1ffffff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step3 : round 5 2 753 rules s2 = s3 := by
  decide +kernel

private def s4 : List Nat := [0x5294a5, 0x210842, 0x0, 0x0, 0x1041041, 0x8639e, 0xbb2332, 0x739ce7, 0x739ce7, 0x1041, 0x7fff, 0x18c6318, 0x1ff8000, 0x80000, 0x1084210, 0xf7bdef, 0x842108, 0x1001, 0x7c1f, 0x2012, 0x1ad6b5a, 0x40, 0x3e0, 0x320, 0x19ce739, 0x0, 0x0, 0x0, 0x0, 0x5294a5, 0x0, 0x6318c6, 0x210842, 0x0, 0x1ffffff, 0x18c6318, 0x18c6318, 0x842108, 0x0, 0x0, 0x0, 0x5294a5, 0x210842, 0x842108, 0x0, 0x1ffffff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step4 : round 5 2 753 rules s3 = s4 := by
  decide +kernel

private def s5 : List Nat := [0x5294a5, 0x210842, 0x842108, 0x0, 0x1041041, 0x8639e, 0xbb2332, 0x739ce7, 0xf7bdef, 0x41041, 0xfffff, 0x1084210, 0x1f00000, 0x0, 0x0, 0x1ffffff, 0x1084210, 0x1001, 0x7c1f, 0x2012, 0x1ad6b5a, 0x40, 0x3e0, 0x320, 0x19ce739, 0x40000, 0xf8000, 0xb0000, 0x16b5ad6, 0x5294a5, 0x0, 0x6318c6, 0x210842, 0x0, 0x94a529, 0x18c6318, 0x842108, 0x0, 0x1084210, 0x1084210, 0x1ffffff, 0x5294a5, 0x210842, 0x842108, 0x1ffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step5 : round 5 2 753 rules s4 = s5 := by
  decide +kernel

private def s6 : List Nat := [0x5294a5, 0x210842, 0x842108, 0x1ffffff, 0x1041041, 0x8639e, 0xbb2332, 0x739ce7, 0xf7bdef, 0x41041, 0xfffff, 0x1084210, 0x1f00000, 0x0, 0x0, 0x1ffffff, 0x1084210, 0x1001, 0x7c1f, 0x2012, 0x1ad6b5a, 0x40, 0x3e0, 0x320, 0x19ce739, 0x40000, 0xf8000, 0xb0000, 0x16b5ad6, 0x5294a5, 0x0, 0x6318c6, 0x210842, 0x0, 0x94a529, 0x18c6318, 0x842108, 0x0, 0x1084210, 0x1084210, 0x1ffffff, 0x5294a5, 0x210842, 0x842108, 0x1ffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step6 : round 5 2 753 rules s5 = s6 := by
  decide +kernel

private theorem reached0 : iter 5 2 753 rules 0 s0 = s0 := rfl

private theorem reached1 : iter 5 2 753 rules 1 s0 = s1 := by
  calc
    _ = iter 5 2 753 rules 1 (iter 5 2 753 rules 0 s0) := iterate_add _ _ _ _ 0 1 _
    _ = _ := by
      rw [reached0]
      exact step1

private theorem reached2 : iter 5 2 753 rules 2 s0 = s2 := by
  calc
    _ = iter 5 2 753 rules 1 (iter 5 2 753 rules 1 s0) := iterate_add _ _ _ _ 1 1 _
    _ = _ := by
      rw [reached1]
      exact step2

private theorem reached3 : iter 5 2 753 rules 3 s0 = s3 := by
  calc
    _ = iter 5 2 753 rules 1 (iter 5 2 753 rules 2 s0) := iterate_add _ _ _ _ 2 1 _
    _ = _ := by
      rw [reached2]
      exact step3

private theorem reached4 : iter 5 2 753 rules 4 s0 = s4 := by
  calc
    _ = iter 5 2 753 rules 1 (iter 5 2 753 rules 3 s0) := iterate_add _ _ _ _ 3 1 _
    _ = _ := by
      rw [reached3]
      exact step4

private theorem reached5 : iter 5 2 753 rules 5 s0 = s5 := by
  calc
    _ = iter 5 2 753 rules 1 (iter 5 2 753 rules 4 s0) := iterate_add _ _ _ _ 4 1 _
    _ = _ := by
      rw [reached4]
      exact step5

private theorem reached6 : iter 5 2 753 rules 6 s0 = s6 := by
  calc
    _ = iter 5 2 753 rules 1 (iter 5 2 753 rules 5 s0) := iterate_add _ _ _ _ 5 1 _
    _ = _ := by
      rw [reached5]
      exact step6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem stable : round 5 2 753 rules s6 = s6 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem answer_checked : answer 5 2 753 rules = false := by
  rw [answer_of_fixed _ _ _ _ 6 s6 (by decide) reached6 stable]
  decide

end PEqualNP.Outside.L_lib_7439_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7439 : let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 42, PEqualNP.UniformTemplate.Rule.prev 43, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 30, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 21 32, PEqualNP.UniformTemplate.Rule.and 17 33, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 21 25, PEqualNP.UniformTemplate.Rule.and 36 35, PEqualNP.UniformTemplate.Rule.and 17 37, PEqualNP.UniformTemplate.Rule.and 36 29, PEqualNP.UniformTemplate.Rule.and 17 39, PEqualNP.UniformTemplate.Rule.ex 1 40, PEqualNP.UniformTemplate.Rule.or 1 31, PEqualNP.UniformTemplate.Rule.or 2 34, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 4 41, PEqualNP.UniformTemplate.Rule.not 45]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  PEqualNP.UniformTemplate.answer 5 2 753 T = false ∧
  PEqualNP.UniformTemplate.threeCol 5 753 = true) := by
  exact ⟨by decide +kernel, PEqualNP.Outside.L_lib_7439_aux.answer_checked, by decide +kernel⟩
