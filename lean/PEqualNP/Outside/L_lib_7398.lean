import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7398_aux

open Finset

private theorem weightedIncidence (n m : ℕ) (a : Fin m → Fin n)
    (c : Fin n → ℤ) (z : Fin m → ℤ) :
    (∑ e, z e * c (a e)) =
      ∑ v, c v * ∑ e, (if a e = v then z e else (0 : ℤ)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_eq_single (a e)]
  · simp [mul_comm]
  · intro b _ h
    simp [Ne.symm h]
  · simp

theorem gradientSum (n m : ℕ) (src dst : Fin m → Fin n) (c : Fin n → ℤ) (z : Fin m → ℤ) :
    (∑ e, z e * (c (src e) - c (dst e))) =
      ∑ v, c v * ∑ e, ((if src e = v then z e else (0 : ℤ)) -
        (if dst e = v then z e else (0 : ℤ))) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [weightedIncidence n m src, weightedIncidence n m dst]
  simp_rw [mul_sub, Finset.sum_sub_distrib]

end PEqualNP.Outside.L_lib_7398_aux

open Finset

theorem PEqualNP.Outside.L_lib_7398 : ∀ (n m : ℕ) (src dst : Fin m → Fin n) (z : Fin m → ℤ),
  (∀ v : Fin n, (3 : ℤ) ∣
    (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
      (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ)))) →
  ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e)) →
  ∀ (c : Fin n → ℤ) (s : Fin m → ℤ),
    (∀ e : Fin m, s e = (1 : ℤ) ∨ s e = (-1 : ℤ)) →
    (∀ e : Fin m, (3 : ℤ) ∣ (s e - (c (src e) - c (dst e)))) →
    let dot : ℤ := (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * s e)
    (3 : ℤ) ∣ dot ∧ ¬ ((2 : ℤ) ∣ dot) ∧
    (∀ t : ℕ, (9 : ℤ) ^ t ≤ dot ^ (2 * t)) := by
  intro n m src dst z hflow hz c s hs hcongr
  let dot : ℤ := ∑ e, z e * s e
  let g : ℤ := ∑ e, z e * (c (src e) - c (dst e))
  let raw : ℤ := ∑ e, z e
  have hg : (3 : ℤ) ∣ g := by
    dsimp [g]
    rw [PEqualNP.Outside.L_lib_7398_aux.gradientSum]
    apply Finset.dvd_sum
    intro v _
    exact dvd_mul_of_dvd_right (hflow v) _
  have hres : (3 : ℤ) ∣ dot - g := by
    have heq : dot - g = ∑ e, z e * (s e - (c (src e) - c (dst e))) := by
      dsimp [dot, g]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [heq]
    apply Finset.dvd_sum
    intro e _
    exact dvd_mul_of_dvd_right (hcongr e) _
  have hdot : (3 : ℤ) ∣ dot := by
    have h := dvd_add hres hg
    rwa [sub_add_cancel] at h
  have hmod2 : (2 : ℤ) ∣ dot - raw := by
    dsimp [dot, raw]
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro e _
    rcases hs e with h | h
    · simp [h]
    · refine ⟨-z e, ?_⟩
      rw [h]
      ring
  have hodd : ¬ (2 : ℤ) ∣ dot := by
    intro hd
    apply hz
    have h := dvd_sub hd hmod2
    rwa [sub_sub_cancel] at h
  change (3 : ℤ) ∣ dot ∧ ¬ (2 : ℤ) ∣ dot ∧ ∀ t : ℕ, (9 : ℤ)^t ≤ dot^(2*t)
  refine ⟨hdot, hodd, fun t => ?_⟩
  obtain ⟨k, hk⟩ := hdot
  have hk0 : k ≠ 0 := by
    intro h
    apply hodd
    rw [hk, h, mul_zero]
    exact dvd_zero _
  have hk2 : 1 ≤ k * k := by
    have h := mul_self_pos.mpr hk0
    omega
  have hsq : (9 : ℤ) ≤ dot ^ 2 := calc
    9 = 9 * 1 := by norm_num
    _ ≤ 9 * (k * k) := mul_le_mul_of_nonneg_left hk2 (by norm_num)
    _ = dot ^ 2 := by rw [hk]; ring
  calc
    (9 : ℤ) ^ t ≤ (dot ^ 2) ^ t := pow_le_pow_left₀ (by norm_num) hsq t
    _ = dot ^ (2 * t) := (pow_mul dot 2 t).symm
