import OMAStatements.S_mo_210144
import Mathlib

open OMA.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have h1 : (Finset.Icc 1 4).lcm id ∣ 12 := by
    rw [Finset.lcm_dvd_iff]
    intro b hb
    rw [Finset.mem_Icc] at hb
    change b ∣ 12
    rcases b with _ | _ | _ | _ | _ | b
    · omega
    · exact ⟨12, by omega⟩
    · exact ⟨6, by omega⟩
    · exact ⟨4, by omega⟩
    · exact ⟨3, by omega⟩
    · omega
  have h2 : 12 ∣ (Finset.Icc 1 4).lcm id := by
    have hall : (Finset.Icc 1 4).lcm id ∣ (Finset.Icc 1 4).lcm id := dvd_rfl
    rw [Finset.lcm_dvd_iff] at hall
    have hmem3 : (3 : ℕ) ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmem4 : (4 : ℕ) ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h3 : id 3 ∣ (Finset.Icc 1 4).lcm id := by
      apply hall
      exact hmem3
    have h4 : id 4 ∣ (Finset.Icc 1 4).lcm id := by
      apply hall
      exact hmem4
    change 3 ∣ (Finset.Icc 1 4).lcm id at h3
    change 4 ∣ (Finset.Icc 1 4).lcm id at h4
    rcases h3 with ⟨a, ha⟩
    rcases h4 with ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    omega
  have hdvd : ∀ d : ℕ, d ∣ (Finset.Icc 1 4).lcm id ↔ d ∣ 12 :=
    fun d => ⟨fun h => dvd_trans h h1, fun h => dvd_trans h h2⟩
  apply Set.ext
  intro q
  simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq_prime, d, hd_lcm, hq_eq⟩
    have hd12 : d ∣ 12 := (hdvd d).mp hd_lcm
    have hd_le : d ≤ 12 := by
      rcases hd12 with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [Nat.mul_zero] at hk
        omega
      have hle : d * 1 ≤ d * k := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_one] at hle
      omega
    rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
    · rcases hd12 with ⟨k, hk⟩; omega
    · left; omega
    · right; left; omega
    · have hq4 : q = 4 := by omega
      rw [hq4] at hq_prime
      exact absurd hq_prime (by norm_num)
    · right; right; left; omega
    · rcases hd12 with ⟨k, hk⟩; omega
    · right; right; right; left; omega
    · rcases hd12 with ⟨k, hk⟩; omega
    · rcases hd12 with ⟨k, hk⟩; omega
    · rcases hd12 with ⟨k, hk⟩; omega
    · rcases hd12 with ⟨k, hk⟩; omega
    · rcases hd12 with ⟨k, hk⟩; omega
    · right; right; right; right; omega
    · omega
  · intro hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, 1, (hdvd 1).mpr ⟨12, by omega⟩, rfl⟩
    · refine ⟨by norm_num, 2, (hdvd 2).mpr ⟨6, by omega⟩, rfl⟩
    · refine ⟨by norm_num, 4, (hdvd 4).mpr ⟨3, by omega⟩, rfl⟩
    · refine ⟨by norm_num, 6, (hdvd 6).mpr ⟨2, by omega⟩, rfl⟩
    · refine ⟨by norm_num, 12, (hdvd 12).mpr ⟨1, by omega⟩, rfl⟩
