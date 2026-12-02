import OMAStatements.S_mo_324534
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hwn hg
  set d := Nat.gcd n w with hd
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  have hn : 0 < n := by omega
  let H : ℕ → ℤ := fun j => if j % d = 1 then 1 else 0
  let v : Fin n → ℤ := fun j => H (j.val + 1) - H j.val
  have hv0 : v ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp [v, H, Nat.mod_eq_of_lt hg] at this
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv0, ?_⟩
  funext i
  have hmod : ∀ j k, (j % n + k) % d = (j + k) % d := by
    intro j k
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdn, ← Nat.add_mod]
  let φ : ℕ → Fin n := fun t => ⟨(i.val + t) % n, Nat.mod_lt _ hn⟩
  have hφ : Set.InjOn φ (Finset.range w) := by
    intro s hs t ht hst
    simp only [Finset.coe_range, Set.mem_Iio] at hs ht
    have h1 : (i.val + s) % n = (i.val + t) % n := congrArg Fin.val hst
    have h2 : s % n = t % n := Nat.ModEq.add_left_cancel' i.val h1
    have h3 : s < n ∨ s = n := by omega
    have h4 : t < n ∨ t = n := by omega
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    · rwa [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h2
    all_goals omega
  have hfilt : (Finset.univ.filter fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val) = (Finset.range w).image φ := by
    ext j; simp [φ, Fin.ext_iff, eq_comm]
  have hsum : (Matrix.mulVec (OMA.S_mo_324534.cyclicBand n w) v) i = ∑ j ∈ (Finset.range w).image φ, v j := by
    simp only [Matrix.mulVec, dotProduct, OMA.S_mo_324534.cyclicBand, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt]
  rw [hsum, Finset.sum_image hφ]
  have hterm : ∀ t, v (φ t) = H (i.val + (t + 1)) - H (i.val + t) := by
    intro t
    simp only [v, H, φ]
    rw [Nat.mod_mod_of_dvd _ hdn, ← add_assoc, hmod]
  simp only [hterm]
  rw [Finset.sum_range_sub (fun t => H (i.val + t)) w]
  simp only [H, Pi.zero_apply]
  obtain ⟨m, hm⟩ := hdw
  rw [hm, Nat.add_mul_mod_self_left]
  simp
