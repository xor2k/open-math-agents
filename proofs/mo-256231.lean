import OMAStatements.S_mo_256231
import Mathlib

open OMA.S_mo_256231

theorem OMA.solution : type_of% @OMA.S_mo_256231.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P M X _ _ _ _ ev2 f hequiv
    have hle : MulAction.stabilizer P f ≤ MulAction.stabilizer P (ev2 f) := by
      intro g hg
      change g • ev2 f = ev2 f
      rw [← hequiv g f, show g • f = f from hg]
    have horb : ∀ {Y : Type} [MulAction P Y] (y : Y),
        Nat.card (MulAction.orbit P y) * Nat.card (MulAction.stabilizer P y) = Fintype.card P := by
      intro Y _ y
      classical
      have : Fintype (MulAction.orbit P y) := Set.fintypeRange _
      have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P y
      simp only [Nat.card_eq_fintype_card]
      exact h
    have h1 := horb f
    have h2 := horb (ev2 f)
    have hdvd_s : Nat.card (MulAction.stabilizer P f) ∣ Nat.card (MulAction.stabilizer P (ev2 f)) :=
      Subgroup.card_dvd_of_le hle
    obtain ⟨k, hk⟩ := hdvd_s
    have hpos_s : 0 < Nat.card (MulAction.stabilizer P f) := by
      rw [Nat.card_pos_iff]
      exact ⟨⟨1, MulAction.stabilizer P f |>.one_mem⟩, inferInstance⟩
    have hmul : Nat.card (MulAction.orbit P f) = Nat.card (MulAction.orbit P (ev2 f)) * k := by
      apply Nat.eq_of_mul_eq_mul_right hpos_s
      calc Nat.card (MulAction.orbit P f) * Nat.card (MulAction.stabilizer P f)
          = Fintype.card P := h1
        _ = Nat.card (MulAction.orbit P (ev2 f)) * Nat.card (MulAction.stabilizer P (ev2 f)) := h2.symm
        _ = Nat.card (MulAction.orbit P (ev2 f)) * (Nat.card (MulAction.stabilizer P f) * k) := by rw [hk]
        _ = Nat.card (MulAction.orbit P (ev2 f)) * k * Nat.card (MulAction.stabilizer P f) := by ring
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hmul
      rw [hmul, zero_mul] at h1
      exact Fintype.card_ne_zero (α := P) h1.symm
    exact ⟨hle, ⟨k, hmul⟩, by rw [hmul]; exact Nat.le_mul_of_pos_right _ hk_pos⟩
  · intro K LP T TX _ _ _ _ _ _ _ _ _ _ act dev
    have hrn := LinearMap.finrank_range_add_finrank_ker act
    have hle_T : Module.finrank K (LinearMap.range act) ≤ Module.finrank K T :=
      Submodule.finrank_le _
    let dR : LinearMap.range act →ₗ[K] TX := dev.comp (LinearMap.range act).subtype
    have hrange_eq : LinearMap.range (dev.comp act) = LinearMap.range dR := by
      ext w
      simp only [LinearMap.mem_range, LinearMap.comp_apply, dR, Submodule.coe_subtype]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨⟨act v, ⟨v, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩; exact ⟨v, rfl⟩
    have hrn_dR := LinearMap.finrank_range_add_finrank_ker dR
    rw [← hrange_eq] at hrn_dR
    have hker_iff : LinearMap.ker dR = ⊥ ↔ LinearMap.range act ⊓ LinearMap.ker dev = ⊥ := by
      constructor
      · intro hk
        rw [eq_bot_iff]
        intro t ⟨htR, htK⟩
        have h0 : (⟨t, htR⟩ : LinearMap.range act) ∈ LinearMap.ker dR := htK
        rw [hk] at h0
        exact congrArg Subtype.val h0
      · intro hinf
        rw [eq_bot_iff]
        intro ⟨t, htR⟩ htK
        have ht : t ∈ LinearMap.range act ⊓ LinearMap.ker dev := ⟨htR, htK⟩
        rw [hinf] at ht
        exact Subtype.ext ht
    refine ⟨hrn, le_min (by omega) hle_T, by omega, ?_⟩
    constructor
    · intro heq
      have h0 : Module.finrank K (LinearMap.ker dR) = 0 := by omega
      exact hker_iff.mp (Submodule.finrank_eq_zero.mp h0)
    · intro hinf
      have h0 : Module.finrank K (LinearMap.ker dR) = 0 := by
        rw [hker_iff.mpr hinf, finrank_bot]
      omega
  · intro n k hn hkn
    constructor
    · set m := n - k
      have hm : n = k + m := by omega
      have hpos_m : 1 ≤ k + m := by omega
      have h1 : 1 ≤ (k + m) ^ 2 := by nlinarith
      have h2 : 1 ≤ k ^ 2 + m ^ 2 + k * m := by nlinarith
      have h3_raw : k ^ 2 + m ^ 2 + k * m ≤ (k + m) ^ 2 := by nlinarith
      have h3 : k ^ 2 + m ^ 2 + k * m - 1 ≤ (k + m) ^ 2 - 1 := by omega
      rw [hm]
      zify [h3, h1, h2]
      ring
    · have h1 : 1 ≤ n * (n + 1) / 2 := by
        have : 2 ≤ n * (n + 1) := by nlinarith
        omega
      have h2 : n * (n + 1) / 2 - 1 ≤ n ^ 2 - 1 := by
        have h3 : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
        omega
      have hev1 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
      have hev2 : 2 ∣ n * (n - 1) := by
        cases n with
        | zero => omega
        | succ m => simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
      obtain ⟨a, ha⟩ := hev1
      obtain ⟨b, hb⟩ := hev2
      rw [ha, hb, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
      have h1n : 1 ≤ n ^ 2 := by nlinarith
      have h1a : 1 ≤ a := by nlinarith [ha, hn]
      have hle_raw : a ≤ n ^ 2 := by nlinarith [ha, hn]
      have hle : a - 1 ≤ n ^ 2 - 1 := by omega
      zify [hle, h1n, h1a, hn] at ha hb ⊢
      nlinarith
