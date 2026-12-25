import OMAStatements.S_mo_40295
import Mathlib

namespace OMA.P_mo_40295

open OMA.S_mo_40295

lemma gauss_bound {p : ℕ} {a b c : ℤ} (h : IsReduced4p p a b c) :
    3 * a ^ 2 ≤ 4 * (p : ℤ) := by
  rcases h with ⟨ha, hc, hdisc, -, hba, hac, -⟩
  have hsq : b ^ 2 ≤ a ^ 2 := by
    have : |b| ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [abs_nonneg b]) hba
    simpa [sq_abs] using this
  nlinarith

lemma mem_reducedSet {p : ℕ} (hp : Nat.Prime p) {a b c : ℤ} (h : IsReduced4p p a b c) :
    (a, b, c) ∈ reducedSet p := by
  have hgb := gauss_bound h
  rcases h with ⟨ha, hc, hdisc, hgcd, hba, hac, hpos⟩
  have hp2 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have ha_le : a ≤ (p : ℤ) := by nlinarith
  have hb_lo : -(p : ℤ) ≤ b := by linarith [neg_abs_le b]
  have hb_hi : b ≤ (p : ℤ) := by linarith [le_abs_self b]
  have hc_le : c ≤ 2 * (p : ℤ) := by
    have hsq : b ^ 2 ≤ a ^ 2 := by
      have : |b| ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [abs_nonneg b]) hba
      simpa [sq_abs] using this
    nlinarith
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, ha_le⟩,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb_lo, hb_hi⟩, Finset.mem_Icc.mpr ⟨hc, hc_le⟩⟩⟩,
    ha, hc, hdisc, hgcd, hba, hac, hpos⟩

lemma ambig_iff {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) {a b c : ℤ}
    (h : IsReduced4p p a b c) :
    b = 0 ∨ |b| = a ∨ a = c ↔
      (a, b, c) = (1, 0, (p : ℤ)) ∨ (a, b, c) = (2, 2, ((p : ℤ) + 1) / 2) := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hgb := gauss_bound h
  rcases h with ⟨ha, hc, hdisc, hgcd, hba, hac, hpos⟩
  constructor
  · rintro (hb0 | hbe | hae)
    · -- b = 0: a * c = p
      have hmul : a * c = (p : ℤ) := by rw [hb0] at hdisc; linarith
      have hdvd : a.toNat ∣ p := by
        refine ⟨c.toNat, ?_⟩
        have : (a.toNat : ℤ) * (c.toNat : ℤ) = (p : ℤ) := by
          rw [Int.toNat_of_nonneg (le_of_lt ha), Int.toNat_of_nonneg (le_of_lt hc), hmul]
        exact_mod_cast this.symm
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
      · have ha1 : a = 1 := by omega
        have hc1 : c = (p : ℤ) := by rw [ha1] at hmul; linarith
        left; exact Prod.ext ha1 (Prod.ext hb0 hc1)
      · have hap : a = (p : ℤ) := by omega
        rw [hap] at hgb; nlinarith
    · -- |b| = a: b = a (by hpos), a = 2k, k^2 + p = 2kc
      have hb_eq : b = a := by
        have := hpos (Or.inl hbe)
        rwa [abs_of_nonneg this] at hbe
      rw [hb_eq] at hdisc
      have heven : 2 ∣ a := by
        have h4 : 4 ∣ a ^ 2 := ⟨a * c - (p : ℤ), by linarith⟩
        rcases h4 with ⟨m, hm⟩
        by_contra hodd
        have : a % 2 = 1 := by omega
        have hmod : a ^ 2 % 4 = 1 := by
          have ha' : a = 2 * (a / 2) + 1 := by omega
          rw [ha']; ring_nf; omega
        omega
      rcases heven with ⟨k, rfl⟩
      have hkpos : 0 < k := by omega
      have heq : k * (2 * c - k) = (p : ℤ) := by linarith
      have hdvd : k.toNat ∣ p := by
        have hpos2 : 0 ≤ 2 * c - k := by nlinarith
        refine ⟨(2 * c - k).toNat, ?_⟩
        have : (k.toNat : ℤ) * ((2 * c - k).toNat : ℤ) = (p : ℤ) := by
          rw [Int.toNat_of_nonneg (le_of_lt hkpos), Int.toNat_of_nonneg hpos2, heq]
        exact_mod_cast this.symm
      rcases (Nat.dvd_prime hp).mp hdvd with hk1 | hkp
      · have hk1' : k = 1 := by omega
        have ha2 : 2 * k = 2 := by omega
        have hb2 : b = 2 := by omega
        have hc2 : c = ((p : ℤ) + 1) / 2 := by rw [hk1'] at heq; omega
        right; exact Prod.ext ha2 (Prod.ext hb2 hc2)
      · have hkp' : k = (p : ℤ) := by omega
        rw [hkp'] at hgb; nlinarith
    · -- a = c: 4 a^2 - b^2 = 4 p, with 0 ≤ b ≤ a
      have hbnn : 0 ≤ b := hpos (Or.inr hae)
      have hb_even : 2 ∣ b := by
        have h4 : 4 ∣ b ^ 2 := ⟨a * c - (p : ℤ), by linarith⟩
        rcases h4 with ⟨m, hm⟩
        by_contra hodd
        have hb' : b = 2 * (b / 2) + 1 := by omega
        rw [hb'] at hm; ring_nf at hm; omega
      rcases hb_even with ⟨k, rfl⟩
      have heq : a ^ 2 - k ^ 2 = (p : ℤ) := by rw [← hae] at hdisc; linarith
      have hfac : (a - k) * (a + k) = (p : ℤ) := by linarith
      have hd1 : 0 < a - k := by nlinarith
      have hdvd : (a - k).toNat ∣ p := by
        have hd2 : 0 ≤ a + k := by nlinarith
        refine ⟨(a + k).toNat, ?_⟩
        have : ((a - k).toNat : ℤ) * ((a + k).toNat : ℤ) = (p : ℤ) := by
          rw [Int.toNat_of_nonneg (le_of_lt hd1), Int.toNat_of_nonneg hd2, hfac]
        exact_mod_cast this.symm
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
      · have hdiff : a - k = 1 := by omega
        have hsum : a + k = (p : ℤ) := by rw [hdiff] at hfac; linarith
        have ha_val : 2 * a = (p : ℤ) + 1 := by omega
        have hk_val : 2 * k = (p : ℤ) - 1 := by omega
        have hle : 2 * k ≤ a := by linarith [abs_of_nonneg hbnn]
        omega
      · have hdiff : a - k = (p : ℤ) := by omega
        have hsum : a + k = 1 := by
          have hp0 : (p : ℤ) ≠ 0 := by omega
          have hfac' : (p : ℤ) * (a + k) = (p : ℤ) * 1 := by rw [← hdiff]; linarith
          exact mul_left_cancel₀ hp0 hfac'
        have ha_pos : 0 < a := ha
        have hk_nn : 0 ≤ k := by linarith [abs_of_nonneg hbnn]
        have : p = 1 := by omega
        exact (hp.ne_one this).elim
  · rintro (h | h)
    · rcases Prod.mk.inj h with ⟨ha1, h2⟩
      rcases Prod.mk.inj h2 with ⟨hb0, _⟩
      left; exact hb0
    · rcases Prod.mk.inj h with ⟨ha2, h2⟩
      rcases Prod.mk.inj h2 with ⟨hb2, _⟩
      right; left; rw [hb2, ha2]; norm_num

lemma principal_mem {p : ℕ} (hp : Nat.Prime p) :
    ((1 : ℤ), (0 : ℤ), (p : ℤ)) ∈ reducedSet p := by
  apply mem_reducedSet hp
  have hp1 : 1 ≤ (p : ℤ) := by exact_mod_cast hp.one_le
  refine ⟨by norm_num, by omega, by ring, by simp [Int.gcd], by norm_num, hp1, by intro _; norm_num⟩

lemma two_torsion_mem {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    ((2 : ℤ), (2 : ℤ), ((p : ℤ) + 1) / 2) ∈ reducedSet p := by
  apply mem_reducedSet hp
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hc_eq : 2 * (((p : ℤ) + 1) / 2) = (p : ℤ) + 1 := by omega
  have hgcd : Int.gcd 2 (Int.gcd 2 (((p : ℤ) + 1) / 2)) = 1 := by
    have hodd : (((p : ℤ) + 1) / 2) % 2 = 1 := by omega
    have hg1 : Int.gcd 2 (((p : ℤ) + 1) / 2) = 1 := by
      have hcast : ((p : ℤ) + 1) / 2 = (((p + 1) / 2 : ℕ) : ℤ) := by omega
      rw [hcast, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast]
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    rw [hg1]; simp [Int.gcd]
  refine ⟨by norm_num, by omega, by linarith, hgcd, by norm_num, by omega, by intro _; norm_num⟩

end OMA.P_mo_40295

open OMA.P_mo_40295 OMA.S_mo_40295 in
theorem OMA.solution : type_of% @OMA.S_mo_40295.main := by
  intro p hp hp4
  refine ⟨fun a b c h => gauss_bound h, fun a b c h => mem_reducedSet hp h,
    fun a b c h => ambig_iff hp hp4 h, ?_, ?_, ?_, ?_⟩
  · intro a b c h hna
    rcases h with ⟨ha, hc, hdisc, hgcd, hba, hac, hpos⟩
    have hb_ne : b ≠ 0 := fun h0 => hna (Or.inl h0)
    have hba_lt : |b| < a := lt_of_le_of_ne hba (fun he => hna (Or.inr (Or.inl he)))
    have hac_lt : a < c := lt_of_le_of_ne hac (fun he => hna (Or.inr (Or.inr he)))
    refine ⟨⟨ha, hc, by rw [neg_sq]; exact hdisc, ?_, by rw [abs_neg]; exact hba, hac, ?_⟩, ?_⟩
    · simpa [Int.gcd_neg] using hgcd
    · intro hor; rcases hor with h1 | h2
      · rw [abs_neg] at h1; exact (ne_of_lt hba_lt h1).elim
      · exact (ne_of_lt hac_lt h2).elim
    · intro heq
      have hnb : -b = b := congrArg (fun t => t.2.1) heq
      omega
  · -- Partition reducedSet into ambiguous (card 2) and non-ambiguous (even card via b ↦ -b)
    let amb : Finset (ℤ × ℤ × ℤ) := {(1, 0, (p : ℤ)), (2, 2, ((p : ℤ) + 1) / 2)}
    have hp_mem : ((1 : ℤ), (0 : ℤ), (p : ℤ)) ∈ reducedSet p := principal_mem hp
    have ht_mem : ((2 : ℤ), (2 : ℤ), ((p : ℤ) + 1) / 2) ∈ reducedSet p := two_torsion_mem hp hp4
    have hsub : amb ⊆ reducedSet p := by
      intro x hx
      simp only [amb, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hne : ((1 : ℤ), (0 : ℤ), (p : ℤ)) ≠ (2, 2, ((p : ℤ) + 1) / 2) := by
      intro h; have := congrArg Prod.fst h; norm_num at this
    have hamb_card : amb.card = 2 := by simp [amb, hne]
    have hge : 2 ≤ (reducedSet p).card := hamb_card ▸ Finset.card_le_card hsub
    let rest := reducedSet p \ amb
    have hcard_eq : (reducedSet p).card = amb.card + rest.card := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      change rest.card + amb.card = (reducedSet p).card at this
      omega
    let posPart := rest.filter fun t => 0 < t.2.1
    let negPart := rest.filter fun t => t.2.1 < 0
    have hrest_disj : Disjoint posPart negPart := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      omega
    have hrest_union : rest = posPart ∪ negPart := by
      ext t; simp only [Finset.mem_union, posPart, negPart, Finset.mem_filter]
      constructor
      · intro ht
        have htr : t ∈ reducedSet p := (Finset.mem_sdiff.mp ht).1
        have hta : t ∉ amb := (Finset.mem_sdiff.mp ht).2
        have hisr : IsReduced4p p t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp htr).2
        have hnb0 : t.2.1 ≠ 0 := fun h0 => by
          have := (ambig_iff hp hp4 hisr).mp (Or.inl h0)
          apply hta; simp only [amb, Finset.mem_insert, Finset.mem_singleton]; exact this
        rcases lt_or_gt_of_ne hnb0 with hlt | hgt
        · exact Or.inr ⟨ht, hlt⟩
        · exact Or.inl ⟨ht, hgt⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hbij : posPart.card = negPart.card := by
      refine Finset.card_bij (fun t _ => (t.1, -t.2.1, t.2.2)) ?_ ?_ ?_
      · intro t ht
        have htr : t ∈ reducedSet p := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
        have hta : t ∉ amb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).2
        have hpos : 0 < t.2.1 := (Finset.mem_filter.mp ht).2
        have hisr : IsReduced4p p t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp htr).2
        have hna : ¬(t.2.1 = 0 ∨ |t.2.1| = t.1 ∨ t.1 = t.2.2) := fun hor => by
          have := (ambig_iff hp hp4 hisr).mp hor
          apply hta; simp only [amb, Finset.mem_insert, Finset.mem_singleton]; exact this
        have hflip : IsReduced4p p t.1 (-t.2.1) t.2.2 := by
          rcases hisr with ⟨ha, hc, hd, hg, hba, hac, _⟩
          have hba_lt : |t.2.1| < t.1 := lt_of_le_of_ne hba (fun he => hna (Or.inr (Or.inl he)))
          have hac_lt : t.1 < t.2.2 := lt_of_le_of_ne hac (fun he => hna (Or.inr (Or.inr he)))
          refine ⟨ha, hc, by rw [neg_sq]; exact hd, by simpa [Int.gcd_neg] using hg,
            by rw [abs_neg]; exact hba, hac, ?_⟩
          rintro (h1 | h2)
          · rw [abs_neg] at h1; exact (ne_of_lt hba_lt h1).elim
          · exact (ne_of_lt hac_lt h2).elim
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_reducedSet hp hflip, ?_⟩, by dsimp; omega⟩
        intro hmem
        simp only [amb, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases t with ⟨ta, tb, tc⟩
        simp only at hpos hmem
        rcases hmem with h1 | h2
        · simp only [Prod.mk.injEq] at h1; omega
        · simp only [Prod.mk.injEq] at h2; omega
      · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext (neg_inj.mp h.2.1) h.2.2)
      · intro t ht
        have htr : t ∈ reducedSet p := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
        have hta : t ∉ amb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).2
        have hneg : t.2.1 < 0 := (Finset.mem_filter.mp ht).2
        have hisr : IsReduced4p p t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp htr).2
        have hna : ¬(t.2.1 = 0 ∨ |t.2.1| = t.1 ∨ t.1 = t.2.2) := fun hor => by
          have := (ambig_iff hp hp4 hisr).mp hor
          apply hta; simp only [amb, Finset.mem_insert, Finset.mem_singleton]; exact this
        have hflip : IsReduced4p p t.1 (-t.2.1) t.2.2 := by
          rcases hisr with ⟨ha, hc, hd, hg, hba, hac, _⟩
          have hba_lt : |t.2.1| < t.1 := lt_of_le_of_ne hba (fun he => hna (Or.inr (Or.inl he)))
          have hac_lt : t.1 < t.2.2 := lt_of_le_of_ne hac (fun he => hna (Or.inr (Or.inr he)))
          refine ⟨ha, hc, by rw [neg_sq]; exact hd, by simpa [Int.gcd_neg] using hg,
            by rw [abs_neg]; exact hba, hac, ?_⟩
          rintro (h1 | h2)
          · rw [abs_neg] at h1; exact (ne_of_lt hba_lt h1).elim
          · exact (ne_of_lt hac_lt h2).elim
        refine ⟨(t.1, -t.2.1, t.2.2), Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨mem_reducedSet hp hflip, ?_⟩, by dsimp; omega⟩, ?_⟩
        · intro hmem
          simp only [amb, Finset.mem_insert, Finset.mem_singleton] at hmem
          have hna' : ¬((-t.2.1) = 0 ∨ |-t.2.1| = t.1 ∨ t.1 = t.2.2) := by
            rw [abs_neg]; rintro (h0 | h1 | h2) <;> exact hna (by omega)
          have hnot := (ambig_iff hp hp4 hflip).mpr hmem
          exact hna' hnot
        · exact Prod.ext rfl (Prod.ext (neg_neg _) rfl)
    refine ⟨hge, ⟨1 + posPart.card, ?_⟩⟩
    rw [hcard_eq, hamb_card, hrest_union, Finset.card_union_of_disjoint hrest_disj, ← hbij]
    omega
  · have h5 : reducedSet 5 = {(1, 0, 5), (2, 2, 3)} := by
      ext ⟨a, b, c⟩; constructor
      · intro h
        have hr : IsReduced4p 5 a b c := (Finset.mem_filter.mp h).2
        have hg := gauss_bound hr
        rcases hr with ⟨ha, hc, hd, hgcd, hba, hac, hpos⟩
        have ha2 : a = 1 ∨ a = 2 := by
          have hle : a ≤ 2 := by
            by_contra hgt
            have h3 : 3 ≤ a := by omega
            have hsq : 9 ≤ a ^ 2 := by rw [sq]; nlinarith
            norm_num at hg; linarith
          omega
        rcases ha2 with rfl | rfl
        · rcases abs_le.mp hba with ⟨hbl, hbu⟩
          have hb0 : b = 0 := by interval_cases b <;> (try norm_num at hd) <;> omega
          have hc5 : c = 5 := by rw [hb0] at hd; norm_num at hd; omega
          simp [hb0, hc5]
        · rcases abs_le.mp hba with ⟨hbl, hbu⟩
          interval_cases b <;> (try norm_num at hd hpos hgcd) <;> (try omega) <;>
            (try (exfalso; have := hpos (Or.inl (by norm_num)); omega))
          · have hc3 : c = 3 := by omega
            simp [hc3]
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> (rw [h]; apply mem_reducedSet (by decide); refine ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by intro hh; norm_num at hh; try norm_num⟩)
    have h13 : reducedSet 13 = {(1, 0, 13), (2, 2, 7)} := by
      ext ⟨a, b, c⟩; constructor
      · intro h
        have hr : IsReduced4p 13 a b c := (Finset.mem_filter.mp h).2
        have hg := gauss_bound hr
        rcases hr with ⟨ha, hc, hd, hgcd, hba, hac, hpos⟩
        have ha4 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
          have hle : a ≤ 4 := by
            by_contra hgt
            have h5' : 5 ≤ a := by omega
            have hsq : 25 ≤ a ^ 2 := by rw [sq]; nlinarith
            norm_num at hg; linarith
          omega
        rcases ha4 with rfl | rfl | rfl | rfl
        · rcases abs_le.mp hba with ⟨hbl, hbu⟩
          have hb0 : b = 0 := by interval_cases b <;> (try norm_num at hd) <;> omega
          have hc13 : c = 13 := by rw [hb0] at hd; norm_num at hd; omega
          simp [hb0, hc13]
        · rcases abs_le.mp hba with ⟨hbl, hbu⟩
          interval_cases b <;> (try norm_num at hd hpos hgcd) <;> (try omega) <;>
            (try (exfalso; have := hpos (Or.inl (by norm_num)); omega))
          · have hc7 : c = 7 := by omega
            simp [hc7]
        · rcases abs_le.mp hba with ⟨hbl, hbu⟩
          interval_cases b <;> (norm_num at hd; omega)
        · rcases abs_le.mp hba with ⟨hbl, hbu⟩
          interval_cases b <;> (norm_num at hd; omega)
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> (rw [h]; apply mem_reducedSet (by decide); refine ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by intro hh; norm_num at hh; try norm_num⟩)
    have h17 : reducedSet 17 = {(1, 0, 17), (2, 2, 9), (3, 2, 6), (3, -2, 6)} := by
      ext ⟨a, b, c⟩; constructor
      · intro h
        have hr : IsReduced4p 17 a b c := (Finset.mem_filter.mp h).2
        have hg := gauss_bound hr
        rcases hr with ⟨ha, hc, hd, hgcd, hba, hac, hpos⟩
        have ha4 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
          have hle : a ≤ 4 := by
            by_contra hgt
            have h5' : 5 ≤ a := by omega
            have hsq : 25 ≤ a ^ 2 := by rw [sq]; nlinarith
            norm_num at hg; linarith
          omega
        rcases ha4 with rfl | rfl | rfl | rfl
        · rcases abs_le.mp hba with ⟨hbl, hbu⟩
          have hb0 : b = 0 := by interval_cases b <;> (try norm_num at hd) <;> omega
          have hc17 : c = 17 := by rw [hb0] at hd; norm_num at hd; omega
          simp [hb0, hc17]
        · rcases abs_le.mp hba with ⟨hbl, hbu⟩
          interval_cases b <;> (try norm_num at hd hpos hgcd) <;> (try omega) <;>
            (try (exfalso; have := hpos (Or.inl (by norm_num)); omega))
          · have hc9 : c = 9 := by omega
            simp [hc9]
        · rcases abs_le.mp hba with ⟨hbl, hbu⟩
          interval_cases b <;> (try norm_num at hd hpos hgcd) <;> (try omega)
          · have hc6 : c = 6 := by omega
            simp [hc6]
          · have hc6 : c = 6 := by omega
            simp [hc6]
        · rcases abs_le.mp hba with ⟨hbl, hbu⟩
          interval_cases b <;> (norm_num at hd; omega)
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h <;> (rw [h]; apply mem_reducedSet (by decide); refine ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by intro hh; norm_num at hh; try norm_num⟩)
    rw [h5, h13, h17]
    decide
  · intro a b c ha hdisc
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
    have hpR : (0 : ℝ) < 4 * (p : ℝ) := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      linarith
    have hsq : ((Real.sqrt (4 * (p : ℝ)) : ℂ)) ^ 2 = (4 * (p : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hpR)
    have hdiscC : (b : ℂ) ^ 2 - 4 * (a : ℂ) * (c : ℂ) = -(4 * (p : ℂ)) := by
      exact_mod_cast hdisc
    constructor
    · field_simp [haC]
      push_cast
      have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      have h0 : (-(b : ℂ) + Complex.I * (Real.sqrt (4 * (p : ℝ)) : ℂ)) *
          (-(b : ℂ) + Complex.I * (Real.sqrt (4 * (p : ℝ)) : ℂ) + 2 * (b : ℂ)) +
          (a : ℂ) * 2 ^ 2 * (c : ℂ) =
          -((b : ℂ) ^ 2 - 4 * (a : ℂ) * (c : ℂ)) +
            Complex.I ^ 2 * (Real.sqrt (4 * (p : ℝ)) : ℂ) ^ 2 := by ring
      rw [h0, hdiscC, hI, hsq]; push_cast; ring
    · have h2a : ((2 * (a : ℂ))⁻¹) = (((2 * (a : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [div_eq_mul_inv, h2a, Complex.mul_im]
      simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero,
        Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_re,
        zero_add, mul_zero, add_zero]
      exact mul_pos (Real.sqrt_pos.mpr hpR) (inv_pos.mpr (by linarith))
