import OMAStatements.S_mo_398425
import Mathlib

namespace OMA.S_mo_398425.Helper

open Classical

section
variable {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

lemma curveLen_add (X : Finset α) (w f g : α → K) :
    curveLen X w (fun x => f x + g x) = curveLen X w f + curveLen X w g := by
  simp [curveLen, add_mul, Finset.sum_add_distrib]

lemma curveLen_smul (X : Finset α) (w f : α → K) (c : K) :
    curveLen X w (fun x => c * f x) = c * curveLen X w f := by
  simp [curveLen, mul_assoc, Finset.mul_sum]

lemma curveLen_neg (X : Finset α) (w f : α → K) :
    curveLen X w (fun x => -f x) = -curveLen X w f := by
  simp [curveLen]

lemma curveLen_nonneg (X : Finset α) (w f : α → K)
    (hw : ∀ x ∈ X, 0 ≤ w x) (hf : ∀ x ∈ X, 0 ≤ f x) :
    0 ≤ curveLen X w f :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hf x hx) (hw x hx)

lemma energy_nonneg (X : Finset α) (f : α → K) : 0 ≤ energy X f :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma energy_eq_zero_iff (X : Finset α) (f : α → K) :
    energy X f = 0 ↔ ∀ x ∈ X, f x = 0 := by
  simp [energy, Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg (f x))]

lemma energy_smul (X : Finset α) (f : α → K) (c : K) :
    energy X (fun x => c * f x) = c * c * energy X f := by
  simp only [energy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma familyLen_le (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (ρ : α → K) {γ : ι} (hγ : γ ∈ Γ) :
    familyLen X Γ hΓ w ρ ≤ curveLen X (w γ) ρ :=
  Finset.inf'_le _ hγ

lemma le_familyLen (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (ρ : α → K) {b : K} (hb : ∀ γ ∈ Γ, b ≤ curveLen X (w γ) ρ) :
    b ≤ familyLen X Γ hΓ w ρ :=
  Finset.le_inf' hΓ _ hb

lemma familyLen_smul (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (ρ : α → K) {c : K} (hc : 0 ≤ c) :
    familyLen X Γ hΓ w (fun x => c * ρ x) = c * familyLen X Γ hΓ w ρ := by
  apply le_antisymm
  · obtain ⟨γ, hγ, hmin⟩ := Γ.exists_mem_eq_inf' hΓ (fun γ => curveLen X (w γ) ρ)
    calc familyLen X Γ hΓ w (fun x => c * ρ x)
        ≤ curveLen X (w γ) (fun x => c * ρ x) := familyLen_le X Γ hΓ w _ hγ
      _ = c * curveLen X (w γ) ρ := curveLen_smul X (w γ) ρ c
      _ = c * familyLen X Γ hΓ w ρ := by rw [familyLen, hmin]
  · refine le_familyLen X Γ hΓ w _ fun γ hγ => ?_
    rw [curveLen_smul]
    exact mul_le_mul_of_nonneg_left (familyLen_le X Γ hΓ w ρ hγ) hc

private structure CertIneq (α ι K : Type*) [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (Γ₀ : Finset ι) (w : ι → α → K) (ρ : α → K) where
  f : ι → K
  rhs : K
  h : α → K
  s : ι → K
  hs_nonneg : ∀ γ ∈ Γ₀, 0 ≤ s γ
  hf_eq : ∀ γ ∈ Γ₀, f γ = curveLen X (w γ) h + s γ
  hrhs_eq : rhs = ∑ x ∈ X, h x * ρ x

private def CertIneq.combine {X : Finset α} {Γ₀ : Finset ι} {w : ι → α → K} {ρ : α → K}
    (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p q : CertIneq α ι K X Γ₀ w ρ) : CertIneq α ι K X Γ₀ w ρ where
  f := fun γ => a * p.f γ + b * q.f γ
  rhs := a * p.rhs + b * q.rhs
  h := fun x => a * p.h x + b * q.h x
  s := fun γ => a * p.s γ + b * q.s γ
  hs_nonneg γ hγ := add_nonneg (mul_nonneg ha (p.hs_nonneg γ hγ)) (mul_nonneg hb (q.hs_nonneg γ hγ))
  hf_eq γ hγ := by
    rw [p.hf_eq γ hγ, q.hf_eq γ hγ, curveLen_add, curveLen_smul, curveLen_smul]
    ring
  hrhs_eq := by
    rw [p.hrhs_eq, q.hrhs_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

omit [IsOrderedRing K] in
private lemma exists_between_lists (lows highs : List K)
    (h : ∀ l ∈ lows, ∀ u ∈ highs, l ≤ u) :
    ∃ c₀ : K, (∀ l ∈ lows, l ≤ c₀) ∧ (∀ u ∈ highs, c₀ ≤ u) := by
  by_cases hl : lows.toFinset.Nonempty
  · refine ⟨lows.toFinset.sup' hl id, fun l hmem => ?_, fun u hu => ?_⟩
    · exact Finset.le_sup' id ((List.mem_toFinset).2 hmem)
    · exact Finset.sup'_le hl id fun l hmem => h l ((List.mem_toFinset).1 hmem) u hu
  · rw [Finset.not_nonempty_iff_eq_empty] at hl
    have hlow : ∀ l, l ∉ lows := fun l hmem => by
      have : l ∈ lows.toFinset := (List.mem_toFinset).2 hmem
      rw [hl] at this
      exact Finset.notMem_empty l this
    by_cases hh : highs.toFinset.Nonempty
    · refine ⟨highs.toFinset.inf' hh id, fun l hmem => absurd hmem (hlow l), fun u hu => ?_⟩
      exact Finset.inf'_le id ((List.mem_toFinset).2 hu)
    · rw [Finset.not_nonempty_iff_eq_empty] at hh
      refine ⟨0, fun l hmem => absurd hmem (hlow l), fun u hu => ?_⟩
      have : u ∈ highs.toFinset := (List.mem_toFinset).2 hu
      rw [hh] at this
      exact absurd this (Finset.notMem_empty u)

private lemma fourier_motzkin_elim {X : Finset α} {Γ : Finset ι} {hΓ : Γ.Nonempty}
    {w : ι → α → K} {ρ : α → K}
    (hdual : SatisfiesBeurlingDual X Γ hΓ w ρ)
    (Γ₀ : Finset ι)
    (hΓ₀ : Γ₀ = Γ.filter (fun γ => curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ))
    (S : Finset ι) :
    ∀ L : List (CertIneq α ι K X Γ₀ w ρ),
      (∀ q ∈ L, ∀ γ ∈ Γ₀, γ ∉ S → q.f γ = 0) →
      ∃ c : ι → K, ∀ q ∈ L, q.rhs ≤ ∑ γ ∈ Γ₀, q.f γ * c γ := by
  induction S using Finset.induction_on with
  | empty =>
    intro L hL
    refine ⟨fun _ => 0, fun q hq => ?_⟩
    simp only [mul_zero, Finset.sum_const_zero]
    have hneg_dual : 0 ≤ ∑ x ∈ X, (-q.h x) * ρ x := by
      apply hdual (fun x => -q.h x)
      intro γ hγ heq
      have hγ₀ : γ ∈ Γ₀ := hΓ₀ ▸ Finset.mem_filter.2 ⟨hγ, heq⟩
      have hfq0 := hL q hq γ hγ₀ (Finset.notMem_empty γ)
      have hfq := q.hf_eq γ hγ₀
      rw [hfq0] at hfq
      have hs := q.hs_nonneg γ hγ₀
      rw [curveLen_neg]
      linarith
    rw [q.hrhs_eq]
    simpa [neg_mul, Finset.sum_neg_distrib] using hneg_dual
  | @insert a S ha ih =>
    intro L hL
    by_cases ha₀ : a ∈ Γ₀
    · let Z := L.filter (fun q => q.f a = 0)
      let P := L.filter (fun q => 0 < q.f a)
      let N := L.filter (fun q => q.f a < 0)
      let comb := fun (p n : CertIneq α ι K X Γ₀ w ρ) =>
        CertIneq.combine (max (-n.f a) 0) (max (p.f a) 0) (le_max_right _ _) (le_max_right _ _) p n
      let L' := Z ++ P.flatMap (fun p => N.map (comb p))
      have hL' : ∀ q' ∈ L', ∀ γ ∈ Γ₀, γ ∉ S → q'.f γ = 0 := by
        intro q' hq' γ hγ hγS
        rw [List.mem_append] at hq'
        rcases hq' with hqZ | hqP
        · rw [List.mem_filter] at hqZ
          by_cases hγa : γ = a
          · subst hγa; exact of_decide_eq_true hqZ.2
          · exact hL q' hqZ.1 γ hγ (by simp [hγS, hγa])
        · rw [List.mem_flatMap] at hqP
          rcases hqP with ⟨p, hp, hqN⟩
          rw [List.mem_map] at hqN
          rcases hqN with ⟨n, hn, rfl⟩
          rw [List.mem_filter] at hp hn
          have hp_pos : 0 < p.f a := of_decide_eq_true hp.2
          have hn_neg : n.f a < 0 := of_decide_eq_true hn.2
          dsimp [comb, CertIneq.combine]
          rw [max_eq_left (neg_nonneg.2 hn_neg.le), max_eq_left hp_pos.le]
          by_cases hγa : γ = a
          · subst hγa; ring
          · have hp0 := hL p hp.1 γ hγ (by simp [hγS, hγa])
            have hn0 := hL n hn.1 γ hγ (by simp [hγS, hγa])
            rw [hp0, hn0]; ring
      obtain ⟨c, hc⟩ := ih L' hL'
      let rem : CertIneq α ι K X Γ₀ w ρ → K := fun q => q.rhs - ∑ γ ∈ Γ₀.erase a, q.f γ * c γ
      let lows := P.map (fun p => rem p / p.f a)
      let highs := N.map (fun n => rem n / n.f a)
      have hbounds : ∀ l ∈ lows, ∀ u ∈ highs, l ≤ u := by
        intro l hl u hu
        rw [List.mem_map] at hl hu
        rcases hl with ⟨p, hp, rfl⟩
        rcases hu with ⟨n, hn, rfl⟩
        have hp' := hp
        have hn' := hn
        rw [List.mem_filter] at hp' hn'
        have hp_pos : 0 < p.f a := of_decide_eq_true hp'.2
        have hn_neg : n.f a < 0 := of_decide_eq_true hn'.2
        have hmem_comb : comb p n ∈ L' := by
          apply List.mem_append_right
          exact List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨n, hn, rfl⟩⟩
        have hcomb := hc (comb p n) hmem_comb
        have hfa0 : (comb p n).f a = 0 := by
          dsimp [comb, CertIneq.combine]
          rw [max_eq_left (neg_nonneg.2 hn_neg.le), max_eq_left hp_pos.le]
          ring
        rw [← Finset.add_sum_erase _ _ ha₀, hfa0, zero_mul, zero_add] at hcomb
        have hrem_comb : (-n.f a) * rem p + p.f a * rem n ≤ 0 := by
          have h1 : (comb p n).rhs = (-n.f a) * p.rhs + p.f a * n.rhs := by
            dsimp [comb, CertIneq.combine]
            rw [max_eq_left (neg_nonneg.2 hn_neg.le), max_eq_left hp_pos.le]
          have h2 : ∑ γ ∈ Γ₀.erase a, (comb p n).f γ * c γ =
              (-n.f a) * (∑ γ ∈ Γ₀.erase a, p.f γ * c γ) +
              p.f a * (∑ γ ∈ Γ₀.erase a, n.f γ * c γ) := by
            simp only [comb, CertIneq.combine, max_eq_left (neg_nonneg.2 hn_neg.le),
              max_eq_left hp_pos.le, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
          dsimp [rem]
          linarith
        have hneg_pos : 0 < -n.f a := neg_pos.2 hn_neg
        rw [← neg_div_neg_eq (rem n) (n.f a), div_le_div_iff₀ hp_pos hneg_pos]
        linarith
      obtain ⟨c₀, hc_low, hc_high⟩ := exists_between_lists lows highs hbounds
      refine ⟨Function.update c a c₀, fun q hq => ?_⟩
      rw [← Finset.add_sum_erase _ _ ha₀, Function.update_self]
      have hsum_erase : ∑ γ ∈ Γ₀.erase a, q.f γ * Function.update c a c₀ γ =
          ∑ γ ∈ Γ₀.erase a, q.f γ * c γ := by
        refine Finset.sum_congr rfl fun γ hγ => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hγ)]
      rw [hsum_erase]
      rcases lt_trichotomy (q.f a) 0 with hneg | hzero | hpos
      · have hmemN : q ∈ N := List.mem_filter.2 ⟨hq, decide_eq_true hneg⟩
        have hle : c₀ ≤ rem q / q.f a := hc_high _ (List.mem_map.2 ⟨q, hmemN, rfl⟩)
        rw [← neg_div_neg_eq (rem q) (q.f a), le_div_iff₀ (neg_pos.2 hneg)] at hle
        dsimp [rem] at hle
        linarith
      · have hmemZ : q ∈ Z := List.mem_filter.2 ⟨hq, decide_eq_true hzero⟩
        have hq' := hc q (List.mem_append_left _ hmemZ)
        rw [← Finset.add_sum_erase _ _ ha₀, hzero, zero_mul, zero_add] at hq'
        rw [hzero, zero_mul, zero_add]
        exact hq'
      · have hmemP : q ∈ P := List.mem_filter.2 ⟨hq, decide_eq_true hpos⟩
        have hle : rem q / q.f a ≤ c₀ := hc_low _ (List.mem_map.2 ⟨q, hmemP, rfl⟩)
        rw [div_le_iff₀ hpos] at hle
        dsimp [rem] at hle
        linarith
    · exact ih L (fun q hq γ hγ hγS => hL q hq γ hγ (by
        intro hmem
        rw [Finset.mem_insert] at hmem
        rcases hmem with rfl | hmem
        · exact ha₀ hγ
        · exact hγS hmem))

lemma satisfiesBeurlingDual_iff_inMinimalConicHull
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K) :
    SatisfiesBeurlingDual X Γ hΓ w ρ ↔ InMinimalConicHull X Γ hΓ w ρ := by
  constructor
  · intro hdual
    let Γ₀ := Γ.filter (fun γ => curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ)
    let posX : α → CertIneq α ι K X Γ₀ w ρ := fun x₀ =>
      { f := fun γ => if x₀ ∈ X then w γ x₀ else 0
        rhs := if x₀ ∈ X then ρ x₀ else 0
        h := fun x => if x = x₀ then 1 else 0
        s := fun _ => 0
        hs_nonneg := fun _ _ => le_rfl
        hf_eq := fun _ _ => by simp [curveLen]
        hrhs_eq := by simp }
    let negX : α → CertIneq α ι K X Γ₀ w ρ := fun x₀ =>
      { f := fun γ => if x₀ ∈ X then -w γ x₀ else 0
        rhs := if x₀ ∈ X then -ρ x₀ else 0
        h := fun x => if x = x₀ then -1 else 0
        s := fun _ => 0
        hs_nonneg := fun _ _ => le_rfl
        hf_eq := fun _ _ => by simp [curveLen]
        hrhs_eq := by simp }
    let nonnegΓ : ι → CertIneq α ι K X Γ₀ w ρ := fun γ₀ =>
      { f := fun γ => if γ = γ₀ then 1 else 0
        rhs := 0
        h := fun _ => 0
        s := fun γ => if γ = γ₀ then 1 else 0
        hs_nonneg := fun γ _ => by split_ifs <;> norm_num
        hf_eq := fun _ _ => by simp [curveLen]
        hrhs_eq := by simp }
    let L := X.toList.map posX ++ X.toList.map negX ++ Γ₀.toList.map nonnegΓ
    have hL : ∀ q ∈ L, ∀ γ ∈ Γ₀, γ ∉ Γ₀ → q.f γ = 0 := fun _ _ _ hγ hnot => absurd hγ hnot
    obtain ⟨c, hc⟩ := fourier_motzkin_elim hdual Γ₀ rfl Γ₀ L hL
    refine ⟨fun γ => if γ ∈ Γ₀ then c γ else 0, ?_, ?_, ?_⟩
    · intro γ hγ
      by_cases hγ₀ : γ ∈ Γ₀
      · simp only [hγ₀, ↓reduceIte]
        have hmem : nonnegΓ γ ∈ L := by
          apply List.mem_append_right
          exact List.mem_map.2 ⟨γ, Finset.mem_toList.2 hγ₀, rfl⟩
        have hq := hc (nonnegΓ γ) hmem
        simpa [nonnegΓ, hγ₀] using hq
      · simp [hγ₀]
    · intro γ hγ hne
      have hγ₀ : γ ∉ Γ₀ := by simp [Γ₀, hγ, hne]
      simp [hγ₀]
    · intro x hx
      have hmemP : posX x ∈ L := by
        apply List.mem_append_left
        apply List.mem_append_left
        exact List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩
      have hmemN : negX x ∈ L := by
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩
      have hP := hc (posX x) hmemP
      have hN := hc (negX x) hmemN
      have hsum : ∑ γ ∈ Γ, (if γ ∈ Γ₀ then c γ else 0) * w γ x =
          ∑ γ ∈ Γ₀, c γ * w γ x := by
        rw [Finset.sum_congr rfl (fun γ _ => ite_mul (γ ∈ Γ₀) (c γ) 0 (w γ x))]
        simp only [zero_mul]
        rw [← Finset.sum_filter]
        congr 1
        ext γ
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.1 h).1, h⟩⟩
      rw [hsum]
      have hP' : ρ x ≤ ∑ γ ∈ Γ₀, c γ * w γ x := by
        simpa [posX, hx, mul_comm] using hP
      have hN' : -ρ x ≤ ∑ γ ∈ Γ₀, -(c γ * w γ x) := by
        simpa [negX, hx, mul_comm, neg_mul] using hN
      rw [Finset.sum_neg_distrib] at hN'
      linarith
  · rintro ⟨c, hc_nonneg, hc_supp, hc_eq⟩ h hh
    have h1 : ∑ x ∈ X, h x * ρ x = ∑ γ ∈ Γ, c γ * curveLen X (w γ) h := by
      calc ∑ x ∈ X, h x * ρ x
          = ∑ x ∈ X, h x * ∑ γ ∈ Γ, c γ * w γ x := by
            refine Finset.sum_congr rfl fun x hx => by rw [hc_eq x hx]
        _ = ∑ x ∈ X, ∑ γ ∈ Γ, c γ * (h x * w γ x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => by ring
        _ = ∑ γ ∈ Γ, ∑ x ∈ X, c γ * (h x * w γ x) := Finset.sum_comm
        _ = ∑ γ ∈ Γ, c γ * curveLen X (w γ) h := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [← Finset.mul_sum]
            rfl
    rw [h1]
    refine Finset.sum_nonneg fun γ hγ => ?_
    by_cases heq : curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ
    · exact mul_nonneg (hc_nonneg γ hγ) (hh γ hγ heq)
    · rw [hc_supp γ hγ heq, zero_mul]

lemma sum_c_eq_energy_div
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K)
    (hL_pos : 0 < familyLen X Γ hΓ w ρ)
    (c : ι → K)
    (hc_supp : ∀ γ ∈ Γ, curveLen X (w γ) ρ ≠ familyLen X Γ hΓ w ρ → c γ = 0)
    (hc_eq : ∀ x ∈ X, ρ x = ∑ γ ∈ Γ, c γ * w γ x) :
    (∑ γ ∈ Γ, c γ) = energy X ρ / familyLen X Γ hΓ w ρ := by
  have hE : energy X ρ = (∑ γ ∈ Γ, c γ) * familyLen X Γ hΓ w ρ := by
    calc energy X ρ
        = ∑ x ∈ X, ρ x * (∑ γ ∈ Γ, c γ * w γ x) := by
          refine Finset.sum_congr rfl fun x hx => by rw [← hc_eq x hx]
      _ = ∑ x ∈ X, ∑ γ ∈ Γ, c γ * (ρ x * w γ x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => by ring
      _ = ∑ γ ∈ Γ, ∑ x ∈ X, c γ * (ρ x * w γ x) := Finset.sum_comm
      _ = ∑ γ ∈ Γ, c γ * curveLen X (w γ) ρ := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [← Finset.mul_sum]
          rfl
      _ = ∑ γ ∈ Γ, c γ * familyLen X Γ hΓ w ρ := by
          refine Finset.sum_congr rfl fun γ hγ => ?_
          by_cases heq : curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ
          · rw [heq]
          · rw [hc_supp γ hγ heq, zero_mul, zero_mul]
      _ = (∑ γ ∈ Γ, c γ) * familyLen X Γ hΓ w ρ := (Finset.sum_mul _ _ _).symm
  exact eq_div_of_mul_eq hL_pos.ne' hE.symm

lemma inMinimalConicHull_measure_decomp
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K)
    (hL_pos : 0 < familyLen X Γ hΓ w ρ)
    (hcone : InMinimalConicHull X Γ hΓ w ρ) :
    ∃ c : ι → K,
      (∀ γ ∈ Γ, 0 ≤ c γ) ∧
      (∀ γ ∈ Γ, curveLen X (w γ) ρ ≠ familyLen X Γ hΓ w ρ → c γ = 0) ∧
      (∀ x ∈ X, ρ x * ρ x = ∑ γ ∈ Γ, c γ * (ρ x * w γ x)) ∧
      (∑ γ ∈ Γ, c γ) = energy X ρ / familyLen X Γ hΓ w ρ ∧
      (energy X ρ = familyLen X Γ hΓ w ρ → (∑ γ ∈ Γ, c γ) = 1) := by
  rcases hcone with ⟨c, hc_nonneg, hc_supp, hc_eq⟩
  have hsum := sum_c_eq_energy_div X Γ hΓ w ρ hL_pos c hc_supp hc_eq
  refine ⟨c, hc_nonneg, hc_supp, ?_, hsum, fun heq => ?_⟩
  · intro x hx
    rw [hc_eq x hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => by ring
  · rw [hsum, heq, div_self hL_pos.ne']

lemma inMinimalConicHull_implies_isExtremal
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (hw : ∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x)
    (ρ : α → K) (hρ_nonneg : ∀ x ∈ X, 0 ≤ ρ x) (hρ_pos : 0 < energy X ρ)
    (hL_pos : 0 < familyLen X Γ hΓ w ρ)
    (hcone : InMinimalConicHull X Γ hΓ w ρ) :
    IsExtremal X Γ hΓ w ρ := by
  refine ⟨hρ_nonneg, hρ_pos, fun σ hσ_nonneg hσ_pos => ?_⟩
  rcases hcone with ⟨c, hc_nonneg, hc_supp, hc_eq⟩
  have hsum_c := sum_c_eq_energy_div X Γ hΓ w ρ hL_pos c hc_supp hc_eq
  set Lρ := familyLen X Γ hΓ w ρ
  set Lσ := familyLen X Γ hΓ w σ
  have hLσ_nonneg : 0 ≤ Lσ :=
    le_familyLen X Γ hΓ w σ fun γ hγ => curveLen_nonneg X (w γ) σ (hw γ hγ) hσ_nonneg
  have hdot : (energy X ρ / Lρ) * Lσ ≤ ∑ x ∈ X, σ x * ρ x := by
    calc (energy X ρ / Lρ) * Lσ
        = (∑ γ ∈ Γ, c γ) * Lσ := by rw [hsum_c]
      _ = ∑ γ ∈ Γ, c γ * Lσ := Finset.sum_mul _ _ _
      _ ≤ ∑ γ ∈ Γ, c γ * curveLen X (w γ) σ := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          exact mul_le_mul_of_nonneg_left (familyLen_le X Γ hΓ w σ hγ) (hc_nonneg γ hγ)
      _ = ∑ γ ∈ Γ, ∑ x ∈ X, c γ * (σ x * w γ x) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [curveLen, Finset.mul_sum]
      _ = ∑ x ∈ X, ∑ γ ∈ Γ, c γ * (σ x * w γ x) := Finset.sum_comm
      _ = ∑ x ∈ X, σ x * ∑ γ ∈ Γ, c γ * w γ x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => by ring
      _ = ∑ x ∈ X, σ x * ρ x := by
          refine Finset.sum_congr rfl fun x hx => by rw [← hc_eq x hx]
  have hlhs_nonneg : 0 ≤ (energy X ρ / Lρ) * Lσ :=
    mul_nonneg (div_nonneg hρ_pos.le hL_pos.le) hLσ_nonneg
  have hsq : ((energy X ρ / Lρ) * Lσ) ^ 2 ≤ (∑ x ∈ X, σ x * ρ x) ^ 2 :=
    pow_le_pow_left₀ hlhs_nonneg hdot 2
  have hcs : (∑ x ∈ X, σ x * ρ x) ^ 2 ≤ energy X σ * energy X ρ := by
    simpa [energy, sq] using Finset.sum_mul_sq_le_sq_mul_sq X σ ρ
  have hcomb : ((energy X ρ / Lρ) * Lσ) ^ 2 ≤ energy X σ * energy X ρ := hsq.trans hcs
  rw [div_le_div_iff₀ hσ_pos hρ_pos]
  have hLρ_sq_pos : 0 < Lρ ^ 2 := pow_pos hL_pos 2
  have h1 : (energy X ρ * Lσ) ^ 2 ≤ Lρ ^ 2 * (energy X σ * energy X ρ) := by
    have heq : (energy X ρ * Lσ) ^ 2 = Lρ ^ 2 * ((energy X ρ / Lρ) * Lσ) ^ 2 := by
      field_simp [hL_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hcomb hLρ_sq_pos.le
  have h2 : energy X ρ * (Lσ ^ 2 * energy X ρ) ≤ energy X ρ * (Lρ ^ 2 * energy X σ) := by
    nlinarith
  exact le_of_mul_le_mul_left h2 hρ_pos

lemma isExtremal_implies_satisfiesBeurlingDual
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (hw : ∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x)
    (ρ : α → K) (hρ_pos : 0 < energy X ρ)
    (hL_pos : 0 < familyLen X Γ hΓ w ρ)
    (hext : IsExtremal X Γ hΓ w ρ) :
    SatisfiesBeurlingDual X Γ hΓ w ρ := by
  intro h hh
  by_contra hneg
  push Not at hneg
  set Lρ := familyLen X Γ hΓ w ρ
  let h' : α → K := fun x => if ρ x = 0 then max (h x) 0 else h x
  have hS_eq : ∑ x ∈ X, h' x * ρ x = ∑ x ∈ X, h x * ρ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [h']
    split_ifs with h0
    · simp [h0]
    · rfl
  set S : K := ∑ x ∈ X, h' x * ρ x
  have hS_neg : S < 0 := hS_eq ▸ hneg
  have h_le_h' : ∀ x ∈ X, h x ≤ h' x := fun x _ => by
    dsimp [h']
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hlen_le : ∀ γ ∈ Γ, curveLen X (w γ) h ≤ curveLen X (w γ) h' := fun γ hγ =>
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (h_le_h' x hx) (hw γ hγ x hx)
  have hX : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hXe
    simp [energy, hXe] at hρ_pos
  let c₁ : K := if energy X h' = 0 then 1 else (-S) / energy X h'
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    split_ifs with h0
    · exact zero_lt_one
    · have hEpos : 0 < energy X h' := lt_of_le_of_ne (energy_nonneg X h') (Ne.symm h0)
      exact div_pos (neg_pos.2 hS_neg) hEpos
  let bx : α → K := fun x => if ρ x = 0 ∨ 0 ≤ h' x then 1 else ρ x / (-h' x)
  have hbx : ∀ x ∈ X, 0 < bx x := fun x hx => by
    dsimp [bx]
    split_ifs with hcond
    · exact zero_lt_one
    · push Not at hcond
      have hρx_pos : 0 < ρ x := lt_of_le_of_ne (hext.1 x hx) (Ne.symm hcond.1)
      exact div_pos hρx_pos (neg_pos.2 hcond.2)
  let bγ : ι → K := fun γ =>
    if curveLen X (w γ) ρ = Lρ ∨ 0 ≤ curveLen X (w γ) h' then 1
    else (curveLen X (w γ) ρ - Lρ) / (-curveLen X (w γ) h')
  have hbγ : ∀ γ ∈ Γ, 0 < bγ γ := fun γ hγ => by
    dsimp [bγ]
    split_ifs with hcond
    · exact zero_lt_one
    · push Not at hcond
      have hgap : 0 < curveLen X (w γ) ρ - Lρ :=
        sub_pos.2 (lt_of_le_of_ne (familyLen_le X Γ hΓ w ρ hγ) (Ne.symm hcond.1))
      exact div_pos hgap (neg_pos.2 hcond.2)
  let ε : K := min c₁ (min (X.inf' hX bx) (Γ.inf' hΓ bγ))
  have hε_pos : 0 < ε :=
    lt_min hc₁ (lt_min ((Finset.lt_inf'_iff _).2 hbx) ((Finset.lt_inf'_iff _).2 hbγ))
  have hε_c₁ : ε ≤ c₁ := min_le_left _ _
  have hε_bx : ∀ x ∈ X, ε ≤ bx x := fun x hx =>
    (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le bx hx))
  have hε_bγ : ∀ γ ∈ Γ, ε ≤ bγ γ := fun γ hγ =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le bγ hγ))
  let σ : α → K := fun x => ρ x + ε * h' x
  have hσ_nonneg : ∀ x ∈ X, 0 ≤ σ x := fun x hx => by
    dsimp [σ]
    by_cases h0 : ρ x = 0
    · have hh' : 0 ≤ h' x := by simp [h', h0]
      rw [h0, zero_add]
      exact mul_nonneg hε_pos.le hh'
    · by_cases hh' : 0 ≤ h' x
      · exact add_nonneg (hext.1 x hx) (mul_nonneg hε_pos.le hh')
      · push Not at hh'
        have hle := hε_bx x hx
        have hcond : ¬(ρ x = 0 ∨ 0 ≤ h' x) := by
          rintro (h1 | h1)
          · exact h0 h1
          · exact absurd h1 (not_le.2 hh')
        simp only [bx, hcond, ↓reduceIte] at hle
        rw [le_div_iff₀ (neg_pos.2 hh'), mul_neg] at hle
        linarith
  have hL_le_σ : ∀ γ ∈ Γ, Lρ ≤ curveLen X (w γ) σ := fun γ hγ => by
    have hlin : curveLen X (w γ) σ = curveLen X (w γ) ρ + ε * curveLen X (w γ) h' := by
      simp only [σ]
      rw [curveLen_add, curveLen_smul]
    rw [hlin]
    by_cases heq : curveLen X (w γ) ρ = Lρ
    · have hh' : 0 ≤ curveLen X (w γ) h' := (hh γ hγ heq).trans (hlen_le γ hγ)
      rw [heq]
      linarith [mul_nonneg hε_pos.le hh']
    · by_cases hh' : 0 ≤ curveLen X (w γ) h'
      · have hle : Lρ ≤ curveLen X (w γ) ρ := familyLen_le X Γ hΓ w ρ hγ
        linarith [mul_nonneg hε_pos.le hh']
      · push Not at hh'
        have hle := hε_bγ γ hγ
        have hcond : ¬(curveLen X (w γ) ρ = Lρ ∨ 0 ≤ curveLen X (w γ) h') := by
          rintro (h1 | h1)
          · exact heq h1
          · exact absurd h1 (not_le.2 hh')
        simp only [bγ, hcond, ↓reduceIte] at hle
        rw [le_div_iff₀ (neg_pos.2 hh'), mul_neg] at hle
        linarith
  have hLσ_ge : Lρ ≤ familyLen X Γ hΓ w σ := le_familyLen X Γ hΓ w σ hL_le_σ
  have hσ_pos : 0 < energy X σ := by
    by_contra hle
    have h0 : energy X σ = 0 := le_antisymm (not_lt.1 hle) (energy_nonneg X σ)
    have hσ0 := (energy_eq_zero_iff X σ).1 h0
    obtain ⟨γ, hγ⟩ := hΓ
    have hlen0 : curveLen X (w γ) σ = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hσ0 x hx, zero_mul]
    linarith [hL_le_σ γ hγ]
  have hE_lt : energy X σ < energy X ρ := by
    have hE_exp : energy X σ = energy X ρ + 2 * ε * S + ε * ε * energy X h' := by
      calc energy X σ
          = ∑ x ∈ X, (ρ x + ε * h' x) * (ρ x + ε * h' x) := rfl
        _ = ∑ x ∈ X, (ρ x * ρ x + 2 * ε * (h' x * ρ x) + ε * ε * (h' x * h' x)) := by
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = energy X ρ + 2 * ε * S + ε * ε * energy X h' := by
            simp only [energy, S, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hE_exp]
    by_cases hE0 : energy X h' = 0
    · rw [hE0, mul_zero, add_zero]
      have : 2 * ε * S < 0 := mul_neg_of_pos_of_neg (mul_pos zero_lt_two hε_pos) hS_neg
      linarith
    · have hEpos : 0 < energy X h' := lt_of_le_of_ne (energy_nonneg X h') (Ne.symm hE0)
      have hle : ε ≤ (-S) / energy X h' := by simpa [c₁, hE0] using hε_c₁
      rw [le_div_iff₀ hEpos] at hle
      have hmid : 2 * S + ε * energy X h' ≤ S := by linarith
      have hlt : ε * (2 * S + ε * energy X h') < 0 :=
        mul_neg_of_pos_of_neg hε_pos (hmid.trans_lt hS_neg)
      nlinarith
  have hmax := hext.2.2 σ hσ_nonneg hσ_pos
  have hsq : Lρ ^ 2 ≤ familyLen X Γ hΓ w σ ^ 2 := pow_le_pow_left₀ hL_pos.le hLσ_ge 2
  have h1 : Lρ ^ 2 / energy X σ ≤ familyLen X Γ hΓ w σ ^ 2 / energy X σ :=
    div_le_div_of_nonneg_right hsq hσ_pos.le
  have h2 : Lρ ^ 2 / energy X σ ≤ Lρ ^ 2 / energy X ρ := h1.trans hmax
  rw [div_le_div_iff₀ hσ_pos hρ_pos] at h2
  have hLρ_sq : 0 < Lρ ^ 2 := pow_pos hL_pos 2
  nlinarith

lemma isExtremal_unique
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (ρ σ : α → K)
    (hρ : IsExtremal X Γ hΓ w ρ) (hσ : IsExtremal X Γ hΓ w σ)
    (hLρ : 0 < familyLen X Γ hΓ w ρ) (hLσ : 0 < familyLen X Γ hΓ w σ) :
    ∀ x ∈ X, σ x = (familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ) * ρ x := by
  set Lρ := familyLen X Γ hΓ w ρ
  set Lσ := familyLen X Γ hΓ w σ
  set k : K := Lρ / Lσ with hk
  have hk_pos : 0 < k := div_pos hLρ hLσ
  let σ' : α → K := fun x => k * σ x
  have hσ'_nonneg : ∀ x ∈ X, 0 ≤ σ' x := fun x hx => mul_nonneg hk_pos.le (hσ.1 x hx)
  have hLσ' : familyLen X Γ hΓ w σ' = Lρ := by
    rw [familyLen_smul X Γ hΓ w σ hk_pos.le]
    show Lρ / Lσ * Lσ = Lρ
    exact div_mul_cancel₀ Lρ hLσ.ne'
  have hEσ' : energy X σ' = k * k * energy X σ := energy_smul X σ k
  have hEσ'_pos : 0 < energy X σ' := by
    rw [hEσ']
    exact mul_pos (mul_pos hk_pos hk_pos) hσ.2.1
  have hmax₁ : Lρ ^ 2 / energy X σ' ≤ Lρ ^ 2 / energy X ρ := by
    have := hρ.2.2 σ' hσ'_nonneg hEσ'_pos
    rwa [hLσ'] at this
  have hmax₂ : Lρ ^ 2 / energy X ρ ≤ Lσ ^ 2 / energy X σ := hσ.2.2 ρ hρ.1 hρ.2.1
  have hratio : Lσ ^ 2 / energy X σ = Lρ ^ 2 / energy X σ' := by
    rw [hEσ', hk]
    have := hσ.2.1.ne'
    have := hLσ.ne'
    have := hLρ.ne'
    field_simp
  have heq_div : Lρ ^ 2 / energy X ρ = Lρ ^ 2 / energy X σ' :=
    le_antisymm (hmax₂.trans_eq hratio) hmax₁
  have hE_eq : energy X ρ = energy X σ' := by
    have hLρ_sq : Lρ ^ 2 ≠ 0 := (pow_pos hLρ 2).ne'
    rw [div_eq_div_iff hρ.2.1.ne' hEσ'_pos.ne'] at heq_div
    exact (mul_left_cancel₀ hLρ_sq heq_div).symm
  let τ : α → K := fun x => (ρ x + σ' x) / 2
  have hτ_nonneg : ∀ x ∈ X, 0 ≤ τ x := fun x hx =>
    div_nonneg (add_nonneg (hρ.1 x hx) (hσ'_nonneg x hx)) zero_le_two
  have hLτ_ge : Lρ ≤ familyLen X Γ hΓ w τ := by
    refine le_familyLen X Γ hΓ w τ fun γ hγ => ?_
    have hτ_len : curveLen X (w γ) τ = (curveLen X (w γ) ρ + curveLen X (w γ) σ') / 2 := by
      simp only [τ, curveLen, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hτ_len]
    have h1 := familyLen_le X Γ hΓ w ρ hγ
    have h2 : Lρ ≤ curveLen X (w γ) σ' := hLσ' ▸ familyLen_le X Γ hΓ w σ' hγ
    linarith
  have hEτ_pos : 0 < energy X τ := by
    by_contra hle
    have h0 : energy X τ = 0 := le_antisymm (not_lt.1 hle) (energy_nonneg X τ)
    have hτ0 := (energy_eq_zero_iff X τ).1 h0
    obtain ⟨γ, hγ⟩ := hΓ
    have hlen0 : curveLen X (w γ) τ = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hτ0 x hx, zero_mul]
    have hlen_ge : Lρ ≤ curveLen X (w γ) τ := hLτ_ge.trans (familyLen_le X Γ _ w τ hγ)
    linarith
  have hmaxτ := hρ.2.2 τ hτ_nonneg hEτ_pos
  have hsqτ : Lρ ^ 2 ≤ familyLen X Γ hΓ w τ ^ 2 := pow_le_pow_left₀ hLρ.le hLτ_ge 2
  have hleτ : Lρ ^ 2 / energy X τ ≤ Lρ ^ 2 / energy X ρ :=
    (div_le_div_of_nonneg_right hsqτ hEτ_pos.le).trans hmaxτ
  rw [div_le_div_iff₀ hEτ_pos hρ.2.1] at hleτ
  have hLρ_sq : 0 < Lρ ^ 2 := pow_pos hLρ 2
  have hEρ_le_τ : energy X ρ ≤ energy X τ := by nlinarith
  let diff : α → K := fun x => (ρ x - σ' x) / 2
  have hpara : energy X τ + energy X diff = (energy X ρ + energy X σ') / 2 := by
    simp only [energy, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [τ, diff]
    ring
  have hEdiff_le : energy X diff ≤ 0 := by linarith
  have hEdiff_0 : energy X diff = 0 := le_antisymm hEdiff_le (energy_nonneg X diff)
  have hdiff0 := (energy_eq_zero_iff X diff).1 hEdiff_0
  intro x hx
  have hdx : (ρ x - σ' x) / 2 = 0 := hdiff0 x hx
  have hσ'x : k * σ x = ρ x := by
    have : σ' x = k * σ x := rfl
    linarith
  rw [← hσ'x, hk]
  have := hLσ.ne'
  have := hLρ.ne'
  field_simp

end

end OMA.S_mo_398425.Helper

theorem OMA.solution : type_of% @OMA.S_mo_398425.main := by
  intro α ι K _ _ _ X Γ hΓ w hw
  refine ⟨?_, ?_⟩
  · intro ρ hρ_nonneg hρ_pos hL_pos
    have h_iff2 := OMA.S_mo_398425.Helper.satisfiesBeurlingDual_iff_inMinimalConicHull X Γ hΓ w ρ
    have h_iff1 : OMA.S_mo_398425.IsExtremal X Γ hΓ w ρ ↔
        OMA.S_mo_398425.SatisfiesBeurlingDual X Γ hΓ w ρ :=
      ⟨OMA.S_mo_398425.Helper.isExtremal_implies_satisfiesBeurlingDual X Γ hΓ w hw ρ hρ_pos hL_pos,
       fun hdual =>
         OMA.S_mo_398425.Helper.inMinimalConicHull_implies_isExtremal X Γ hΓ w hw ρ hρ_nonneg
           hρ_pos hL_pos (h_iff2.1 hdual)⟩
    exact ⟨h_iff1, h_iff2,
      OMA.S_mo_398425.Helper.inMinimalConicHull_measure_decomp X Γ hΓ w ρ hL_pos⟩
  · intro ρ σ hρ hσ hLρ hLσ x hx
    exact OMA.S_mo_398425.Helper.isExtremal_unique X Γ hΓ w ρ σ hρ hσ hLρ hLσ x hx
