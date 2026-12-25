import OMAStatements.S_mo_180283
import Mathlib

namespace OMA_Helpers
open Ordinal OMA.S_mo_180283

universe u

theorem cofMap_mono {Q : Type u} [Preorder Q] {p q : Q} {δ α : Ordinal.{0}} (h : q ≤ p)
    (H : CofMap p δ α) : CofMap q δ α := by
  obtain ⟨R, h1, h2, h3, h4⟩ := H
  exact ⟨R, h1, fun r hr => h2 r (hr.trans h), fun ξ hξ r hr => h3 ξ hξ r (hr.trans h),
    fun β hβ r hr => h4 β hβ r (hr.trans h)⟩

theorem cofEq_mono {Q : Type u} [Preorder Q] {p q : Q} {δ α : Ordinal.{0}} (h : q ≤ p)
    (H : CofEq p α δ) : CofEq q α δ :=
  ⟨cofMap_mono h H.1, fun d hd r hr => H.2 d hd r (hr.trans h)⟩

theorem cofMap_comp {Q : Type u} [Preorder Q] {p : Q} {ε δ α : Ordinal.{0}}
    (H : CofMap p ε δ) (K : CofMap p δ α) : CofMap p ε α := by
  obtain ⟨S, s1, s2, s3, s4⟩ := H
  obtain ⟨R, r1, r2, r3, r4⟩ := K
  refine ⟨fun q ξ η => ∃ ζ, S q ξ ζ ∧ R q ζ η, ?_, ?_, ?_, ?_⟩
  · rintro q r ξ η h ⟨ζ, a, b⟩
    exact ⟨ζ, s1 _ _ _ _ h a, r1 _ _ _ _ h b⟩
  · rintro q hq ξ ξ' η η' h h' ⟨ζ, a, b⟩ ⟨ζ', a', b'⟩
    obtain ⟨c, d⟩ := s2 q hq ξ ξ' ζ ζ' h h' a a'
    exact r2 q hq ζ ζ' η η' c d b b'
  · intro ξ hξ q hq
    obtain ⟨r, hr, ζ, a⟩ := s3 ξ hξ q hq
    have hz := (s2 r (hr.trans hq) ξ ξ ζ ζ le_rfl hξ a a).2
    obtain ⟨t, ht, η, b⟩ := r3 ζ hz r (hr.trans hq)
    exact ⟨t, ht.trans hr, η, ζ, s1 _ _ _ _ ht a, b⟩
  · intro β hβ q hq
    obtain ⟨r, hr, ζ, hζ, η, hη, a⟩ := r4 β hβ q hq
    obtain ⟨t, ht, ξ, hξ, ζ', hz, b⟩ := s4 ζ hζ r (hr.trans hq)
    have htp := ht.trans (hr.trans hq)
    have hz' := (s2 t htp ξ ξ ζ' ζ' le_rfl hξ b b).2
    obtain ⟨w, hw, η', c⟩ := r3 ζ' hz' t htp
    have := (r2 w (hw.trans htp) ζ ζ' η η' hz hz' (r1 _ _ _ _ (hw.trans ht) a) c).1
    exact ⟨w, hw.trans (ht.trans hr), ξ, hξ, η', hη.trans this, ζ', s1 _ _ _ _ hw b, c⟩

theorem omega_le {Q : Type u} [Preorder Q] {p : Q} {δ α : Ordinal.{0}}
    (hα : Order.IsSuccLimit α) (H : CofMap p δ α) : ω ≤ δ := by
  obtain ⟨R, h1, h2, h3, h4⟩ := H
  by_contra hlt
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (not_le.1 hlt)
  cases n with
  | zero =>
    obtain ⟨r, hr, ξ, hξ, _⟩ := h4 0 hα.bot_lt p le_rfl
    simp at hξ
  | succ n =>
    have hn : (n : Ordinal.{0}) < ((n + 1 : ℕ) : Ordinal.{0}) := by exact_mod_cast Nat.lt_succ_self n
    obtain ⟨r, hr, η, a⟩ := h3 n hn p le_rfl
    have hη := (h2 r hr n n η η le_rfl hn a a).2
    obtain ⟨t, ht, ξ, hξ, η', hh, b⟩ := h4 _ (hα.succ_lt hη) r hr
    have hx : ξ ≤ n := by
      rw [Nat.cast_succ] at hξ
      exact Order.lt_add_one_iff.1 hξ
    have := (h2 t (ht.trans hr) ξ n η' η hx hn b (h1 _ _ _ _ ht a)).1
    exact absurd (hh.trans this) (not_le.2 (Order.lt_succ η))

theorem exists_cofEq {Q : Type u} [Preorder Q] {p : Q} {δ α : Ordinal.{0}}
    (H : CofMap p δ α) : ∃ d ≤ δ, ∃ q ≤ p, CofEq q α d := by
  obtain ⟨d, ⟨q, hq, hd⟩, hm⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min
    {d | ∃ q ≤ p, CofMap q d α} ⟨δ, p, le_rfl, H⟩
  exact ⟨d, not_lt.1 (hm δ ⟨p, le_rfl, H⟩), q, hq, hd,
    fun d' hd' r hr h => hm d' ⟨r, hr.trans hq, h⟩ hd'⟩

theorem cofMap_id {Q : Type u} [Preorder Q] (p : Q) (α : Ordinal.{0}) : CofMap p α α := by
  refine ⟨fun _ ξ η => ξ = η, fun _ _ _ _ _ h => h, ?_, ?_, ?_⟩
  · rintro q _ ξ ξ' η η' h h' rfl rfl
    exact ⟨h, h'⟩
  · exact fun ξ _ q _ => ⟨q, le_rfl, ξ, rfl⟩
  · exact fun β hβ q _ => ⟨q, le_rfl, β, hβ, β, le_rfl, rfl⟩

section
variable {α : Ordinal.{0}} {P : Ordinal.{0} → Type u} [∀ i, Preorder (P i)]
    {ρ : ∀ i j, P j → P i}

theorem cofMap_pull (I : Iter α P ρ) {i j : Ordinal.{0}} (hij : i ≤ j) (hj : j ≤ α)
    {p : P i} {r : P j} (h : ρ i j r ≤ p) {δ ε : Ordinal.{0}} (H : CofMap p δ ε) :
    CofMap r δ ε := by
  obtain ⟨R, h1, h2, h3, h4⟩ := H
  have hm : ∀ q ≤ r, ρ i j q ≤ p := fun q hq => (I.mono i j hij hj _ _ hq).trans h
  refine ⟨fun q => R (ρ i j q), fun q r ξ η h => h1 _ _ _ _ (I.mono i j hij hj _ _ h),
    fun q hq => h2 _ (hm q hq), ?_, ?_⟩
  · intro ξ hξ q hq
    obtain ⟨s, hs, η, a⟩ := h3 ξ hξ _ (hm q hq)
    obtain ⟨t, ht, hts⟩ := I.lift i j hij hj q s hs
    exact ⟨t, ht, η, h1 _ _ _ _ hts a⟩
  · intro β hβ q hq
    obtain ⟨s, hs, ξ, hξ, η, hη, a⟩ := h4 β hβ _ (hm q hq)
    obtain ⟨t, ht, hts⟩ := I.lift i j hij hj q s hs
    exact ⟨t, ht, ξ, hξ, η, hη, h1 _ _ _ _ hts a⟩

theorem good_mono {γ : Ordinal.{0}} {p q : P γ} (h : q ≤ p) (H : Good α P ρ γ p) :
    Good α P ρ γ q := fun r hr => H r (hr.trans h)

theorem exists_good (hα : Order.IsSuccLimit α) (I : Iter α P ρ) {i : Ordinal.{0}} (hi : i < α)
    (p : P i) : ∃ k, i ≤ k ∧ k < α ∧ ∃ q : P k, ρ i k q ≤ p ∧ Good α P ρ k q := by
  obtain ⟨d0, _, q0, hq0, h0⟩ := exists_cofEq (cofMap_id p α)
  obtain ⟨δ, ⟨k, hik, hk, q, hq, hd⟩, hm⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min
    {d | ∃ k, i ≤ k ∧ k < α ∧ ∃ q : P k, ρ i k q ≤ p ∧ CofEq q α d}
    ⟨d0, i, le_rfl, hi, q0, by rw [I.id i hi.le]; exact hq0, h0⟩
  refine ⟨k, hik, hk, q, hq, ?_⟩
  intro q' hq' δ' hδ'
  have hd' := cofEq_mono hq' hd
  have e : δ' = δ := by
    rcases lt_trichotomy δ' δ with h | h | h
    · exact absurd hδ'.1 (hd'.2 _ h _ le_rfl)
    · exact h
    · exact absurd hd'.1 (hδ'.2 _ h _ le_rfl)
  subst e
  by_cases hw : δ' = ω
  · exact Or.inl hw
  refine Or.inr fun k' hk' hk'α r hr => ⟨lt_of_le_of_ne (omega_le hα hδ'.1) (Ne.symm hw), ?_⟩
  intro ε hε s hs hc
  have hsr : ρ k k' s ≤ q' := (I.mono k k' hk'.le hk'α.le _ _ hs).trans hr
  obtain ⟨d, hdε, t, ht, hdt⟩ := exists_cofEq
    (cofMap_comp hc (cofMap_pull I hk'.le hk'α.le hsr hδ'.1))
  refine hm d ⟨k', hik.trans hk'.le, hk'α, t, ?_, hdt⟩ (hdε.trans_lt hε)
  rw [← I.comp i k k' hik hk'.le hk'α.le]
  exact (I.mono i k hik hk.le _ _
    (((I.mono k k' hk'.le hk'α.le _ _ ht).trans hsr).trans hq')).trans hq

end
end OMA_Helpers

open OMA_Helpers OMA.S_mo_180283 in
theorem OMA.solution : type_of% @OMA.S_mo_180283.main := by
  intro α hα P _ ρ I
  have hopen : ∀ γ < α, ∀ p : P γ,
      (Good α P ρ γ p ∧ ∀ γ' < γ, ∀ r ≤ p, ¬ Good α P ρ γ' (ρ γ' γ r)) → ∀ q ≤ p,
      (Good α P ρ γ q ∧ ∀ γ' < γ, ∀ r ≤ q, ¬ Good α P ρ γ' (ρ γ' γ r)) :=
    fun γ _ p hp q hq => ⟨good_mono hq hp.1, fun γ' h r hr => hp.2 γ' h r (hr.trans hq)⟩
  have hdense : ∀ i < α, ∀ p : P i, ∃ k γ, i ≤ k ∧ γ ≤ k ∧ k < α ∧
      ∃ q : P k, ρ i k q ≤ p ∧ (Good α P ρ γ (ρ γ k q) ∧
        ∀ γ' < γ, ∀ r ≤ ρ γ k q, ¬ Good α P ρ γ' (ρ γ' γ r)) := by
    intro i hi p
    obtain ⟨k0, h1, h2, q0, h3, h4⟩ := exists_good hα I hi p
    obtain ⟨γ, ⟨k, hik, hγk, hk, q, hq, hg⟩, hm⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min
      {γ | ∃ k, i ≤ k ∧ γ ≤ k ∧ k < α ∧ ∃ q : P k, ρ i k q ≤ p ∧ Good α P ρ γ (ρ γ k q)}
      ⟨k0, k0, h1, le_rfl, h2, q0, h3, by rw [I.id k0 h2.le]; exact h4⟩
    refine ⟨k, γ, hik, hγk, hk, q, hq, hg, fun γ' hγ' r hr hG => ?_⟩
    obtain ⟨s, hs, hsr⟩ := I.lift γ k hγk hk.le q r hr
    refine hm γ' ⟨k, hik, hγ'.le.trans hγk, hk, s, (I.mono i k hik hk.le _ _ hs).trans hq, ?_⟩ hγ'
    rw [← I.comp γ' γ k hγ'.le hγk hk.le]
    exact good_mono (I.mono γ' γ hγ'.le (hγk.trans hk.le) _ _ hsr) hG
  refine ⟨fun γ => {p | Good α P ρ γ p ∧ ∀ γ' < γ, ∀ r ≤ p, ¬ Good α P ρ γ' (ρ γ' γ r)},
    hopen, ?_, hdense, ?_, ?_⟩
  · intro γ γ' h _ p hp q hq r hr hrp
    exact hq.2 γ h r hr (good_mono hrp hp.1)
  · rintro p ⟨i, hi, hb⟩
    obtain ⟨k, γ, hik, hγk, hk, q, hq, hD⟩ := hdense i hi (ρ i α p)
    obtain ⟨s, hs, hsq⟩ := hb k hik hk q hq
    refine ⟨γ, hγk.trans_lt hk, s, hs, ?_⟩
    rw [← I.comp γ k α hγk hk.le le_rfl]
    exact hopen γ (hγk.trans_lt hk) _ hD _ (I.mono γ k hγk hk.le _ _ hsq)
  · intro γ hγ p hp q hq δ hδ
    have hγ1 : γ + 1 < α := by
      have := hα.succ_lt hγ
      rwa [← Order.succ_eq_add_one]
    have hle : γ ≤ γ + 1 := (Order.lt_add_one_iff.2 le_rfl).le
    by_cases hw : δ = Ordinal.omega0
    · exact Or.inl hw
    refine Or.inr fun k hk hkα r hr => ?_
    have key : ∀ q' ≤ r, ∃ q'' ≤ q', RegUnc q'' δ := by
      intro q' hq'
      have h1 : ρ γ k q' ≤ q := (I.mono γ k hk.le hkα.le _ _ hq').trans hr
      obtain ⟨t, ht, ht'⟩ := I.lift γ (γ + 1) hle hγ1.le p _ (h1.trans hq)
      obtain ⟨s, hs, hsD⟩ := hp t ht
      have h2 := (I.mono γ (γ + 1) hle hγ1.le _ _ hs).trans ht'
      obtain ⟨q'', h3, h4⟩ := I.lift γ k hk.le hkα.le q' _ h2
      exact ⟨q'', h3, (hsD.1 _ le_rfl δ (cofEq_mono (h2.trans h1) hδ)).resolve_left hw
        k hk hkα q'' h4⟩
    refine ⟨(key r le_rfl).choose_spec.2.1, fun δ' hδ' q' hq' hc => ?_⟩
    obtain ⟨q'', h1, h2⟩ := key q' hq'
    exact h2.2 δ' hδ' q'' le_rfl (cofMap_mono h1 hc)
