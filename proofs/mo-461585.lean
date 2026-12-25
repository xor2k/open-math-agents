import OMAStatements.S_mo_461585
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_461585

section
variable {A : Type} (P : PCA A)

def ap (p q : Part A) : Part A := p.bind fun u => q.bind fun v => P.app u v

lemma ap_some (a b : A) : ap P (Part.some a) (Part.some b) = P.app a b := by
  simp [ap]

def Rep (f : A → Part A) : Prop := ∃ e, ∀ x, P.app e x = f x

lemma rep_const (a : A) : Rep P (fun _ => Part.some a) := by
  obtain ⟨ka, _, h⟩ := P.k_spec a
  exact ⟨ka, h⟩

lemma rep_app {f g : A → Part A} (hf : Rep P f) (hg : Rep P g) :
    Rep P (fun x => ap P (f x) (g x)) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  obtain ⟨sa, _, h⟩ := P.s_spec a
  obtain ⟨sab, _, h2⟩ := h b
  refine ⟨sab, fun x => ?_⟩
  rw [h2, ha, hb]; rfl

lemma rep_id : Rep P (fun x => Part.some x) := by
  obtain ⟨e, he⟩ := rep_app P (f := fun x => P.app P.k x) (g := fun x => P.app P.k x)
    ⟨P.k, fun _ => rfl⟩ ⟨P.k, fun _ => rfl⟩
  refine ⟨e, fun x => ?_⟩
  obtain ⟨kx, h1, h2⟩ := P.k_spec x
  rw [he]
  beta_reduce
  rw [h1, ap_some, h2]

lemma bools_exist : ∃ tt ff, IsBools P tt ff := by
  obtain ⟨i, hi⟩ := rep_id P
  obtain ⟨ki, _, hki⟩ := P.k_spec i
  refine ⟨P.k, ki, fun x y => ⟨?_, ?_⟩⟩
  · obtain ⟨kx, h1, h2⟩ := P.k_spec x
    simp [PCA.app2, h1, h2]
  · simp [PCA.app2, hki, hi]

variable {P} {tt ff : A}

lemma app2_eq (a x y : A) :
    ap P (ap P (Part.some a) (Part.some x)) (Part.some y) = P.app2 a x y := by
  simp [ap, PCA.app2]

lemma pair_exists (h : IsBools P tt ff) (a b : A) : ∃ w, Codes P tt ff w a b := by
  obtain ⟨w, hw⟩ := rep_app P (rep_app P (rep_id P) (rep_const P a)) (rep_const P b)
  beta_reduce at hw
  refine ⟨w, ?_, ?_⟩
  · rw [hw, app2_eq, (h a b).1]
  · rw [hw, app2_eq, (h a b).2]

lemma no_omni (h : IsBools P tt ff) (hT : HasT P tt ff) (hu : ∃ a b, ¬ (P.app a b).Dom) :
    ¬ ∃ r, Omni P tt ff r := by
  rintro ⟨r, hr⟩
  obtain ⟨t, ht, hdom⟩ := hT
  obtain ⟨a, b, hab⟩ := hu
  have hne : tt ≠ ff := by
    intro he
    subst he
    apply hab
    rw [hdom]
    exact ⟨tt, by simpa using ht a b tt⟩
  obtain ⟨f1, hf1⟩ := rep_app P (rep_const P a) (rep_const P b)
  obtain ⟨f2, hf2⟩ := rep_const P P.k
  obtain ⟨d, hd⟩ := rep_app P (rep_app P (rep_app P (rep_app P (rep_app P (rep_const P r)
    (rep_app P (rep_app P (rep_const P t) (rep_id P)) (rep_id P))) (rep_const P tt))
    (rep_const P f1)) (rep_const P f2)) (rep_const P P.k)
  have hdd := hd d
  beta_reduce at hdd hf1 hf2
  have h2 : ∃ e, P.app2 t d d = Part.some e := by
    have h0 : (P.app3 t d d tt).Dom := by
      rcases ht d d tt with h | h <;> rw [h] <;> trivial
    unfold PCA.app3 at h0
    have h1 : (P.app2 t d d).Dom := h0.1
    exact ⟨_, (Part.some_get h1).symm⟩
  obtain ⟨e, he⟩ := h2
  have h3 : ∀ z, P.app3 t d d z = P.app e z := by
    intro z; simp [PCA.app3, he]
  have hD := hdom d d
  have htd := ht d d
  simp only [h3] at htd hD
  classical
  obtain ⟨w, c, u, hw, ⟨hc, hu⟩, H⟩ := hr (fun z => decide (P.app e z = Part.some tt)) e (by
    intro z
    by_cases hz : P.app e z = Part.some tt
    · simp [hz]
    · simpa [hz] using htd z)
  rw [app2_eq, he, ap_some, hw, ap_some, hc, app2_eq] at hdd
  rcases H with ⟨hc1, x, v, _, hx⟩ | ⟨hc1, hx⟩
  · rw [hc1, (h f1 f2).1, ap_some, hf1, ap_some] at hdd
    rw [hdd] at hD
    apply hab
    rw [hD]
    refine ⟨x, (htd x).resolve_left ?_⟩
    simpa using hx
  · rw [hc1, (h f1 f2).2, ap_some, hf2] at hdd
    rw [hdd] at hD
    obtain ⟨z, hz⟩ := hD.1 trivial
    have := (hx z).2
    simp only [decide_eq_true_eq] at this
    rw [hz] at this
    exact hne (Part.some_injective this).symm

lemma no_wlem (hne : tt ≠ ff) :
    ¬ Realized P tt ff (.or (.not (.atom 0)) (.not (.not (.atom 0)))) := by
  rintro ⟨r, hr⟩
  obtain ⟨c, u, ⟨hc, hu⟩, h⟩ := hr (fun _ => Set.univ)
  obtain ⟨c', u', ⟨hc', hu'⟩, h'⟩ := hr (fun _ => ∅)
  have e1 : c = c' := Part.some_injective (hc.symm.trans hc')
  subst e1
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨b, _, hb⟩ := h c (Set.mem_univ _)
    exact hb
  · rcases h' with ⟨h1, _⟩ | ⟨_, h'⟩
    · exact hne h1.symm
    · obtain ⟨b, _, hb⟩ := h' c (fun a ha => ha.elim)
      exact hb

lemma mem_not (V : ℕ → Set A) (φ : PForm) (r : A) :
    r ∈ (PForm.not φ).den P tt ff V ↔ ¬ (φ.den P tt ff V).Nonempty := by
  constructor
  · rintro h ⟨a, ha⟩
    obtain ⟨b, _, hb⟩ := h a ha
    exact hb
  · intro h a ha
    exact (h ⟨a, ha⟩).elim

lemma mem_dn (V : ℕ → Set A) (i : ℕ) (r : A) :
    r ∈ (PForm.atom i).dn.den P tt ff V ↔ (V i).Nonempty := by
  unfold PForm.dn
  rw [mem_not]
  constructor
  · intro h
    by_contra h2
    exact h ⟨r, (mem_not V _ r).2 h2⟩
  · rintro h ⟨a, ha⟩
    exact (mem_not V _ a).1 ha h

lemma nonempty_iff (h : IsBools P tt ff) (V : ℕ → Set A) (φ : PForm) (hφ : φ.DisjFree) :
    (φ.dn.den P tt ff V).Nonempty ↔ φ.holds (fun i => (V i).Nonempty) := by
  induction φ with
  | atom i => exact ⟨fun ⟨r, hr⟩ => (mem_dn V i r).1 hr, fun h => ⟨tt, (mem_dn V i tt).2 h⟩⟩
  | bot => exact ⟨fun ⟨r, hr⟩ => hr, fun h => h.elim⟩
  | or φ ψ => exact hφ.elim
  | and φ ψ h1 h2 =>
    have h1 := h1 hφ.1
    have h2 := h2 hφ.2
    constructor
    · rintro ⟨w, a, b, _, ha, hb⟩
      exact ⟨h1.1 ⟨a, ha⟩, h2.1 ⟨b, hb⟩⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨a, ha⟩ := h1.2 ha
      obtain ⟨b, hb⟩ := h2.2 hb
      obtain ⟨w, hw⟩ := pair_exists h a b
      exact ⟨w, a, b, hw, ha, hb⟩
  | imp φ ψ h1 h2 =>
    have h1 := h1 hφ.1
    have h2 := h2 hφ.2
    constructor
    · rintro ⟨r, hr⟩ ha
      obtain ⟨a, ha⟩ := h1.2 ha
      obtain ⟨b, _, hb⟩ := hr a ha
      exact h2.1 ⟨b, hb⟩
    · intro H
      by_cases hp : (φ.dn.den P tt ff V).Nonempty
      · obtain ⟨b, hb⟩ := h2.2 (H (h1.1 hp))
        obtain ⟨e, he⟩ := rep_const P b
        exact ⟨e, fun a _ => ⟨b, he a, hb⟩⟩
      · exact ⟨tt, fun a ha => (hp ⟨a, ha⟩).elim⟩

lemma uniform (h : IsBools P tt ff) (φ : PForm) (hφ : φ.DisjFree) :
    ∃ r, ∀ V : ℕ → Set A, (φ.dn.den P tt ff V).Nonempty → r ∈ φ.dn.den P tt ff V := by
  induction φ with
  | atom i => exact ⟨tt, fun V ⟨r, hr⟩ => (mem_dn V i tt).2 ((mem_dn V i r).1 hr)⟩
  | bot => exact ⟨tt, fun V ⟨r, hr⟩ => hr.elim⟩
  | or φ ψ => exact hφ.elim
  | and φ ψ h1 h2 =>
    obtain ⟨a, ha⟩ := h1 hφ.1
    obtain ⟨b, hb⟩ := h2 hφ.2
    obtain ⟨w, hw⟩ := pair_exists h a b
    refine ⟨w, ?_⟩
    rintro V ⟨_, a', b', _, ha', hb'⟩
    exact ⟨a, b, hw, ha V ⟨a', ha'⟩, hb V ⟨b', hb'⟩⟩
  | imp φ ψ h1 h2 =>
    obtain ⟨b, hb⟩ := h2 hφ.2
    obtain ⟨e, he⟩ := rep_const P b
    refine ⟨e, ?_⟩
    rintro V ⟨r, hr⟩ a ha
    obtain ⟨b', _, hb'⟩ := hr a ha
    exact ⟨b, he a, hb V ⟨b', hb'⟩⟩

lemma taut (h : IsBools P tt ff) (φ : PForm) (hφ : φ.DisjFree) :
    Realized P tt ff φ.dn ↔ ∀ v, φ.holds v := by
  constructor
  · rintro ⟨r, hr⟩ v
    have := (nonempty_iff h (fun i => {_a | v i}) φ hφ).1 ⟨r, hr _⟩
    have e : (fun i => ({_a : A | v i}).Nonempty) = v := by
      funext i
      exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨tt, h⟩⟩
    rwa [e] at this
  · intro H
    obtain ⟨r, hr⟩ := uniform h φ hφ
    exact ⟨r, fun V => hr V ((nonempty_iff h V φ hφ).2 (H _))⟩
end

open Nat.Partrec (Code)

def kapp (e x : ℕ) : Part ℕ := (Denumerable.ofNat Code e).eval x

lemma kapp_encode (c : Code) (x : ℕ) : kapp (Encodable.encode c) x = c.eval x := by
  simp [kapp]

lemma kcomp {f : ℕ → ℕ} (hf : Computable f) : ∃ e, ∀ x, kapp e x = Part.some (f x) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf.partrec)
  exact ⟨Encodable.encode c, fun x => by rw [kapp_encode, hc]; rfl⟩

lemma curry2 {f : ℕ → Part ℕ} (hf : Partrec f) : ∃ g : ℕ → ℕ, Computable g ∧
    ∀ x y, kapp (g x) y = f (Nat.pair x y) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf)
  refine ⟨fun x => Encodable.encode (c.curry x), ?_, fun x y => ?_⟩
  · exact (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp
  · rw [kapp_encode, Code.eval_curry, hc]

lemma curry3 {f : ℕ → Part ℕ} (hf : Partrec f) : ∃ t, ∀ x, ∃ tx, kapp t x = Part.some tx ∧
    ∀ y, ∃ txy, kapp tx y = Part.some txy ∧ ∀ z, kapp txy z = f (Nat.pair (Nat.pair x y) z) := by
  obtain ⟨g, hg, h1⟩ := curry2 hf
  obtain ⟨g', hg', h2⟩ := curry2 (f := fun n => Part.some (g n)) hg
  obtain ⟨t, ht⟩ := kcomp hg'
  exact ⟨t, fun x => ⟨_, ht x, fun y => ⟨_, h2 x y, fun z => h1 _ z⟩⟩⟩

lemma kapp_partrec {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Partrec (fun n => kapp (f n) (g n)) :=
  Code.eval_part.comp ((Computable.ofNat Code).comp hf) hg

lemma kapp_partrec₂ : Partrec₂ kapp :=
  Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd

lemma k_ex : ∃ k, ∀ x, ∃ kx, kapp k x = Part.some kx ∧ ∀ y, kapp kx y = Part.some x := by
  obtain ⟨g, hg, h⟩ := curry2 (f := fun n => Part.some n.unpair.1)
    (Computable.fst.comp Computable.unpair)
  obtain ⟨k, hk⟩ := kcomp hg
  exact ⟨k, fun x => ⟨_, hk x, fun y => by rw [h]; simp⟩⟩

lemma s_ex : ∃ s, ∀ x, ∃ sx, kapp s x = Part.some sx ∧ ∀ y, ∃ sxy, kapp sx y = Part.some sxy ∧
    ∀ z, kapp sxy z = (kapp x z).bind fun u => (kapp y z).bind fun v => kapp u v := by
  have hx : Computable fun n : ℕ => n.unpair.1.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
  have hy : Computable fun n : ℕ => n.unpair.1.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
  have hz : Computable fun n : ℕ => n.unpair.2 := Computable.snd.comp Computable.unpair
  obtain ⟨s, hs⟩ := curry3 (f := fun n => (kapp n.unpair.1.unpair.1 n.unpair.2).bind fun u =>
      (kapp n.unpair.1.unpair.2 n.unpair.2).bind fun v => kapp u v)
    (Partrec.bind (kapp_partrec hx hz) (Partrec.bind
      ((kapp_partrec hy hz).comp Computable.fst)
      (kapp_partrec₂.comp (Computable.snd.comp Computable.fst) Computable.snd)))
  refine ⟨s, fun x => ?_⟩
  obtain ⟨sx, h1, h2⟩ := hs x
  refine ⟨sx, h1, fun y => ?_⟩
  obtain ⟨sxy, h3, h4⟩ := h2 y
  exact ⟨sxy, h3, fun z => by rw [h4]; simp⟩

lemma t_ex (tt ff : ℕ) : ∃ t, ∀ x, ∃ tx, kapp t x = Part.some tx ∧ ∀ y, ∃ txy,
    kapp tx y = Part.some txy ∧ ∀ z, kapp txy z = Part.some
      (if (Code.evaln z (Denumerable.ofNat Code x) y).isSome then ff else tt) := by
  have hx : Primrec fun n : ℕ => n.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hy : Primrec fun n : ℕ => n.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hz : Primrec fun n : ℕ => n.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hp : Primrec fun n : ℕ => (Code.evaln n.unpair.2
      (Denumerable.ofNat Code n.unpair.1.unpair.1) n.unpair.1.unpair.2).isSome :=
    Primrec.option_isSome.comp (Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair hz ((Primrec.ofNat Code).comp hx)) hy))
  have hq := (Primrec.cond hp (Primrec.const ff) (Primrec.const tt)).to_comp
  obtain ⟨s, hs⟩ := curry3 hq.partrec
  refine ⟨s, fun x => ?_⟩
  obtain ⟨sx, h1, h2⟩ := hs x
  refine ⟨sx, h1, fun y => ?_⟩
  obtain ⟨sxy, h3, h4⟩ := h2 y
  refine ⟨sxy, h3, fun z => ?_⟩
  rw [h4]
  simp [Bool.cond_eq_ite]

lemma kleene : ∃ P : PCA ℕ,
    (∀ e x, P.app e x = (Denumerable.ofNat Nat.Partrec.Code e).eval x) ∧
      (∀ tt ff, IsBools P tt ff → HasT P tt ff) ∧ ∃ a b, ¬ (P.app a b).Dom := by
  obtain ⟨k, hk⟩ := k_ex
  obtain ⟨s, hs⟩ := s_ex
  refine ⟨⟨kapp, k, s, hk, hs⟩, fun _ _ => rfl, fun tt ff h => ?_, ?_⟩
  · have hne : tt ≠ ff := by
      rintro rfl
      have := Part.some_injective ((h 0 1).1.symm.trans (h 0 1).2)
      omega
    obtain ⟨t, ht⟩ := t_ex tt ff
    have key : ∀ e x z, PCA.app3 ⟨kapp, k, s, hk, hs⟩ t e x z = Part.some
        (if (Code.evaln z (Denumerable.ofNat Code e) x).isSome then ff else tt) := by
      intro e x z
      obtain ⟨te, h1, h2⟩ := ht e
      obtain ⟨tex, h3, h4⟩ := h2 x
      simp only [PCA.app3, PCA.app2, h1, h3, h4, Part.bind_some]
    refine ⟨t, fun e x z => ?_, fun e x => ?_⟩
    · rw [key]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · simp only [key]
      change (Code.eval (Denumerable.ofNat Code e) x).Dom ↔ _
      rw [Part.dom_iff_mem]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨z, hz⟩ := Code.evaln_complete.1 hy
        refine ⟨z, ?_⟩
        rw [if_pos (Option.isSome_iff_exists.2 ⟨y, hz⟩)]
      · rintro ⟨z, hz⟩
        by_cases hs : (Code.evaln z (Denumerable.ofNat Code e) x).isSome
        · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
          exact ⟨y, Code.evaln_sound hy⟩
        · rw [if_neg hs] at hz
          exact (hne (Part.some_injective hz)).elim
  · obtain ⟨c, hc⟩ := Code.exists_code.1 Nat.Partrec.none
    refine ⟨Encodable.encode c, 0, ?_⟩
    change ¬ (kapp _ _).Dom
    rw [kapp_encode, hc]
    exact fun h => h

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_461585.main := by
  exact ⟨fun _ P => ⟨OMA_Helpers.bools_exist P, fun _ _ h =>
    ⟨OMA_Helpers.no_omni h, OMA_Helpers.no_wlem, OMA_Helpers.taut h⟩⟩, OMA_Helpers.kleene⟩
