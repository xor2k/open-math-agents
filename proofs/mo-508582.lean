import OMAStatements.S_mo_508582

open OMA.S_mo_508582

namespace OMA.P508582

open Nat.Partrec (Code)
open Encodable Denumerable

/-- a recursively enumerable predicate is the domain of a program -/
theorem re_code {α : Type} [Primcodable α] {p : α → Prop} (h : REPred p) :
    ∃ e : Code, ∀ a, p a ↔ (e.eval (encode a)).Dom := by
  obtain ⟨e, he⟩ := Code.exists_code.1 h
  refine ⟨e, fun a => ?_⟩
  rw [he]
  simp only [encodek, Part.coe_some, Part.bind_some, Part.map_Dom]
  exact ⟨fun h1 => ⟨h1, trivial⟩, fun h1 => h1.1⟩

/-- halting is halting after some number of steps -/
theorem dom_iff (e : Code) (n : ℕ) : (e.eval n).Dom ↔ ∃ s, (Code.evaln s e n).isSome := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 hx
    exact ⟨k, Option.isSome_iff_exists.2 ⟨x, hk⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨x, Code.evaln_complete.2 ⟨s, hx⟩⟩

/-- an unbounded search with a primitive recursive test -/
theorem re_search {α : Type} [Primcodable α] {b : α → ℕ → Bool} (hb : Primrec₂ b) : REPred fun a => ∃ n, b a n = true := by
  have h1 : Partrec₂ (fun (a : α) (n : ℕ) => (Part.some (b a n) : Part Bool)) := hb.to_comp.partrec₂
  refine (Partrec.rfind h1).dom_re.of_eq (fun a => ?_)
  refine Nat.rfind_dom.trans ?_
  constructor
  · rintro ⟨n, hn, -⟩
    exact ⟨n, (Part.mem_some_iff.1 hn).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Part.mem_some_iff.2 hn.symm, fun _ => trivial⟩

/-! ### The computable construction -/

/-- the universal step of the construction -/
def T (z : ℕ) : Part ℕ :=
  Code.eval (ofNat Code z.unpair.2.unpair.1)
    (encode (Code.curry (Code.curry (ofNat Code z.unpair.1) z.unpair.1) z.unpair.2.unpair.1))

theorem T_part : Partrec T := by
  have h1 : Primrec fun z : ℕ => z.unpair.1 := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec fun z : ℕ => z.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have h3 : Primrec fun z : ℕ => ofNat Code z.unpair.2.unpair.1 := (Primrec.ofNat Code).comp h2
  have h4 : Primrec fun z : ℕ => ofNat Code z.unpair.1 := (Primrec.ofNat Code).comp h1
  have h5 : Primrec fun z : ℕ =>
      encode (Code.curry (Code.curry (ofNat Code z.unpair.1) z.unpair.1) z.unpair.2.unpair.1) :=
    Primrec.encode.comp (Code.primrec₂_curry.comp (Code.primrec₂_curry.comp h4 h1) h2)
  exact Code.eval_part.comp h3.to_comp h5.to_comp

theorem construction : ∃ f : Code → Code, Computable f ∧
    ∀ e : Code, Halts (f e) ↔ (e.eval (encode (f e))).Dom := by
  obtain ⟨Q, hQ⟩ := Code.exists_code.1 (Partrec.nat_iff.1 T_part)
  refine ⟨fun e => Code.curry (Code.curry Q (encode Q)) (encode e), ?_, fun e => ?_⟩
  · exact (Code.primrec₂_curry.comp (Primrec.const _) Primrec.encode).to_comp
  · unfold Halts
    rw [Code.eval_curry, Code.eval_curry, hQ]
    simp only [T, Nat.unpair_pair, ofNat_encode]

/-! ### Consequences -/

theorem single {N : Set Code} (hN : REPred fun c => c ∈ N) (h : ∀ c ∈ N, ¬ Halts c) : ∃ c, ¬ Halts c ∧ c ∉ N := by
  obtain ⟨f, -, hf⟩ := construction
  obtain ⟨e, he⟩ := re_code hN
  have h1 : Halts (f e) ↔ f e ∈ N := (hf e).trans (he (f e)).symm
  have h2 : f e ∉ N := fun h3 => h _ h3 (h1.2 h3)
  exact ⟨f e, fun h3 => h2 (h1.1 h3), h2⟩

theorem sequence {N : ℕ → Set Code} (hN : REPred fun p : ℕ × Code => p.2 ∈ N p.1) (h : ∀ i, ∀ c ∈ N i, ¬ Halts c) :
    ∃ c, ¬ Halts c ∧ ∀ i, c ∉ N i := by
  obtain ⟨e, he⟩ := re_code hN
  let b : Code → ℕ → Bool := fun c t => (Code.evaln t.unpair.2 e (encode (t.unpair.1, c))).isSome
  have hb : Primrec₂ b := by
    have h1 : Primrec fun p : Code × ℕ => p.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have h2 : Primrec fun p : Code × ℕ => p.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have h3 : Primrec fun p : Code × ℕ => encode (p.2.unpair.1, p.1) := Primrec.encode.comp (h2.pair Primrec.fst)
    exact Primrec.option_isSome.comp (Code.primrec_evaln.comp ((h1.pair (Primrec.const e)).pair h3))
  have key : ∀ c, (∃ t, b c t = true) ↔ ∃ i, c ∈ N i := by
    intro c
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.unpair.1, (he (t.unpair.1, c)).2 ((dom_iff _ _).2 ⟨_, ht⟩)⟩
    · rintro ⟨i, hi⟩
      obtain ⟨s, hs⟩ := (dom_iff _ _).1 ((he (i, c)).1 hi)
      refine ⟨Nat.pair i s, ?_⟩
      simp only [b, Nat.unpair_pair]
      exact hs
  have hU : REPred fun c => c ∈ {c | ∃ i, c ∈ N i} := (re_search hb).of_eq key
  obtain ⟨c, h1, h2⟩ := single hU (fun c hc => by
    obtain ⟨i, hi⟩ := hc
    exact h i c hi)
  exact ⟨c, h1, fun i hi => h2 ⟨i, hi⟩⟩

theorem time_spec {c : Code} (h : Halts c) : (Code.evaln (time c) c 0).isSome := by
  have h1 : {k | (Code.evaln k c 0).isSome}.Nonempty := (dom_iff c 0).1 h
  exact Nat.sInf_mem h1

theorem time_le {c : Code} {n : ℕ} (h : encode c ≤ n) : time c ≤ BB n := by
  have h1 := Finset.le_sup (f := fun i => time (ofNat Code i)) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  simp only [ofNat_encode] at h1
  exact h1

theorem halts_iff {c : Code} {n k : ℕ} (h : encode c ≤ n) (hk : BB n ≤ k) : Halts c ↔ (Code.evaln k c 0).isSome := by
  constructor
  · intro h1
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (time_spec h1)
    exact Option.isSome_iff_exists.2 ⟨x, Code.evaln_mono ((time_le h).trans hk) hx⟩
  · intro h1
    exact (dom_iff c 0).2 ⟨k, h1⟩

theorem beaver {B : Set (ℕ × ℕ)} (hB : REPred fun p => p ∈ B) (h : ∀ p ∈ B, BB p.1 ≤ p.2) :
    ∃ u, ∀ n, u ≤ n → ∀ k, (n, k) ∉ B := by
  by_contra hne
  push Not at hne
  obtain ⟨e, he⟩ := re_code hB
  let b : Code → ℕ → Bool := fun c t =>
    (decide (encode c ≤ t.unpair.1.unpair.1) && !(Code.evaln t.unpair.1.unpair.2 c 0).isSome) &&
      (Code.evaln t.unpair.2 e (encode (t.unpair.1.unpair.1, t.unpair.1.unpair.2))).isSome
  have hb : Primrec₂ b := by
    have h0 : Primrec fun p : Code × ℕ => p.2.unpair.1.unpair := Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have h1 : Primrec fun p : Code × ℕ => p.2.unpair.1.unpair.1 := Primrec.fst.comp h0
    have h2 : Primrec fun p : Code × ℕ => p.2.unpair.1.unpair.2 := Primrec.snd.comp h0
    have h3 : Primrec fun p : Code × ℕ => p.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have h4 : Primrec fun p : Code × ℕ => decide (encode p.1 ≤ p.2.unpair.1.unpair.1) :=
      (Primrec.nat_le.comp (Primrec.encode.comp Primrec.fst) h1).decide
    have h5 : Primrec fun p : Code × ℕ => !(Code.evaln p.2.unpair.1.unpair.2 p.1 0).isSome :=
      Primrec.not.comp (Primrec.option_isSome.comp
        (Code.primrec_evaln.comp ((h2.pair Primrec.fst).pair (Primrec.const 0))))
    have h6 : Primrec fun p : Code × ℕ =>
        (Code.evaln p.2.unpair.2 e (encode (p.2.unpair.1.unpair.1, p.2.unpair.1.unpair.2))).isSome :=
      Primrec.option_isSome.comp
        (Code.primrec_evaln.comp ((h3.pair (Primrec.const e)).pair (Primrec.encode.comp (h1.pair h2))))
    exact Primrec.and.comp (Primrec.and.comp h4 h5) h6
  have key : ∀ c, (∃ t, b c t = true) ↔ ¬ Halts c := by
    intro c
    constructor
    · rintro ⟨t, ht⟩
      simp only [b, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht
      obtain ⟨⟨h1, h2⟩, h3⟩ := ht
      have h4 := (he (t.unpair.1.unpair.1, t.unpair.1.unpair.2)).2 ((dom_iff _ _).2 ⟨_, h3⟩)
      rw [halts_iff h1 (h _ h4), h2]
      exact Bool.false_ne_true
    · intro h1
      obtain ⟨n, hn, k, hk⟩ := hne (encode c)
      obtain ⟨s, hs⟩ := (dom_iff _ _).1 ((he (n, k)).1 hk)
      rw [halts_iff hn (h _ hk), Bool.not_eq_true] at h1
      refine ⟨Nat.pair (Nat.pair n k) s, ?_⟩
      simp only [b, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      exact ⟨⟨hn, h1⟩, hs⟩
  exact ComputablePred.halting_problem_not_re 0 ((re_search hb).of_eq key)

end OMA.P508582

theorem OMA.solution : type_of% @OMA.S_mo_508582.main := by
  refine ⟨OMA.P508582.construction, ?_, fun N hN h => OMA.P508582.sequence hN h, fun B hB h => OMA.P508582.beaver hB h⟩
  intro N H hN hH hc
  exact OMA.P508582.single hN (fun c h1 h2 => hc c ⟨h1, hH c h2⟩)
