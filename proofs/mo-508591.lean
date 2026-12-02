import OMAStatements.S_mo_508591

open Nat.Partrec Computable

theorem OMA.solution : type_of% @OMA.S_mo_508591.main := by
  intro h hh hext
  obtain ⟨ch, hch⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hh)
  let step : Code → ℕ → ℕ → Option ℕ := fun c x k =>
    Code.evaln k (Denumerable.ofNat Code x.unpair.1) 0 <|>
      (Code.evaln k ch (Encodable.encode (Code.curry c x.unpair.1))).map (· + 1)
  have hstep : Computable₂ (fun p : Code × ℕ => step p.1 p.2) := by
    refine Primrec.to_comp ?_
    have he : Primrec (fun p : (Code × ℕ) × ℕ => p.1.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
    have h1 : Primrec (fun p : (Code × ℕ) × ℕ =>
        Code.evaln p.2 (Denumerable.ofNat Code p.1.2.unpair.1) 0) :=
      Code.primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.ofNat Code |>.comp he)).pair (Primrec.const 0))
    have hse : Primrec (fun p : (Code × ℕ) × ℕ =>
        Encodable.encode (Code.curry p.1.1 p.1.2.unpair.1)) :=
      Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.fst.comp Primrec.fst) he)
    have h2 : Primrec (fun p : (Code × ℕ) × ℕ =>
        (Code.evaln p.2 ch (Encodable.encode (Code.curry p.1.1 p.1.2.unpair.1))).map (· + 1)) :=
      Primrec.option_map
        (Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const ch)).pair hse))
        (Primrec.succ.comp Primrec.snd)
    exact Primrec.option_orElse.comp h1 h2
  have hf : Partrec₂ (fun c x => Nat.rfindOpt (step c x)) :=
    Partrec.rfindOpt hstep
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hf
  refine ⟨fun e => Encodable.encode (Code.curry c e), ?_, fun e => ?_⟩
  · exact (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp
  · set se := Encodable.encode (Code.curry c e)
    have heval : OMA.S_mo_508591.evalZero se = Nat.rfindOpt (step c (Nat.pair e 0)) := by
      simp only [OMA.S_mo_508591.evalZero, se, Denumerable.ofNat_encode, Code.eval_curry, hc]
    have hsub : ∀ u, u ∈ OMA.S_mo_508591.evalZero se → u ∈ OMA.S_mo_508591.evalZero e := by
      intro u hu
      have hu' : u ∈ Nat.rfindOpt (step c (Nat.pair e 0)) := heval ▸ hu
      obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hu'
      rw [Option.mem_def, Option.orElse_eq_some, ← Option.mem_def, ← Option.mem_def] at hk
      rcases hk with hk1 | ⟨_, hk2⟩
      · simp only [Nat.unpair_pair] at hk1
        exact Code.evaln_sound hk1
      · simp only [Nat.unpair_pair, Option.mem_map] at hk2
        obtain ⟨w, hw, rfl⟩ := hk2
        have hw' : w ∈ h se := by rw [← hch]; exact Code.evaln_sound hw
        have hu'' : w + 1 ∈ h se := hext se (w + 1) hu
        have := Part.mem_unique hw' hu''
        omega
    ext u
    constructor
    · intro hu
      have hdom : (OMA.S_mo_508591.evalZero se).Dom := by
        rw [heval, Nat.rfindOpt_dom]
        rw [← hch] at hu
        obtain ⟨k, hk⟩ := Code.evaln_complete.1 hu
        cases h0 : Code.evaln k (Denumerable.ofNat Code e) 0 with
        | some v =>
          exact ⟨k, v, by simp [step, h0]⟩
        | none =>
          exact ⟨k, u + 1, by simp [step, h0, Option.mem_def.1 hk]⟩
      have hv := Part.get_mem hdom
      have hve := hsub _ hv
      have hvh := hext se _ hv
      rwa [Part.mem_unique hu hvh]
    · intro hu
      have hdom : (OMA.S_mo_508591.evalZero se).Dom := by
        rw [heval, Nat.rfindOpt_dom]
        obtain ⟨k, hk⟩ := Code.evaln_complete.1 hu
        exact ⟨k, u, by simp [step, Option.mem_def.1 hk]⟩
      have hv := Part.get_mem hdom
      have hve := hsub _ hv
      rw [Part.mem_unique hu hve]
      exact hext se _ hv
