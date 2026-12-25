import OMAStatements.S_mo_426448

/-!
# Iterating the supremum of stabilization times of ordinal Turing machines

Source: https://mathoverflow.net/questions/426448
Credit: @Kay0k1
-/

namespace Mo426448

open OMA.S_mo_426448 Order

instance : Finite Move := by
  refine Finite.of_injective (β := Fin 3)
    (fun m => match m with | .left => 0 | .stay => 1 | .right => 2) ?_
  intro a b h
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

instance : Countable Machine := by
  unfold Machine
  infer_instance

/-- One state, the output head stays on cell zero and copies the oracle symbol, the oracle head
walks to the right. -/
def W : Machine := ⟨0, fun p => (0, p.2.2.2, false, .stay, .stay, .right)⟩

variable (O : Set Ordinal.{0})

lemma run_zero (M : Machine) : run M O 0 = start M.1 := by
  unfold run
  rw [Ordinal.limitRecOn_zero]

lemma run_succ (M : Machine) (t : Ordinal.{0}) : run M O (t + 1) = next M O (run M O t) := by
  unfold run
  rw [Ordinal.limitRecOn_add_one]

lemma run_limit (M : Machine) (t : Ordinal.{0}) (ht : IsSuccLimit t) : run M O t =
    ⟨limState t fun r _ => (run M O r).state,
      fun x => limBit t fun r _ => (run M O r).out x,
      fun x => limBit t fun r _ => (run M O r).work x,
      limHead t (fun r _ => (run M O r).state) fun r _ => (run M O r).headOut,
      limHead t (fun r _ => (run M O r).state) fun r _ => (run M O r).headWork,
      limHead t (fun r _ => (run M O r).state) fun r _ => (run M O r).headOracle⟩ := by
  conv_lhs => unfold run
  rw [Ordinal.limitRecOn_limit _ _ _ _ ht]
  rfl

lemma W_state (c c' : Fin (W.1 + 1)) : c = c' := Subsingleton.elim (α := Fin 1) c c'

lemma limHead_W (t : Ordinal.{0}) (f : ∀ r < t, Fin (W.1 + 1)) (g : Ordinal.{0} → Ordinal.{0})
    (hg : Monotone g) : limHead t f (fun r _ => g r) = ⨆ s : Set.Iio t, g s.1 := by
  unfold limHead
  congr 1
  funext s
  apply le_antisymm
  · exact csInf_le' ⟨s.1, s.2, le_rfl, W_state _ _, rfl⟩
  · refine le_csInf ⟨_, s.1, s.2, le_rfl, W_state _ _, rfl⟩ ?_
    rintro x ⟨r, h, h1, -, rfl⟩
    exact hg h1

lemma W_headOracle (t : Ordinal.{0}) : (run W O t).headOracle = t := by
  induction t using Ordinal.limitRecOn with
  | zero => rw [run_zero]; rfl
  | add_one t ih =>
    rw [run_succ]
    change (run W O t).headOracle + 1 = t + 1
    rw [ih]
  | limit t ht ih =>
    rw [run_limit O W t ht]
    change limHead t _ _ = t
    have h : limHead t (fun r _ => (run W O r).state) (fun r _ => (run W O r).headOracle)
        = limHead t (fun r _ => (run W O r).state) (fun r _ => id r) := by
      unfold limHead
      congr 1
      funext s
      congr 1
      ext x
      constructor
      · rintro ⟨r, h, h1, h2, h3⟩
        exact ⟨r, h, h1, h2, h3.trans (ih r h)⟩
      · rintro ⟨r, h, h1, h2, h3⟩
        exact ⟨r, h, h1, h2, h3.trans (ih r h).symm⟩
    rw [h, limHead_W t _ id monotone_id]
    exact ht.iSup_Iio

lemma W_headOut (t : Ordinal.{0}) : (run W O t).headOut = 0 := by
  induction t using Ordinal.limitRecOn with
  | zero => rw [run_zero]; rfl
  | add_one t ih =>
    rw [run_succ]
    exact ih
  | limit t ht ih =>
    rw [run_limit O W t ht]
    change limHead t _ _ = 0
    unfold limHead
    refine le_antisymm (Ordinal.iSup_le fun s => ?_) zero_le
    exact csInf_le' ⟨s.1, s.2, le_rfl, W_state _ _, (ih s.1 s.2).symm⟩

lemma W_out_succ (t : Ordinal.{0}) :
    (run W O (t + 1)).out = Function.update (run W O t).out 0
      (@decide (t ∈ O) (Classical.propDecidable _)) := by
  rw [run_succ]
  change Function.update (run W O t).out (run W O t).headOut
    (@decide ((run W O t).headOracle ∈ O) (Classical.propDecidable _)) = _
  rw [W_headOut, W_headOracle]

lemma W_out_ne (t x : Ordinal.{0}) (hx : x ≠ 0) : (run W O t).out x = false := by
  induction t using Ordinal.limitRecOn with
  | zero => rw [run_zero]; rfl
  | add_one t ih => rw [W_out_succ, Function.update_of_ne hx, ih]
  | limit t ht ih =>
    rw [run_limit O W t ht]
    change limBit t _ = false
    unfold limBit
    rw [decide_eq_false_iff_not]
    rintro ⟨s, hs, h⟩
    exact absurd ((ih s hs).symm.trans (h s hs le_rfl)) (by decide)

lemma W_out_mem (t : Ordinal.{0}) (h : t ∈ O) : (run W O (t + 1)).out 0 = true := by
  rw [W_out_succ, Function.update_self]
  exact @decide_eq_true _ (Classical.propDecidable _) h

lemma W_out_not_mem (t : Ordinal.{0}) (h : t ∉ O) : (run W O (t + 1)).out 0 = false := by
  rw [W_out_succ, Function.update_self]
  exact @decide_eq_false _ (Classical.propDecidable _) h

lemma W_out_late (b : Ordinal.{0}) (hb : ∀ x ∈ O, x < b) (t : Ordinal.{0}) (ht : b + 1 ≤ t) :
    (run W O t).out 0 = false := by
  induction t using Ordinal.limitRecOn with
  | zero => rw [run_zero]; rfl
  | add_one t _ =>
    refine W_out_not_mem O t fun h => ?_
    have h1 : b < t + 1 := lt_of_lt_of_le (Order.lt_add_one_iff.2 le_rfl) ht
    exact absurd (hb t h) (not_lt.2 (Order.lt_add_one_iff.1 h1))
  | limit t hl ih =>
    rw [run_limit O W t hl]
    change limBit t _ = false
    unfold limBit
    rw [decide_eq_false_iff_not]
    rintro ⟨s, hs, h⟩
    have h0 : b < t := lt_of_lt_of_le (Order.lt_add_one_iff.2 le_rfl) ht
    have h1 : b + 1 < t := by
      have := hl.succ_lt h0
      rwa [← Ordinal.add_one_eq_succ] at this
    have h2 := h (max s (b + 1)) (max_lt hs h1) (le_max_left _ _)
    exact absurd ((ih _ (max_lt hs h1) (le_max_right _ _)).symm.trans h2) (by decide)

lemma lt_supStab (hO : BddAbove O) (x : Ordinal.{0}) (hx : x ∈ O) : x < supStab O := by
  obtain ⟨b0, hb0⟩ := hO
  have hb : ∀ y ∈ O, y < b0 + 1 := fun y hy => Order.lt_add_one_iff.2 (hb0 hy)
  have hs : ∃ a, Stable W O a := by
    refine ⟨b0 + 1 + 1, fun c hc m => ?_⟩
    by_cases hm : ((m : ℕ) : Ordinal.{0}) = 0
    · rw [hm, W_out_late O _ hb c hc, W_out_late O _ hb _ le_rfl]
    · rw [W_out_ne O _ _ hm, W_out_ne O _ _ hm]
  have h1 : x < stabTime W O := by
    unfold stabTime
    rw [if_pos hs]
    have h2 : Stable W O (sInf {a | Stable W O a}) := csInf_mem (s := {a | Stable W O a}) hs
    by_contra hn
    rw [not_lt] at hn
    have h3 : sInf {a | Stable W O a} ≤ x + 1 :=
      ((Order.lt_add_one_iff.2 le_rfl).le.trans hn).trans (Order.lt_add_one_iff.2 le_rfl).le
    have h4 := h2 _ h3 0
    have h5 := h2 (max (sInf {a | Stable W O a}) (b0 + 1 + 1)) (le_max_left _ _) 0
    rw [Nat.cast_zero, W_out_mem O x hx] at h4
    rw [Nat.cast_zero, W_out_late O _ hb _ (le_max_right _ _), ← h4] at h5
    exact absurd h5 (by decide)
  exact h1.trans_le (Ordinal.le_iSup (fun M : Machine => stabTime M O) W)

/-- The recursion has a solution. -/
noncomputable def sig : Ordinal.{0} → Ordinal.{0} :=
  WellFounded.fix (r := fun a b : Ordinal.{0} => a < b) Ordinal.lt_wf
    fun b f => supStab {x | ∃ c, ∃ h : c < b, x = f c h}

lemma sig_spec : IsSigma sig := by
  intro b
  unfold sig
  rw [WellFounded.fix_eq]
  congr 1
  ext x
  constructor
  · rintro ⟨c, h, rfl⟩
    exact ⟨c, h, rfl⟩
  · rintro ⟨c, h, rfl⟩
    exact ⟨c, h, rfl⟩

lemma sig_unique (σ τ : Ordinal.{0} → Ordinal.{0}) (h1 : IsSigma σ) (h2 : IsSigma τ) : σ = τ := by
  funext b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    rw [h1 b, h2 b]
    congr 1
    exact Set.image_congr fun c hc => ih c hc

lemma strictMono (σ : Ordinal.{0} → Ordinal.{0}) (h : IsSigma σ) : StrictMono σ := by
  intro a b hab
  rw [h b]
  exact lt_supStab _ Ordinal.bddAbove_of_small _ ⟨a, hab, rfl⟩

lemma codes_unique (x : ℕ → Bool) (a b : Ordinal.{0}) (ha : Codes x a) (hb : Codes x b) :
    a = b := by
  obtain ⟨g, hg⟩ := ha
  obtain ⟨k, hk⟩ := hb
  let e : Set.Iio a ≃o Set.Iio b :=
    { toEquiv := g.symm.trans k
      map_rel_iff' := by
        intro u v
        have h1 := hg (g.symm u) (g.symm v)
        rw [g.apply_symm_apply, g.apply_symm_apply] at h1
        exact (hk _ _).symm.trans h1 }
  have h1 := e.toRelIsoLT.ordinalType_congr
  rw [Ordinal.type_lt_Iio, Ordinal.type_lt_Iio] at h1
  exact Ordinal.lift_inj.1 h1

lemma tau_lt : sSup {a | a < Ordinal.omega 1 ∧ EventuallyWritable O a} < Ordinal.omega 1 := by
  have hc : {a | a < Ordinal.omega 1 ∧ EventuallyWritable O a}.Countable := by
    have : ∀ a : {a | a < Ordinal.omega 1 ∧ EventuallyWritable O a}, ∃ M : Machine,
        ∃ b, Stable M O b ∧ Codes (fun m => (run M O b).out m) a.1 := fun a => a.2.2
    choose M hM using this
    refine Function.Injective.countable (f := M) fun a a' h => ?_
    obtain ⟨b, h1, h2⟩ := hM a
    obtain ⟨b', h1', h2'⟩ := hM a'
    rw [← h] at h1' h2'
    have e1 := funext fun m : ℕ => h1 (max b b') (le_max_left _ _) m
    have e2 := funext fun m : ℕ => h1' (max b b') (le_max_right _ _) m
    rw [← e1] at h2
    rw [← e2] at h2'
    exact Subtype.ext (codes_unique _ _ _ h2 h2')
  haveI := hc.to_subtype
  rw [sSup_eq_iSup']
  exact Ordinal.iSup_lt_omega_one fun a => a.2.1

end Mo426448

open OMA.S_mo_426448 Mo426448 in
theorem OMA.solution : type_of% @OMA.S_mo_426448.main := by
  refine ⟨⟨sig, sig_spec, fun τ h => sig_unique _ _ h sig_spec⟩, lt_supStab, fun σ h => ?_⟩
  refine ⟨strictMono σ h, ?_, tau_lt _⟩
  rintro ⟨b, hb⟩
  have h1 := (strictMono σ h).le_apply (x := b + 1)
  have h2 : σ (b + 1) ≤ b := hb ⟨_, rfl⟩
  exact absurd (h1.trans h2) (not_le.2 (Order.lt_add_one_iff.2 le_rfl))
