import OMAStatements.S_mo_237790

namespace OMA.Sol

open OMA.S_mo_237790

private lemma satisfies_syl {T : Form → Prop} (hT : satisfiesLobDerivability T)
    {a b c : Form} (hbc : T (Form.imp b c)) (hab : T (Form.imp a b)) :
    T (Form.imp a c) :=
  hT.2.2.2.1 _ _ (hT.2.2.2.1 _ _ (hT.2.1 a b c) (hT.2.2.2.1 _ _ (hT.1 (Form.imp b c) a) hbc)) hab

private lemma lob_theorem {T : Form → Prop} (hT : satisfiesLobDerivability T)
    (φ ψ : Form)
    (h1 : T (Form.imp φ (Form.imp (Form.box φ) ψ)))
    (h2 : T (Form.imp (Form.imp (Form.box φ) ψ) φ))
    (h3 : T (Form.imp (Form.box ψ) ψ)) :
    T ψ := by
  have s1 : T (Form.box (Form.imp φ (Form.imp (Form.box φ) ψ))) := hT.2.2.2.2.1 _ h1
  have s2 : T (Form.imp (Form.box φ) (Form.box (Form.imp (Form.box φ) ψ))) :=
    hT.2.2.2.1 _ _ (hT.2.2.2.2.2.1 _ _) s1
  have s3 : T (Form.imp (Form.box (Form.imp (Form.box φ) ψ))
      (Form.imp (Form.box (Form.box φ)) (Form.box ψ))) :=
    hT.2.2.2.2.2.1 _ _
  have s4 : T (Form.imp (Form.box φ) (Form.imp (Form.box (Form.box φ)) (Form.box ψ))) :=
    satisfies_syl hT s3 s2
  have s5 : T (Form.imp (Form.box φ) (Form.box (Form.box φ))) := hT.2.2.2.2.2.2 φ
  have s6 : T (Form.imp (Form.box φ) (Form.box ψ)) :=
    hT.2.2.2.1 _ _ (hT.2.2.2.1 _ _ (hT.2.1 (Form.box φ) (Form.box (Form.box φ)) (Form.box ψ)) s4) s5
  have s7 : T (Form.imp (Form.box φ) ψ) := satisfies_syl hT h3 s6
  have s8 : T φ := hT.2.2.2.1 _ _ h2 s7
  have s9 : T (Form.box φ) := hT.2.2.2.2.1 _ s8
  exact hT.2.2.2.1 _ _ s7 s9

private lemma prov_satisfies (ax : Form → Prop)
    (hK : ∀ a b, ax (Form.imp (Form.box (Form.imp a b)) (Form.imp (Form.box a) (Form.box b))))
    (h4 : ∀ a, ax (Form.imp (Form.box a) (Form.box (Form.box a)))) :
    satisfiesLobDerivability (Prov true ax) :=
  ⟨fun _ _ => Prov.pl1,
   fun _ _ _ => Prov.pl2,
   fun _ => Prov.pl3,
   fun _ _ => Prov.mp,
   fun _ => Prov.nec_rule rfl,
   fun a b => Prov.ax_rule (hK a b),
   fun a => Prov.ax_rule (h4 a)⟩

private lemma k4_weakest {T : Form → Prop} (hT : satisfiesLobDerivability T)
    {φ : Form} (hp : Prov true axK4 φ) : T φ := by
  induction hp with
  | ax_rule hax =>
    rcases hax with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · exact hT.2.2.2.2.2.1 a b
    · exact hT.2.2.2.2.2.2 a
  | pl1 => exact hT.1 _ _
  | pl2 => exact hT.2.1 _ _ _
  | pl3 => exact hT.2.2.1 _
  | mp _ _ ih1 ih2 => exact hT.2.2.2.1 _ _ ih1 ih2
  | nec_rule _ _ ih => exact hT.2.2.2.2.1 _ ih

private def kEval {W : Type} (R : W → W → Prop) (v : W → Nat → Prop) : W → Form → Prop
  | _, Form.bot => False
  | w, Form.atom n => v w n
  | w, Form.imp a b => kEval R v w a → kEval R v w b
  | w, Form.box a => ∀ u, R w u → kEval R v u a

private lemma kEval_sound {W : Type} (R : W → W → Prop) (v : W → Nat → Prop)
    {ax : Form → Prop} (hax : ∀ φ, ax φ → ∀ w, kEval R v w φ)
    {nec : Bool} {φ : Form} (hp : Prov nec ax φ) : ∀ w, kEval R v w φ := by
  induction hp with
  | ax_rule h => exact hax _ h
  | pl1 => exact fun _ ha _ => ha
  | pl2 => exact fun _ habc hab ha => habc ha (hab ha)
  | pl3 => exact fun _ h => Classical.byContradiction h
  | mp _ _ ih1 ih2 => exact fun w => ih1 w (ih2 w)
  | nec_rule _ _ ih => exact fun _ u _ => ih u

private lemma kEval_K {W : Type} (R : W → W → Prop) (v : W → Nat → Prop)
    {φ : Form} (h : isAxiomK φ) : ∀ w, kEval R v w φ := by
  rcases h with ⟨a, b, rfl⟩
  exact fun _ h1 h2 u hwu => h1 u hwu (h2 u hwu)

private lemma kEval_4 {W : Type} (R : W → W → Prop) (v : W → Nat → Prop)
    (htrans : ∀ {a b c}, R a b → R b c → R a c)
    {φ : Form} (h : isAxiom4 φ) : ∀ w, kEval R v w φ := by
  rcases h with ⟨a, rfl⟩
  exact fun _ h1 u hwu z huz => h1 z (htrans hwu huz)

private lemma kEval_GL {W : Type} (R : W → W → Prop) (v : W → Nat → Prop)
    (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hwf : WellFounded (fun u w => R w u))
    {φ : Form} (h : isAxiomGL φ) : ∀ w, kEval R v w φ := by
  rcases h with ⟨a, rfl⟩
  intro w hbox u hwu
  induction u using hwf.induction with
  | h u ih =>
    apply hbox u hwu
    intro z huz
    exact ih z huz (htrans hwu huz)

private def possEval (v : Bool → Nat → Prop) : Bool → Form → Prop
  | _, Form.bot => False
  | w, Form.atom n => v w n
  | w, Form.imp a b => possEval v w a → possEval v w b
  | _, Form.box a => ∃ u : Bool, possEval v u a

private lemma possEval_sound (v : Bool → Nat → Prop)
    {φ : Form} (hp : Prov true isAxiom4 φ) : ∀ w, possEval v w φ := by
  induction hp with
  | ax_rule h =>
    rcases h with ⟨a, rfl⟩
    exact fun _ ⟨u, hu⟩ => ⟨true, u, hu⟩
  | pl1 => exact fun _ ha _ => ha
  | pl2 => exact fun _ habc hab ha => habc ha (hab ha)
  | pl3 => exact fun _ h => Classical.byContradiction h
  | mp _ _ ih1 ih2 => exact fun w => ih1 w (ih2 w)
  | nec_rule _ _ ih => exact fun _ => ⟨true, ih true⟩

private def noNecEval : Form → Prop
  | Form.bot => False
  | Form.atom _ => False
  | Form.imp a b => noNecEval a → noNecEval b
  | Form.box _ => False

private lemma noNecEval_sound {φ : Form} (hp : Prov false axK4 φ) : noNecEval φ := by
  induction hp with
  | ax_rule h =>
    rcases h with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · exact fun h _ => h
    · exact id
  | pl1 => exact fun ha _ => ha
  | pl2 => exact fun habc hab ha => habc ha (hab ha)
  | pl3 => exact Classical.byContradiction
  | mp _ _ ih1 ih2 => exact ih1 ih2
  | nec_rule hnec _ => exact False.elim (Bool.false_ne_true hnec)

private lemma prov_mono {nec : Bool} {ax₁ ax₂ : Form → Prop}
    (hsub : ∀ φ, ax₁ φ → ax₂ φ) {φ : Form} (hp : Prov nec ax₁ φ) : Prov nec ax₂ φ := by
  induction hp with
  | ax_rule h => exact Prov.ax_rule (hsub _ h)
  | pl1 => exact Prov.pl1
  | pl2 => exact Prov.pl2
  | pl3 => exact Prov.pl3
  | mp _ _ ih1 ih2 => exact Prov.mp ih1 ih2
  | nec_rule hnec _ ih => exact Prov.nec_rule hnec ih

private lemma prov_gln_step (n : Nat) {φ : Form}
    (hp : Prov true (axGLn (n + 1)) φ) : Prov true (axGLn n) φ := by
  induction hp with
  | ax_rule h =>
    rcases h with hgl | rfl
    · exact Prov.ax_rule (Or.inl hgl)
    · exact Prov.nec_rule rfl (Prov.ax_rule (Or.inr rfl))
  | pl1 => exact Prov.pl1
  | pl2 => exact Prov.pl2
  | pl3 => exact Prov.pl3
  | mp _ _ ih1 ih2 => exact Prov.mp ih1 ih2
  | nec_rule hnec _ ih => exact Prov.nec_rule hnec ih

private lemma prov_exfalso {nec : Bool} {ax : Form → Prop} {φ : Form}
    (hbot : Prov nec ax Form.bot) : Prov nec ax φ :=
  Prov.mp Prov.pl3 (Prov.mp Prov.pl1 hbot)

private lemma kEval_fin_boxIter (n k : Nat) (i : Fin (n + 1)) :
    kEval (fun a b : Fin (n + 1) => a.val < b.val) (fun _ _ => False) i (boxIter k Form.bot) ↔
      n + 1 ≤ i.val + k := by
  induction k generalizing i with
  | zero =>
    simp [boxIter, kEval]
  | succ k ih =>
    simp only [boxIter, kEval]
    constructor
    · intro h
      by_cases hi : i.val = n
      · omega
      · have hj : i.val + 1 < n + 1 := by have := i.isLt; omega
        have := (ih ⟨i.val + 1, hj⟩).mp (h ⟨i.val + 1, hj⟩ (by simp))
        simp at this
        omega
    · intro h u hu
      apply (ih u).mpr
      omega

private lemma gln_not_boxIter (n : Nat) : ¬ Prov true (axGLn (n + 1)) (boxIter n Form.bot) := by
  intro hp
  let R : Fin (n + 1) → Fin (n + 1) → Prop := fun a b => a.val < b.val
  let v : Fin (n + 1) → Nat → Prop := fun _ _ => False
  have htrans : ∀ {a b c : Fin (n + 1)}, R a b → R b c → R a c :=
    fun hab hbc => Nat.lt_trans hab hbc
  have hwf : WellFounded (fun u w : Fin (n + 1) => R w u) :=
    Subrelation.wf (r := InvImage (· < ·) (fun w : Fin (n + 1) => n - w.val))
      (fun {u w} h => by dsimp [InvImage, R] at *; have := u.isLt; omega)
      (InvImage.wf _ Nat.lt_wfRel.wf)
  have hsound : ∀ w, kEval R v w (boxIter n Form.bot) := by
    apply kEval_sound R v _ hp
    intro φ hφ w
    rcases hφ with (hK | h4 | hGL) | rfl
    · exact kEval_K R v hK w
    · exact kEval_4 R v htrans h4 w
    · exact kEval_GL R v htrans hwf hGL w
    · exact (kEval_fin_boxIter n (n + 1) w).mpr (by omega)
  have h0 := (kEval_fin_boxIter n n ⟨0, Nat.zero_lt_succ n⟩).mp (hsound ⟨0, Nat.zero_lt_succ n⟩)
  simp at h0
  exact Nat.not_succ_le_self n h0

end OMA.Sol

theorem OMA.solution : type_of% @OMA.S_mo_237790.main := by
  open OMA.S_mo_237790 OMA.Sol in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun T hT => lob_theorem hT
  · exact fun T hT γ h1 h2 h3 => lob_theorem hT γ Form.bot h1 h2 h3
  · refine ⟨prov_satisfies axK4 (fun a b => Or.inl ⟨a, b, rfl⟩) (fun a => Or.inr ⟨a, rfl⟩), ?_⟩
    exact fun T hT φ hp => k4_weakest hT hp
  · intro hp
    let R : Fin 3 → Fin 3 → Prop := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)
    let v : Fin 3 → Nat → Prop := fun w _ => w = 1
    have hsound := kEval_sound R v (fun _ => kEval_K R v) hp 0
    have hbox0 : kEval R v 0 (Form.box (Form.atom 0)) := by
      intro u hu
      rcases hu with ⟨_, rfl⟩ | ⟨h1, _⟩
      · rfl
      · cases h1
    have hbad : ¬ kEval R v 2 (Form.atom 0) := by
      change (2 : Fin 3) ≠ 1
      decide
    exact hbad (hsound hbox0 1 (Or.inl ⟨rfl, rfl⟩) 2 (Or.inr ⟨rfl, rfl⟩))
  · intro hp
    let v : Bool → Nat → Prop := fun w n => w = false ∧ n = 0
    have hsound := possEval_sound v hp true
    have h1 : possEval v true (Form.box (Form.imp (Form.atom 0) (Form.atom 1))) :=
      ⟨true, fun h => False.elim (Bool.false_ne_true h.1.symm)⟩
    have h2 : possEval v true (Form.box (Form.atom 0)) := ⟨false, rfl, rfl⟩
    rcases hsound h1 h2 with ⟨u, _, h10⟩
    exact Nat.one_ne_zero h10
  · intro hp
    exact noNecEval_sound hp
  · intro hp
    let R : Unit → Unit → Prop := fun _ _ => True
    let v : Unit → Nat → Prop := fun _ _ => False
    have hsound := kEval_sound R v (fun _ h => h.elim (kEval_K R v) (kEval_4 R v (fun _ _ => trivial))) hp ()
    exact hsound (fun _ _ h => h () trivial) () trivial
  · intro hp
    let R : Unit → Unit → Prop := fun _ _ => True
    let v : Unit → Nat → Prop := fun _ _ => False
    have hsound := kEval_sound R v (fun _ h => h.elim (kEval_K R v) (kEval_4 R v (fun _ _ => trivial))) hp ()
    exact hsound (fun h => h () trivial)
  · refine ⟨prov_satisfies axGL (fun a b => Or.inl ⟨a, b, rfl⟩) (fun a => Or.inr (Or.inl ⟨a, rfl⟩)), ?_, ?_⟩
    · intro hbot
      exact gln_not_boxIter 0 (prov_mono (fun _ h => Or.inl h) hbot)
    · intro n
      refine ⟨prov_satisfies (axGLn (n + 1)) (fun a b => Or.inl (Or.inl ⟨a, b, rfl⟩))
          (fun a => Or.inl (Or.inr (Or.inl ⟨a, rfl⟩))), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hbot
        exact gln_not_boxIter n (prov_exfalso hbot)
      · exact fun φ hp => prov_mono (fun _ h => Or.inl h) hp
      · exact fun φ hp => prov_gln_step n hp
      · exact Prov.ax_rule (Or.inr rfl)
      · exact gln_not_boxIter n
      · intro hp
        exact gln_not_boxIter n (prov_mono (fun _ h => Or.inl h) hp)
