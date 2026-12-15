import OMAStatements.S_mo_277680

open OMA.S_mo_277680

namespace SpectrumProof

private theorem pointPrime (K : TTCategory) (X : Type) (σ : SupportDatum K X) (x : X) :
    IsPrimeIdeal K (balmerPrime K σ x) ∧
    (∀ a, balmerClosed K a (balmerPrime K σ x) ↔ σ.supp a x = true) := by
  unfold balmerClosed balmerPrime
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨σ.supp_zero x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hr hb
      exact Bool.eq_false_iff.mpr fun ha =>
        Bool.eq_false_iff.mp hb (σ.supp_retract x hr ha)
    · intro a ha
      exact (σ.supp_shift a x).trans ha
    · intro a ha
      exact (σ.supp_unshift a x).trans ha
    · intro a b ha hb
      rw [σ.supp_oplus, ha, hb]
      rfl
    · intro a b c ht ha hc
      apply Bool.eq_false_iff.mpr
      intro hb
      exact (σ.supp_tri x ht hb).elim (Bool.eq_false_iff.mp ha) (Bool.eq_false_iff.mp hc)
    · intro a b ha
      rw [σ.supp_tensor, ha, Bool.false_and]
    · intro a b hb
      rw [σ.supp_tensor, hb, Bool.and_false]
  · simp [σ.supp_unit]
  · intro a b hab
    rw [σ.supp_tensor] at hab
    cases ha : σ.supp a x with
    | false => exact Or.inl rfl
    | true =>
      rw [ha, Bool.true_and] at hab
      exact Or.inr hab
  · intro a
    cases σ.supp a x <;> simp

private theorem separate (K : TTCategory) (X : Type) (σ : SupportDatum K X)
    (sep : ∀ x y : X, x ≠ y → ∃ a, σ.supp a x = true ∧ σ.supp a y = false)
    (x y : X) (hne : x ≠ y) :
    ¬ (∀ a, balmerPrime K σ x a → balmerPrime K σ y a) := by
  intro sub
  obtain ⟨a, hy, hx⟩ := sep y x (Ne.symm hne)
  exact Bool.eq_false_iff.mp (sub a hx) hy

private theorem classify (K : TTCategory) (X : Type) (σ : SupportDatum K X)
    (pts : List X) (cover : ∀ x : X, x ∈ pts)
    (cls : ∀ {a b : K.Obj}, (∀ x, σ.supp a x = true → σ.supp b x = true) →
      ∀ I, IsThickTensorIdeal K I → I b → I a)
    (comp : ∀ x : X, ∃ c : K.Obj, ∀ y : X, σ.supp c y = false ↔ y = x)
    (P : K.Obj → Prop) (hp : IsPrimeIdeal K P) :
    ∃ x : X, (∀ a, P a ↔ balmerPrime K σ x a) ∧
      (∀ y : X, (∀ a, P a ↔ balmerPrime K σ y a) → y = x) := by
  have aux (l : List X) (a : K.Obj) (ha : ¬ P a)
      (hs : ∀ y, σ.supp a y = true → y ∈ l) :
      ∃ x c, P c ∧ ∀ y, σ.supp c y = false ↔ y = x := by
    induction l generalizing a with
    | nil =>
      apply False.elim
      apply ha
      refine cls (b := K.zero) ?_ P hp.ideal hp.ideal.zero_mem
      intro y hy
      cases hs y hy
    | cons x xs ih =>
      obtain ⟨c, hc⟩ := comp x
      by_cases h : P c
      · exact ⟨x, c, h, hc⟩
      · refine ih (K.tensor a c) (fun ht => (hp.prime ht).elim ha h) ?_
        intro y hy
        rw [σ.supp_tensor, Bool.and_eq_true_iff] at hy
        rcases List.mem_cons.mp (hs y hy.1) with he | hm
        · exact False.elim (Bool.eq_false_iff.mp ((hc y).mpr he) hy.2)
        · exact hm
  obtain ⟨x, c, pc, hc⟩ := aux pts K.unit hp.proper (fun y _ => cover y)
  refine ⟨x, ?_, fun y hy => (hc y).mp ((hy c).mp pc)⟩
  intro a
  unfold balmerPrime
  constructor
  · intro pa
    apply Bool.eq_false_iff.mpr
    intro hx
    apply hp.proper
    refine cls (b := K.oplus a c) ?_ P hp.ideal (hp.ideal.oplus_closed pa pc)
    intro y _
    rw [σ.supp_oplus, Bool.or_eq_true_iff]
    cases hcy : σ.supp c y with
    | true => exact Or.inr rfl
    | false =>
      rw [(hc y).mp hcy]
      exact Or.inl hx
  · intro hx
    refine cls (b := c) ?_ P hp.ideal pc
    intro y hy
    cases hcy : σ.supp c y with
    | true => rfl
    | false =>
      rw [(hc y).mp hcy] at hy
      exact False.elim (Bool.eq_false_iff.mp hx hy)

private def model {X : Type} (r : X → X → Prop) : TTCategory where
  Obj := {f : X → Bool // ∀ x y, r x y → f x = true → f y = true}
  zero := ⟨fun _ => false, fun _ _ _ h => h⟩
  unit := ⟨fun _ => true, fun _ _ _ _ => rfl⟩
  oplus a b := ⟨fun x => a.val x || b.val x, by
    intro x y h
    rw [Bool.or_eq_true_iff, Bool.or_eq_true_iff]
    exact Or.imp (a.property x y h) (b.property x y h)⟩
  shift := id
  unshift := id
  tensor a b := ⟨fun x => a.val x && b.val x, by
    intro x y h
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
    exact fun p => ⟨a.property x y h p.1, b.property x y h p.2⟩⟩
  isTri _ _ _ := False
  isRetract a b := ∀ x, a.val x = true → b.val x = true
  tri_rotate h := h
  tri_rotate_inv h := h
  retract_refl _ _ := id
  retract_oplus_left _ _ _ h := Bool.or_eq_true_iff.mpr (Or.inl h)
  retract_oplus_right _ _ _ h := Bool.or_eq_true_iff.mpr (Or.inr h)
  tensor_comm_retract _ _ _ h := Bool.and_eq_true_iff.mpr (Bool.and_eq_true_iff.mp h).symm
  tensor_unit_retract _ _ h := Bool.and_eq_true_iff.mpr ⟨rfl, h⟩

private def support {X : Type} (r : X → X → Prop) : SupportDatum (model r) X where
  supp a := a.val
  supp_zero _ := rfl
  supp_unit _ := rfl
  supp_shift _ _ := rfl
  supp_unshift _ _ := rfl
  supp_oplus _ _ _ := rfl
  supp_retract x h := h x
  supp_tri _ h := False.elim h
  supp_tensor _ _ _ := rfl

private def discrete (X : Type) : X → X → Prop := fun _ _ => False

private def point {X : Type} (x : X) := balmerPrime (model (discrete X)) (support (discrete X)) x

private theorem discretePrime {X : Type} (x : X) :
    IsPrimeIdeal (model (discrete X)) (point x) :=
  (pointPrime _ _ (support (discrete X)) x).1

private theorem discreteClassify {X : Type} [DecidableEq X] (pts : List X)
    (cover : ∀ x : X, x ∈ pts) (P : (model (discrete X)).Obj → Prop)
    (hp : IsPrimeIdeal (model (discrete X)) P) :
    ∃ x : X, ∀ a, P a ↔ point x a := by
  have comp (x : X) : ∃ c : (model (discrete X)).Obj,
      ∀ y, (support (discrete X)).supp c y = false ↔ y = x := by
    refine ⟨⟨fun y => decide (y ≠ x), fun _ _ h => False.elim h⟩, ?_⟩
    intro y
    change decide (y ≠ x) = false ↔ y = x
    simp
  obtain ⟨x, hx, _⟩ := classify _ X (support (discrete X)) pts cover
    (fun {_ _} h _ hi hb => hi.retract_closed h hb) comp P hp
  exact ⟨x, hx⟩

private def chain (x y : Bool) : Prop := x = false ∧ y = true

end SpectrumProof

open SpectrumProof

theorem OMA.solution : type_of% @OMA.S_mo_277680.main := by
  refine ⟨pointPrime, separate, classify, ?_, ?_⟩
  · refine ⟨model (discrete Unit), point (), discretePrime (), ?_⟩
    intro P hp
    obtain ⟨x, hx⟩ := discreteClassify [()] (by intro x; cases x; simp) P hp
    cases x
    exact hx
  · refine ⟨model (discrete Bool), model chain, ?_, ?_⟩
    · refine ⟨point false, point true, discretePrime false, discretePrime true, ?_, ?_, ?_⟩
      · intro h
        exact Bool.eq_false_iff.mp (h ⟨id, fun _ _ e => False.elim e⟩ rfl) rfl
      · intro h
        exact Bool.eq_false_iff.mp (h ⟨Bool.not, fun _ _ e => False.elim e⟩ rfl) rfl
      · intro P hp
        obtain ⟨x, hx⟩ := discreteClassify [false, true] (by intro x; cases x <;> simp) P hp
        cases x
        · exact Or.inl hx
        · exact Or.inr hx
    · refine ⟨balmerPrime _ (support chain) true, balmerPrime _ (support chain) false,
        (pointPrime _ _ (support chain) true).1, (pointPrime _ _ (support chain) false).1,
        ?_, ?_⟩
      · intro a ha
        exact Bool.eq_false_iff.mpr fun h =>
          Bool.eq_false_iff.mp ha (a.property false true ⟨rfl, rfl⟩ h)
      · exact ⟨⟨id, fun _ _ h _ => h.2⟩, rfl, fun h => Bool.eq_false_iff.mp h rfl⟩
