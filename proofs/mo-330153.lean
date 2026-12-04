import OMAStatements.S_mo_330153

open OMA.S_mo_330153

namespace OMA.S_mo_330153.Proof

universe u v

lemma point_eq {A : Type u} {o : Ops A} {p q : Point o}
    (h : ∀ a, p.val a ↔ q.val a) : p = q := by
  have hv : p.val = q.val := funext fun a => propext (h a)
  cases p with
  | mk pv pz pn pj =>
    cases q with
    | mk qv qz qn qj =>
      change pv = qv at hv
      subst qv
      rfl

lemma hat_zero {A : Type u} (o : Ops A) : hat o o.zero = ∅ := by
  apply Set.ext
  intro p
  change p.val o.zero ↔ False
  exact ⟨p.zero, False.elim⟩

lemma hat_neg {A : Type u} (o : Ops A) (a : A) :
    hat o (o.neg a) = (hat o a)ᶜ := by
  apply Set.ext
  intro p
  exact p.neg a

lemma hat_join {A : Type u} (o : Ops A) (s : ℕ → A) :
    hat o (o.join s) = ⋃ n, hat o (s n) := by
  apply Set.ext
  intro p
  rw [Set.mem_iUnion]
  exact p.join s

lemma hat_measurable {A : Type u} (o : Ops A) (a : A) :
    MeasurableSet (hat o a) := by
  change MeasurableSpace.GenerateMeasurable (Set.range (hat o)) (hat o a)
  exact MeasurableSpace.GenerateMeasurable.basic _ ⟨a, rfl⟩

lemma measurable_iff_hat {A : Type u} (o : Ops A) (s : Set (Point o)) :
    MeasurableSet s ↔ ∃ a, hat o a = s := by
  classical
  constructor
  · intro hs
    change MeasurableSpace.GenerateMeasurable (Set.range (hat o)) s at hs
    induction hs with
    | basic t ht =>
        exact ht
    | empty =>
        exact ⟨o.zero, hat_zero o⟩
    | compl t _ ih =>
        obtain ⟨a, ha⟩ := ih
        exact ⟨o.neg a, (hat_neg o a).trans
          (congrArg (fun b : Set (Point o) => bᶜ) ha)⟩
    | iUnion f _ ih =>
        choose a ha using ih
        refine ⟨o.join a, (hat_join o a).trans ?_⟩
        simp only [ha]
  · rintro ⟨a, rfl⟩
    exact hat_measurable o a

lemma measurable_of_hat_preimages {A : Type u} (o : Ops A)
    {X : Type v} [MeasurableSpace X] {f : X → Point o}
    (hf : ∀ a, MeasurableSet (Set.preimage f (hat o a))) : Measurable f := by
  intro s hs
  obtain ⟨a, rfl⟩ := (measurable_iff_hat o s).mp hs
  exact hf a

def pointOfRep {A : Type u} {o : Ops A} {X : Type v} [MeasurableSpace X]
    (h : Rep o X) (x : X) : Point o where
  val a := x ∈ h.val a
  zero := by
    change x ∉ h.val o.zero
    simp [h.zero]
  neg a := by
    change x ∈ h.val (o.neg a) ↔ x ∉ h.val a
    rw [h.neg a] <;> exact Iff.rfl
  join s := by
    change x ∈ h.val (o.join s) ↔ ∃ n, x ∈ h.val (s n)
    rw [h.join s, Set.mem_iUnion]

def mapOfRep {A : Type u} {o : Ops A} {X : Type v} [MeasurableSpace X]
    (h : Rep o X) : {f : X → Point o // Measurable f} :=
  ⟨pointOfRep h, measurable_of_hat_preimages o (f := pointOfRep h) (fun a => h.meas a)⟩

def repOfMap {A : Type u} {o : Ops A} {X : Type v} [MeasurableSpace X]
    (f : {f : X → Point o // Measurable f}) : Rep o X where
  val a := Set.preimage f.val (hat o a)
  meas a := f.property (hat_measurable o a)
  zero := by
    apply Set.ext
    intro x
    change (f.val x).val o.zero ↔ False
    exact ⟨(f.val x).zero, False.elim⟩
  neg a := by
    apply Set.ext
    intro x
    exact (f.val x).neg a
  join s := by
    apply Set.ext
    intro x
    rw [Set.mem_iUnion]
    exact (f.val x).join s

def repEquiv {A : Type u} (o : Ops A) (X : Type v) [MeasurableSpace X] :
    Rep o X ≃ {f : X → Point o // Measurable f} where
  toFun := mapOfRep
  invFun := repOfMap
  left_inv := by
    intro h
    cases h
    rfl
  right_inv := by
    intro f
    apply Subtype.ext
    funext x
    apply point_eq
    intro a
    rfl

def hatEvent {A : Type u} (o : Ops A) (a : A) : Events (Point o) :=
  ⟨hat o a, hat_measurable o a⟩

def restrictPoint {A : Type u} (o : Ops A) (q : Point (eventsOps (Point o))) :
    Point o where
  val a := q.val (hatEvent o a)
  zero := by
    have h : hatEvent o o.zero = (eventsOps (Point o)).zero :=
      Subtype.ext (hat_zero o)
    change ¬ q.val (hatEvent o o.zero)
    rw [h]
    exact q.zero
  neg a := by
    have h : hatEvent o (o.neg a) = (eventsOps (Point o)).neg (hatEvent o a) :=
      Subtype.ext (hat_neg o a)
    change q.val (hatEvent o (o.neg a)) ↔ ¬ q.val (hatEvent o a)
    rw [h]
    exact q.neg (hatEvent o a)
  join s := by
    have h : hatEvent o (o.join s) =
        (eventsOps (Point o)).join (fun n => hatEvent o (s n)) :=
      Subtype.ext (hat_join o s)
    change q.val (hatEvent o (o.join s)) ↔ ∃ n, q.val (hatEvent o (s n))
    rw [h]
    exact q.join (fun n => hatEvent o (s n))

lemma spectrum_sober {A : Type u} (o : Ops A) : Sober (Point o) := by
  change Function.Bijective (evalPt (X := Point o))
  constructor
  · intro p q h
    apply point_eq
    intro a
    have he : p.val a = q.val a :=
      congrArg (fun r : Point (eventsOps (Point o)) => r.val (hatEvent o a)) h
    rw [he] <;> exact Iff.rfl
  · intro q
    refine ⟨restrictPoint o q, ?_⟩
    apply point_eq
    intro b
    obtain ⟨a, ha⟩ := (measurable_iff_hat o b.val).mp b.property
    have hb : hatEvent o a = b := Subtype.ext ha
    subst b
    rfl

lemma event_hat_injective (X : Type v) [MeasurableSpace X] :
    Function.Injective (hat (eventsOps X)) := by
  intro a b h
  apply Subtype.ext
  apply Set.ext
  intro x
  change evalPt x ∈ hat (eventsOps X) a ↔ evalPt x ∈ hat (eventsOps X) b
  rw [h] <;> exact Iff.rfl

lemma sober_iff_measurableEquiv (X : Type v) [MeasurableSpace X] :
    Sober X ↔ ∃ e : X ≃ᵐ Point (eventsOps X), ∀ x, e x = evalPt x := by
  constructor
  · intro h
    let e : X ≃ Point (eventsOps X) := Equiv.ofBijective (evalPt (X := X)) h
    have hf : Measurable (evalPt (X := X)) := by
      apply measurable_of_hat_preimages (eventsOps X)
      intro a
      exact a.property
    have hg : Measurable (fun p => e.symm p) := by
      intro s hs
      let a : Events X := ⟨s, hs⟩
      have ha : Set.preimage (fun p => e.symm p) s = hat (eventsOps X) a := by
        apply Set.ext
        intro p
        have hp : evalPt (e.symm p) = p := e.apply_symm_apply p
        change (evalPt (e.symm p)).val a ↔ p.val a
        rw [hp] <;> exact Iff.rfl
      rw [ha]
      exact hat_measurable (eventsOps X) a
    exact ⟨{ toEquiv := e, measurable_toFun := hf, measurable_invFun := hg },
      fun _ => rfl⟩
  · rintro ⟨e, he⟩
    change Function.Bijective (evalPt (X := X))
    have hfun : (fun x => e x) = evalPt (X := X) := funext he
    rw [← hfun]
    exact e.toEquiv.bijective

end OMA.S_mo_330153.Proof

open OMA.S_mo_330153.Proof

theorem OMA.solution : type_of% @OMA.S_mo_330153.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A o X m
    refine ⟨repEquiv o X, ?_⟩
    intro h x a
    rfl
  · intro A o
    exact ⟨spectrum_sober o, measurable_iff_hat o⟩
  · intro X m
    exact ⟨event_hat_injective X, sober_iff_measurableEquiv X⟩
