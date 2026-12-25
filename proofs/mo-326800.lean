import OMAStatements.S_mo_326800
import Mathlib

open CategoryTheory Simplicial FirstOrder OMA.S_mo_326800

universe u

namespace OMA_Helpers

lemma htpy_iff (A : SRing.{u}) (a b : A _⦋0⦌) :
    Htpy A a b ↔ (Ideal.Quotient.mk (Ideal.span {a : A _⦋0⦌ | Htpy A 0 a}) a) = Ideal.Quotient.mk _ b := by
  have s0 : ∀ c : A _⦋0⦌, (A.δ 0).hom ((A.σ 0).hom c) = c := fun c => by
    have := A.δ_comp_σ_self (i := (0 : Fin 1))
    exact congrArg (fun f => f.hom c) this
  have s1 : ∀ c : A _⦋0⦌, (A.δ 1).hom ((A.σ 0).hom c) = c := fun c => by
    have := A.δ_comp_σ_succ (i := (0 : Fin 1))
    exact congrArg (fun f => f.hom c) this
  let I : Ideal (A _⦋0⦌) :=
    { carrier := {a | Htpy A 0 a}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨h, h1, h2⟩ ⟨k, k1, k2⟩
        exact ⟨h + k, by rw [map_add, h1, k1, add_zero], by rw [map_add, h2, k2]⟩
      smul_mem' := by
        rintro c a ⟨h, h1, h2⟩
        exact ⟨(A.σ 0).hom c * h, by rw [map_mul, h1, mul_zero], by rw [map_mul, h2, s0]; rfl⟩ }
  have hI : Ideal.span {a : A _⦋0⦌ | Htpy A 0 a} = I := Ideal.span_eq I
  rw [eq_comm, Ideal.Quotient.eq, hI]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h - (A.σ 0).hom a, by rw [map_sub, h1, s1, sub_self], by rw [map_sub, h2, s0]⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h + (A.σ 0).hom a, by rw [map_add, h1, s1, zero_add], by rw [map_add, h2, s0, sub_add_cancel]⟩

lemma value_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {β : Type}
    (t : Language.ring.Term β) (v : β → R) : value S t (fun i => f (v i)) = f (value R t v) := by
  let _ := Ring.compatibleRingOfRing R
  let _ := Ring.compatibleRingOfRing S
  unfold value
  induction t with
  | var => rfl
  | func g ts ih =>
    cases g <;> simp_all [Language.Term.realize]

lemma truth_iff (A : SRing.{u}) (α : Type) (n : ℕ) (φ : Language.ring.BoundedFormula α n)
    (v : α → A _⦋0⦌) (xs : Fin n → A _⦋0⦌) :
    HTruth A φ v xs ↔
      Truth (Pi0 A) φ (fun i => Ideal.Quotient.mk _ (v i)) (fun i => Ideal.Quotient.mk _ (xs i)) := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t =>
    have e : (Sum.elim (fun i => Ideal.Quotient.mk (Ideal.span {a : A _⦋0⦌ | Htpy A 0 a}) (v i))
        (fun i => Ideal.Quotient.mk (Ideal.span {a : A _⦋0⦌ | Htpy A 0 a}) (xs i))) =
        fun i => Ideal.Quotient.mk _ (Sum.elim v xs i) := by
      funext i; cases i <;> rfl
    change Htpy A (value _ s (Sum.elim v xs)) (value _ t (Sum.elim v xs)) ↔
      value (Pi0 A) s (Sum.elim _ _) = value (Pi0 A) t (Sum.elim _ _)
    rw [e, value_map, value_map, htpy_iff]
  | rel r _ => exact Empty.elim r
  | imp φ ψ h1 h2 => exact imp_congr (h1 xs) (h2 xs)
  | all φ ih =>
    change (∀ x, HTruth A φ v (Fin.snoc xs x)) ↔ ∀ y : Pi0 A, Truth (Pi0 A) φ _ (Fin.snoc _ y)
    rw [Ideal.Quotient.mk_surjective.forall]
    refine forall_congr' fun x => ?_
    rw [ih]
    have e : (fun i => Ideal.Quotient.mk (Ideal.span {a : A _⦋0⦌ | Htpy A 0 a})
        ((Fin.snoc xs x : Fin (_ + 1) → A _⦋0⦌) i)) =
        Fin.snoc (fun i => Ideal.Quotient.mk _ (xs i)) (Ideal.Quotient.mk _ x) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [e]

lemma truth_congr {R S : Type u} [CommRing R] [CommRing S] (f : R ≃+* S) {α : Type} {n : ℕ}
    (φ : Language.ring.BoundedFormula α n) (v : α → R) (xs : Fin n → R) :
    Truth R φ v xs ↔ Truth S φ (fun i => f (v i)) (fun i => f (xs i)) := by
  let _ := Ring.compatibleRingOfRing R
  let _ := Ring.compatibleRingOfRing S
  exact (Language.StrongHomClass.realize_boundedFormula (Ring.languageEquivEquivRingEquiv.symm f) φ).symm

lemma sent_congr {R S : Type u} [CommRing R] [CommRing S] (f : R ≃+* S)
    (φ : Language.ring.Sentence) :
    Truth R φ Empty.elim Fin.elim0 ↔ Truth S φ Empty.elim Fin.elim0 := by
  rw [truth_congr f]
  exact iff_of_eq (congrArg₂ _ (funext fun i => i.elim) (funext fun i => i.elim0))

lemma sent_iff (A : SRing.{u}) (φ : Language.ring.Sentence) :
    HTruth A φ Empty.elim Fin.elim0 ↔ Truth (Pi0 A) φ Empty.elim Fin.elim0 := by
  rw [truth_iff]
  exact iff_of_eq (congrArg₂ _ (funext fun i => i.elim) (funext fun i => i.elim0))

section
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- Square-zero extension of R by the M-valued additive 1-cocycles on X. -/
def En (X : Type) : Subring (X × X → TrivSqZeroExt R M) where
  carrier := {f | (∀ p q, (f p).fst = (f q).fst) ∧
    ∀ i j k, (f (i, j)).snd + (f (j, k)).snd = (f (i, k)).snd}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro f g ⟨a, b⟩ ⟨c, d⟩
    refine ⟨fun p q => by simp [a p q, c p q], fun i j k => ?_⟩
    simp only [Pi.add_apply, TrivSqZeroExt.snd_add, ← b i j k, ← d i j k]
    abel
  neg_mem' := by
    rintro f ⟨a, b⟩
    refine ⟨fun p q => by simp [a p q], fun i j k => ?_⟩
    simp only [Pi.neg_apply, TrivSqZeroExt.snd_neg, ← b i j k]
    abel
  mul_mem' := by
    rintro f g ⟨a, b⟩ ⟨c, d⟩
    refine ⟨fun p q => by simp [a p q, c p q], fun i j k => ?_⟩
    simp only [Pi.mul_apply, TrivSqZeroExt.snd_mul, ← b i j k, ← d i j k, op_smul_eq_smul,
      a (i, j) (i, k), a (j, k) (i, k), c (i, j) (i, k), c (j, k) (i, k), smul_add]
    abel

/-- Restriction along a map. -/
def Emap {X Y : Type} (g : X → Y) : En R M Y →+* En R M X where
  toFun f := ⟨fun p => f.1 (g p.1, g p.2), fun _ _ => f.2.1 _ _, fun _ _ _ => f.2.2 _ _ _⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The simplicial ring with pi_0 = R and pi_1 = M. -/
def E : SRing.{u} where
  obj n := CommRingCat.of (En R M (Fin (n.unop.len + 1)))
  map g := CommRingCat.ofHom (Emap R M g.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R M}

lemma snd_diag {X : Type} (f : En R M X) (i : X) : (f.1 (i, i)).snd = 0 := by
  simpa using f.2.2 i i i

lemma face_apply {n : ℕ} (i : Fin (n + 2)) (f : En R M (Fin (n + 2))) (p q : Fin (n + 1)) :
    (show En R M (Fin (n + 1)) from ((E R M).δ i).hom f).1 (p, q) =
      f.1 (i.succAbove p, i.succAbove q) := rfl

lemma face_zero {n : ℕ} {i : Fin (n + 2)} {f : En R M (Fin (n + 2))}
    (h : ((E R M).δ i).hom f = 0) (p q : Fin (n + 1)) :
    f.1 (i.succAbove p, i.succAbove q) = 0 := by
  rw [← face_apply, h]; rfl

/-- The degree zero part is R. -/
noncomputable def e0 : En R M (Fin 1) ≃+* R :=
  RingEquiv.ofBijective
    (((TrivSqZeroExt.fstHom R R M).toRingHom.comp (Pi.evalRingHom _ ((0 : Fin 1), (0 : Fin 1)))).comp
      (En R M (Fin 1)).subtype) (by
    constructor
    · intro f g h
      apply Subtype.ext
      funext ⟨i, j⟩
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact TrivSqZeroExt.ext h ((snd_diag f 0).trans (snd_diag g 0).symm)
    · intro r
      exact ⟨⟨fun _ => TrivSqZeroExt.inl r, fun _ _ => rfl, fun _ _ _ => by simp⟩, rfl⟩)

lemma span_bot : Ideal.span {a : (E R M) _⦋0⦌ | Htpy (E R M) 0 a} = ⊥ := by
  rw [Ideal.span_eq_bot]
  rintro a ⟨h, h1, rfl⟩
  apply (e0 (R := R) (M := M)).injective
  refine Eq.trans ?_ (map_zero (e0 (R := R) (M := M))).symm
  have := congrArg TrivSqZeroExt.fst (face_zero (R := R) (M := M) h1 0 0)
  exact (h.2.1 _ _).trans this

lemma pi0 : Nonempty (Pi0 (E R M) ≃+* R) :=
  ⟨((Ideal.quotEquivOfEq span_bot).trans (RingEquiv.quotientBot _)).trans e0⟩

/-- Evaluation of a 1-cycle on the edge. -/
def ev : Z1 (E R M) →+ M where
  toFun f := ((show En R M (Fin 2) from f.1).1 (0, 1)).snd
  map_zero' := rfl
  map_add' _ _ := rfl

lemma pi1 : Nonempty (Pi1 (E R M) ≃+ M) := by
  have hs : Function.Surjective (ev (R := R) (M := M)) := by
    intro m
    let g : Fin 2 → M := ![0, m]
    let f : En R M (Fin 2) := ⟨fun p => TrivSqZeroExt.inr (g p.2 - g p.1),
      fun _ _ => rfl, fun i j k => by simp⟩
    refine ⟨⟨f, ?_, ?_⟩, ?_⟩
    · change ((E R M).δ 0).hom f = 0
      apply Subtype.ext
      funext ⟨i, j⟩
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
      exact (congrArg TrivSqZeroExt.inr (sub_self _)).trans (TrivSqZeroExt.inr_zero R)
    · change ((E R M).δ 1).hom f = 0
      apply Subtype.ext
      funext ⟨i, j⟩
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
      exact (congrArg TrivSqZeroExt.inr (sub_self _)).trans (TrivSqZeroExt.inr_zero R)
    · change m - 0 = m
      simp
  have hk : (B1 (E R M)).addSubgroupOf (Z1 (E R M)) = (ev (R := R) (M := M)).ker := by
    ext ⟨x, hx0, hx1⟩
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨y, ⟨hy0, hy1⟩, hy⟩
      change ((E R M).δ (n := 1) 2).hom y = x at hy
      subst hy
      have a := congrArg TrivSqZeroExt.snd (face_zero (R := R) (M := M) (n := 1) hy0 0 1)
      have b := congrArg TrivSqZeroExt.snd (face_zero (R := R) (M := M) (n := 1) hy1 0 1)
      have c := (show En R M (Fin 3) from y).2.2 0 1 2
      change ((show En R M (Fin 3) from y).1 (1, 2)).snd = 0 at a
      change ((show En R M (Fin 3) from y).1 (0, 2)).snd = 0 at b
      rw [a, b, add_zero] at c
      exact c
    · intro h
      have hx : x = 0 := by
        change ((show En R M (Fin 2) from x).1 (0, 1)).snd = 0 at h
        have a := congrArg TrivSqZeroExt.fst (face_zero (R := R) (M := M) (n := 0) hx0 0 0)
        apply Subtype.ext
        funext ⟨i, j⟩
        refine TrivSqZeroExt.ext (((show En R M (Fin 2) from x).2.1 _ _).trans a) ?_
        have c := (show En R M (Fin 2) from x).2.2 0 1 0
        rw [h, zero_add, snd_diag] at c
        change ((show En R M (Fin 2) from x).1 (i, j)).snd = 0
        fin_cases i <;> fin_cases j
        · exact snd_diag _ _
        · exact h
        · exact c
        · exact snd_diag _ _
      change x ∈ B1 (E R M)
      rw [hx]
      exact zero_mem _
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ hs)⟩

end

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_326800.main := by
  refine ⟨truth_iff, ?_, ?_⟩
  · rintro A B ⟨f⟩ φ
    rw [sent_iff, sent_iff, sent_congr f]
  · intro R M _ _ _
    let _ : Module Rᵐᵒᵖ M := Module.compHom M ((RingHom.id R).fromOpposite fun _ _ => mul_comm _ _)
    have : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
    obtain ⟨f⟩ := pi0 (R := R) (M := M)
    exact ⟨E R M, ⟨f⟩, pi1, fun φ => by rw [sent_iff, sent_congr f]⟩
