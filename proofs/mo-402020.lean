import OMAStatements.S_mo_402020
open OMA.S_mo_402020
open CategoryTheory

universe u

namespace OMA.Mo402020Proof

variable {R : Type u} [Ring R]

lemma chainStepRefl (Y : Ch R) (i : ℕ) (h : i ≤ i) :
    step Y h = 𝟙 (Y.obj i) := by
  change Y.map (homOfLE h) = _
  rw [show homOfLE h = 𝟙 i from Subsingleton.elim _ _]
  exact Y.map_id i

lemma chainStepComp (Y : Ch R) {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) :
    step Y h ≫ step Y g = step Y (h.trans g) := by
  change Y.map (homOfLE h) ≫ Y.map (homOfLE g) = Y.map (homOfLE (h.trans g))
  rw [← Functor.map_comp]
  exact congrArg (fun f : i ⟶ k => Y.map f) (Subsingleton.elim _ _)

def laterSetoid (A : ModuleCat.{u} R) (Y : Ch R) : Setoid (Stage A Y) where
  r := Later
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨p.1, le_rfl, le_rfl, rfl⟩
    · intro p q e
      obtain ⟨k, hp, hq, he⟩ := e
      exact ⟨k, hq, hp, he.symm⟩
    · intro p q r e₁ e₂
      obtain ⟨k, hp, hq, he₁⟩ := e₁
      obtain ⟨l, gq, gr, he₂⟩ := e₂
      have hk : k ≤ max k l := le_max_left _ _
      have hl : l ≤ max k l := le_max_right _ _
      refine ⟨max k l, hp.trans hk, gr.trans hl, ?_⟩
      calc
        _ = q.2 ≫ step Y (hq.trans hk) := by
          simpa only [Category.assoc, chainStepComp] using
            congrArg (fun f => f ≫ step Y hk) he₁
        _ = _ := by
          simpa only [Category.assoc, chainStepComp] using
            congrArg (fun f => f ≫ step Y hl) he₂

lemma laterOfQuotEq {A : ModuleCat.{u} R} {Y : Ch R} {p q : Stage A Y}
    (e : Quot.mk Later p = Quot.mk Later q) : Later p q :=
  @Quotient.exact (Stage A Y) (laterSetoid A Y) p q e

lemma existsStage {A : ModuleCat.{u} R} {Y : Ch R} (v : Val Y A) :
    ∃ p : Stage A Y, Quot.mk Later p = v := by
  induction v using Quot.ind with
  | mk p => exact ⟨p, rfl⟩

lemma allComm {X Y : Ch R} (s : ℕ →o ℕ)
    (f : ∀ i : ℕ, X.obj i ⟶ Y.obj (s i))
    (adj : ∀ i : ℕ, step X (Nat.le_succ i) ≫ f (i + 1) =
      f i ≫ step Y (s.monotone (Nat.le_succ i))) {i j : ℕ} (h : i ≤ j) :
    step X h ≫ f j = f i ≫ step Y (s.monotone h) := by
  induction h with
  | refl => simp only [chainStepRefl, Category.id_comp, Category.comp_id]
  | @step j h ih =>
    calc
      step X (Nat.le_trans h (Nat.le_succ j)) ≫ f (j + 1) =
          step X h ≫ (step X (Nat.le_succ j) ≫ f (j + 1)) := by
            rw [← Category.assoc, chainStepComp]
      _ = step X h ≫ (f j ≫ step Y (s.monotone (Nat.le_succ j))) := by
        rw [adj]
      _ = (f i ≫ step Y (s.monotone h)) ≫ step Y (s.monotone (Nat.le_succ j)) := by
        rw [← Category.assoc, ih]
      _ = _ := by rw [Category.assoc, chainStepComp]

lemma liftCompatible {X Y : Ch R} (t : ∀ i : ℕ, Val Y (X.obj i))
    (ht : ∀ {i j} (h : i ≤ j), restrictVal (step X h) (t j) = t i) :
    ∃ a : Rep X Y, value a = t := by
  classical
  let Good (i : ℕ) := {p : Stage (X.obj i) Y // Quot.mk Later p = t i}
  have extend (i : ℕ) (p : Good i) :
      ∃ q : Good (i + 1), ∃ h : p.val.1 ≤ q.val.1,
        step X (Nat.le_succ i) ≫ q.val.2 = p.val.2 ≫ step Y h := by
    obtain ⟨r, hr⟩ := existsStage (t (i + 1))
    have e : restrictVal (step X (Nat.le_succ i)) (Quot.mk Later r) =
        Quot.mk Later p.val := by
      rw [hr, ht, p.property]
    change Quot.mk Later (⟨r.1, step X (Nat.le_succ i) ≫ r.2⟩ :
      Stage (X.obj i) Y) = Quot.mk Later p.val at e
    obtain ⟨k, hrk, hpk, he⟩ := laterOfQuotEq e
    let rr : Stage (X.obj (i + 1)) Y := ⟨k, r.2 ≫ step Y hrk⟩
    have hr' : Later rr r := by
      refine ⟨k, le_rfl, hrk, ?_⟩
      change (r.2 ≫ step Y hrk) ≫ step Y (le_rfl : k ≤ k) = r.2 ≫ step Y hrk
      rw [chainStepRefl, Category.comp_id]
    let q : Good (i + 1) := ⟨rr, (Quot.sound hr').trans hr⟩
    refine ⟨q, hpk, ?_⟩
    change step X (Nat.le_succ i) ≫ (r.2 ≫ step Y hrk) = p.val.2 ≫ step Y hpk
    simpa only [Category.assoc] using he
  choose next hnext using extend
  obtain ⟨p, hp⟩ := existsStage (t 0)
  let seq : ∀ i : ℕ, Good i := fun i => Nat.rec ⟨p, hp⟩ (fun j q => next j q) i
  have adj (i : ℕ) :
      ∃ h : (seq i).val.1 ≤ (seq (i + 1)).val.1,
        step X (Nat.le_succ i) ≫ (seq (i + 1)).val.2 = (seq i).val.2 ≫ step Y h :=
    hnext i (seq i)
  let s : ℕ →o ℕ :=
    ⟨fun i => (seq i).val.1, monotone_nat_of_le_succ (fun i => (adj i).choose)⟩
  let f (i : ℕ) : X.obj i ⟶ Y.obj (s i) := (seq i).val.2
  have hf (i : ℕ) : step X (Nat.le_succ i) ≫ f (i + 1) =
      f i ≫ step Y (s.monotone (Nat.le_succ i)) := (adj i).choose_spec
  refine ⟨⟨s, f, allComm s f hf⟩, ?_⟩
  funext i
  exact (seq i).property

end OMA.Mo402020Proof

open OMA.Mo402020Proof

theorem OMA.solution : type_of% @OMA.S_mo_402020.main := by
  intro R _ X Y
  constructor
  · intro a b
    constructor
    · intro h
      funext i
      exact Quot.sound (h i)
    · intro h i
      exact laterOfQuotEq (congrFun h i)
  · intro t
    constructor
    · rintro ⟨a, rfl⟩ i j h
      change Quot.mk Later (⟨a.s j, step X h ≫ a.f j⟩ : Stage (X.obj i) Y) =
        Quot.mk Later ⟨a.s i, a.f i⟩
      refine Quot.sound ⟨a.s j, le_rfl, a.s.monotone h, ?_⟩
      change (step X h ≫ a.f j) ≫ step Y (le_rfl : a.s j ≤ a.s j) =
        a.f i ≫ step Y (a.s.monotone h)
      rw [chainStepRefl, Category.comp_id, a.comm h]
    · exact liftCompatible t
