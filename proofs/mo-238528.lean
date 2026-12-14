import OMAStatements.S_mo_238528
import Mathlib

open OMA.S_mo_238528

namespace CurvatureProof

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A → B}

lemma az (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 :=
  map_zero (AddMonoidHom.mk' f h)

lemma an (h : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x :=
  map_neg (AddMonoidHom.mk' f h) x

lemma asub (h : ∀ x y, f (x + y) = f x + f y) (x y : A) :
    f (x - y) = f x - f y :=
  map_sub (AddMonoidHom.mk' f h) x y

lemma commutator (D Φ : A → A) (k : Nat) (h : ∀ x y, D (x+y) = D x + D y) (s : A) :
    endoDeriv D (k+1) (endoDeriv D k Φ) s = curv D (Φ s) - Φ (curv D s) := by
  unfold endoDeriv curv signAct
  by_cases e : k % 2 = 0
  · have o : (k+1) % 2 ≠ 0 := by omega
    simp only [e, o, if_true, if_false, asub h]
    abel
  · have o : (k+1) % 2 = 0 := by omega
    simp only [e, o, if_true, if_false, asub h, an h]
    abel

variable {C T : Nat → Type} [∀ p, AddCommGroup (C p)] [∀ p, AddCommGroup (T p)]
  {δ : ∀ p, C p → C (p+1)} {ε : ∀ p, T p → T (p+1)}

def plus (h : IsCochainComplex C δ) (p : Nat) (x y : Cocycle δ p) : Cocycle δ p :=
  ⟨x.val + y.val, by rw [h.1, x.property, y.property, zero_add]⟩

def addH (h : IsCochainComplex C δ) (p : Nat) : Cohom δ p → Cohom δ p → Cohom δ p := by
  refine Quot.map₂ (plus h p) ?_ ?_
  all_goals
    intro a b c r
    obtain ⟨u, hu⟩ := r
    refine ⟨u, ?_⟩
    simp only [plus, ← hu]
    abel

def zeroH (h : IsCochainComplex C δ) (p : Nat) : Cohom δ p :=
  cohomClass ⟨0, az (h.1 (p+1))⟩

def negH (h : IsCochainComplex C δ) (p : Nat) : Cohom δ p → Cohom δ p := by
  refine Quot.map (ra := CohomRel δ p) (rb := CohomRel δ p)
    (fun x => ⟨-x.val, by rw [an (h.1 _), x.property, neg_zero]⟩) ?_
  intro x y r
  obtain ⟨u, hu⟩ := r
  refine ⟨-u, ?_⟩
  dsimp
  rw [an (h.1 p), ← hu]
  abel

lemma boundary (h : IsCochainComplex C δ) (p : Nat) (x : Cocycle δ p) :
    cohomClass x = zeroH h p ↔ ∃ u, x.val = δ p u := by
  let P : Cohom δ p → Prop := Quot.lift (fun y : Cocycle δ p => ∃ u, y.val = δ p u) (by
    intro y z r
    obtain ⟨v, hv⟩ := r
    apply propext
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u-v, ?_⟩
      rw [asub (h.1 p), ← hu, ← hv]
      abel
    · rintro ⟨u, hu⟩
      refine ⟨v+u, ?_⟩
      rw [h.1, ← hv, ← hu]
      abel)
  constructor
  · intro e
    change P (cohomClass x)
    rw [e]
    exact ⟨0, (az (h.1 p)).symm⟩
  · rintro ⟨u, hu⟩
    apply Quot.sound
    exact ⟨u, (sub_zero x.val).trans hu⟩

def induced {F : ∀ p, C p → T p} (h : IsCochainMap δ ε F) (p : Nat) :
    Cohom δ p → Cohom ε p := by
  refine Quot.map (ra := CohomRel δ p) (rb := CohomRel ε p)
    (fun x => ⟨F (p+1) x.val, by rw [h.2, x.property, az (h.1 _)]⟩) ?_
  intro x y r
  obtain ⟨u, hu⟩ := r
  refine ⟨F p u, ?_⟩
  dsimp
  rw [← asub (h.1 _), hu, h.2]

end CurvatureProof

open CurvatureProof

theorem OMA.solution : type_of% @OMA.S_mo_238528.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro Ω E _ _ d H act D m h
    refine ⟨?_, ?_, Iff.rfl, fun _ => rfl, ?_⟩
    · intros
      simp only [curv, h.1]
    · intro p a s ha
      unfold curv
      rw [h.2 p a s ha, h.1, h.2 _ _ _ (m.2.1 p a ha), m.1, m.2.2, zero_add]
      by_cases e : p % 2 = 0
      · have o : (p+1) % 2 ≠ 0 := by omega
        simp only [signAct, e, o, if_true, if_false]
        rw [h.2 p a _ ha]
        simp [signAct, e]
      · have o : (p+1) % 2 = 0 := by omega
        simp only [signAct, e, o, if_true, if_false, an h.1]
        rw [h.2 p a _ ha]
        simp only [signAct, e, if_false]
        abel
    · rintro g i ⟨ga, ia, ig, gi, gl, il⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intros
        simp only [gaugeConj, ga, h.1, ia]
      · intro p a s ha
        unfold gaugeConj
        rw [gl, h.2 p a _ ha, ia, il]
        unfold signAct
        split <;> simp only [an ia, il, ig]
      · intro s
        simp only [curv, gaugeConj, gi]
      · intro s
        simp only [gaugeConj, gi]
  · intro C _ δ h
    refine ⟨addH h, zeroH h, negH h, ?_, ?_, ?_, boundary h, ?_⟩
    · rintro p ⟨x⟩ ⟨y⟩ ⟨z⟩
      exact congrArg (cohomClass (δ := δ) (p := p))
        (show plus h p (plus h p x y) z = plus h p x (plus h p y z) from
          Subtype.ext (add_assoc x.val y.val z.val))
    · rintro p ⟨x⟩ ⟨y⟩
      exact congrArg (cohomClass (δ := δ) (p := p))
        (show plus h p x y = plus h p y x from Subtype.ext (add_comm x.val y.val))
    · rintro p ⟨x⟩
      constructor
      · apply Quot.sound
        refine ⟨0, ?_⟩
        change 0 + x.val - x.val = δ p 0
        rw [zero_add, sub_self, az (h.1 p)]
      · apply Quot.sound
        refine ⟨0, ?_⟩
        change -x.val + x.val - 0 = δ p 0
        rw [neg_add_cancel, sub_zero, az (h.1 p)]
    · intro T _ ε t f g hf hg
      refine ⟨induced hf, induced hg, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
      rintro ⟨k, hk⟩ p ⟨x⟩
      have e := hk p 0
      rw [az (hf.1 _), az (hg.1 _), az (h.1 _), sub_self] at e
      apply Quot.sound
      refine ⟨k p x.val - k p 0, ?_⟩
      change f (p+1) x.val - g (p+1) x.val = _
      rw [hk, x.property, asub (t.1 _), show k (p+1) 0 = -ε p (k p 0) from
        eq_neg_of_add_eq_zero_right e.symm, sub_eq_add_neg]
  · intro E _ A B a b
    refine ⟨?_, fun z => ⟨fun _ => b, fun _ => z⟩⟩
    intro s
    simp only [curv, a, b, add_assoc]
  · let A : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun x => (0, x.1, 0)
    let B : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun x => (0, 0, x.2.1)
    refine ⟨ℤ × ℤ × ℤ, inferInstance, A, B, ?_, ?_, fun _ => rfl, fun _ => rfl,
      ⟨(1,0,0), by decide +revert⟩, ?_⟩
    · intros
      simp [A]
    · intros
      simp [B]
    · refine ⟨⟨(1,0,0), rfl⟩, ⟨(0,0,0), rfl⟩, ?_⟩
      let F : Cohom (C := fun _ => ℤ × ℤ × ℤ) (fun _ => B) 0 → ℤ :=
        Quot.lift (fun x => x.val.1) (by
          rintro x y ⟨u, hu⟩
          exact sub_eq_zero.mp (show x.val.1 - y.val.1 = 0 from congrArg Prod.fst hu))
      intro e
      exact one_ne_zero (show (1 : ℤ) = 0 from congrArg F e)
  · intro E _ D Φ k h _
    exact commutator D Φ k h
  · rintro Ω E _ _ act D Φ k h _ ⟨w, hw⟩ l s
    rw [commutator D Φ k h, hw, hw, l, sub_self]
  · refine ⟨ℤ, ℤ, inferInstance, inferInstance, fun _ x => x, id, fun _ _ => rfl,
      ⟨0, fun _ => rfl⟩, ⟨1, one_ne_zero⟩, ?_⟩
    intro Φ k _ _ s
    rw [commutator id Φ k (fun _ _ => rfl)]
    exact sub_self _
  · intro E _ D h
    refine ⟨?_, fun S i z s hs => ⟨z s hs, z _ (i s hs)⟩, ?_, ?_⟩
    · intro s e
      change D (curv D s) = 0
      rw [e, az h]
    · have well : ∀ a b, CurvImgRel D a b → CurvImgRel D (D a) (D b) := by
        rintro a b ⟨u, hu⟩
        exact ⟨D u, (asub h a b).symm.trans (congrArg D hu)⟩
      refine ⟨Quot.map D well, fun _ => rfl, ?_⟩
      rintro ⟨x⟩
      exact Quot.sound (r := CurvImgRel D) (a := D (D x)) (b := 0) ⟨x, sub_zero _⟩
    · intro G _ f a z
      have well : ∀ x y, CurvImgRel D x y → f x = f y := by
        rintro x y ⟨u, hu⟩
        apply sub_eq_zero.mp
        rw [← asub a, hu, z]
      refine ⟨Quot.lift f well, fun _ => rfl, ?_⟩
      rintro g hg ⟨x⟩
      exact hg x
