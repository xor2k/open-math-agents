import OMAStatements.S_mo_509663
import Mathlib

open OMA.S_mo_509663

namespace FrobeniusProof

variable {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

lemma reconstruct {m : A → A → A} {u : A} {D : A → List (A × A)} {e : A → R}
    (h : IsFrobeniusAlg R m u D e) :
    (∀ a, a = (D u).foldr (fun p acc => e (m a p.1) • p.2 + acc) 0) ∧
    (∀ b, b = (D u).foldr (fun p acc => e (m p.2 b) • p.1 + acc) 0) ∧
    (∀ a, (∀ b, e (m a b) = 0) → a = 0) ∧
    (∀ b, (∀ a, e (m a b) = 0) → b = 0) ∧
    (∃ gens : List A, ∀ a : A, ∃ coeffs : List R, a = linComb coeffs gens) := by
  obtain ⟨_, lu, ru, ea, es, cl, cr, l, r⟩ := h
  have L (a : A) : a = (D u).foldr (fun p acc => e (m a p.1) • p.2 + acc) 0 := by
    have H := l a u A (fun x y => e x • y)
      ⟨by intros; dsimp only; rw [ea, add_smul], by intros; dsimp only; rw [es, mul_smul],
       by intros; dsimp only; rw [smul_add], by intros; dsimp only; rw [smul_comm]⟩
    rw [ru] at H
    exact (cl a).symm.trans (by simpa [applyCounitLeft, evalTensor, mapLeft, List.foldr_map] using H)
  have P (b : A) : b = (D u).foldr (fun p acc => e (m p.2 b) • p.1 + acc) 0 := by
    have H := r u b A (fun x y => e y • x)
      ⟨by intros; dsimp only; rw [smul_add], by intros; dsimp only; rw [smul_comm],
       by intros; dsimp only; rw [ea, add_smul], by intros; dsimp only; rw [es, mul_smul]⟩
    rw [lu] at H
    exact (cr b).symm.trans (by simpa [applyCounitRight, evalTensor, mapRight, List.foldr_map] using H)
  refine ⟨L, P, ?_, ?_, (D u).map Prod.snd, ?_⟩
  · intro a ha
    apply (L a).trans
    induction D u with
    | nil => rfl
    | cons p t _ => simp [ha]
  · intro b hb
    apply (P b).trans
    induction D u with
    | nil => rfl
    | cons p t _ => simp [hb]
  · intro a
    refine ⟨(D u).map (fun p => e (m a p.1)), (L a).trans ?_⟩
    induction D u with
    | nil => rfl
    | cons p t ih => simp only [List.foldr_cons, List.map_cons, linComb, ih]

def seqSpace : Submodule ℤ (ℕ → ℤ) where
  carrier := {f | ∃ N : ℕ, ∀ n, N ≤ n → f n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, fun n hn => by simp [hi n (by omega), hj n (by omega)]⟩
  smul_mem' := by
    rintro r f ⟨i, hi⟩
    exact ⟨i, fun n hn => by simp [hi n hn]⟩

lemma infiniteRank (gs : List seqSpace) :
    ¬ ∀ a : seqSpace, ∃ cs : List ℤ, a = linComb cs gs := by
  have bound : ∃ N : ℕ, ∀ n ≥ N, ∀ cs : List ℤ, (linComb cs gs).val n = 0 := by
    induction gs with
    | nil =>
      refine ⟨0, fun n _ cs => ?_⟩
      cases cs <;> rfl
    | cons g gs ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := g.property
      refine ⟨max i j, fun n hn cs => ?_⟩
      cases cs with
      | nil => rfl
      | cons c cs =>
        change c • g.val n + (linComb cs gs).val n = 0
        rw [hi n (by omega), hj n (by omega), smul_zero, zero_add]
  obtain ⟨N, hN⟩ := bound
  intro h
  let a : seqSpace := ⟨fun n => if n = N then 1 else 0,
    N + 1, fun n hn => if_neg (by omega)⟩
  obtain ⟨cs, he⟩ := h a
  have H := hN N le_rfl cs
  rw [← he] at H
  simp [a] at H

lemma expand {M : Type} [AddCommGroup M] [Module R M]
    (B : R × R → R × R → M) (h : IsBilin R B) :
    B = fun a b =>
      a.1 • (b.1 • B (1,0) (1,0) + b.2 • B (1,0) (0,1)) +
      a.2 • (b.1 • B (0,1) (1,0) + b.2 • B (0,1) (0,1)) := by
  have E (a : R × R) : a = a.1 • ((1,0) : R × R) + a.2 • ((0,1) : R × R) := by
    ext <;> simp
  funext a b
  conv => lhs; rw [E a, E b]
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2]

lemma sphere (R : Type) [CommRing R] :
    IsFrobeniusAlg R (A := R × R) sphereMul (0, 1) sphereDelta sphereCounit := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    intros
    ext <;> simp [sphereMul, applyCounitLeft, applyCounitRight, sphereDelta, sphereCounit] <;> ring
  all_goals try (intros; rfl)
  all_goals
    intro a b M _ _ B h
    rw [expand B h]
    simp [evalTensor, sphereDelta, mapLeft, mapRight, sphereMul]
    module

lemma coassoc {M : Type} [AddCommGroup M] [Module R M]
    (T : R × R → R × R → R × R → M) (h : IsTrilin R T) (a : R × R) :
    evalCoassocLeft sphereDelta T a = evalCoassocRight sphereDelta T a := by
  obtain ⟨_, s, _, t, _, v⟩ := h
  have Z (x y : R × R) : T (0,0) x y = 0 := by
    simpa [show (0 : R × R) = (0,0) from rfl] using s 0 (1,0) x y
  have W (x y : R × R) : T x (0,0) y = 0 := by
    simpa [show (0 : R × R) = (0,0) from rfl] using t 0 x (1,0) y
  have V (x y : R × R) : T x y (0,0) = 0 := by
    simpa [show (0 : R × R) = (0,0) from rfl] using v 0 x y (1,0)
  simp [evalCoassocLeft, evalCoassocRight, sphereDelta, Z, W, V, add_assoc]

lemma additiveZero {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X → Y) (h : ∀ a b, f (a + b) = f a + f b) : f 0 = 0 := by
  simpa using (h 0 0).symm

lemma additiveSub {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X → Y) (h : ∀ a b, f (a + b) = f a + f b) (x y : X) :
    f x - f y = f (x - y) := by
  rw [sub_eq_iff_eq_add, ← h, sub_add_cancel]

lemma obstruction (m : seqSpace → seqSpace → seqSpace) (u : seqSpace)
    (D : seqSpace → List (seqSpace × seqSpace)) (e : seqSpace → ℤ) :
    ¬ IsFrobeniusAlg ℤ m u D e := by
  intro h
  obtain ⟨gs, hg⟩ := (reconstruct h).2.2.2.2
  exact infiniteRank gs hg

end FrobeniusProof
open FrobeniusProof

theorem OMA.solution : type_of% @OMA.S_mo_509663.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro R A _ _ _ m u D e h
    exact reconstruct h
  · refine ⟨inferInstance, inferInstanceAs (AddCommGroup seqSpace),
      inferInstanceAs (Module ℤ seqSpace), ?_⟩
    exact obstruction
  · intro C _ d σ m hd dd hs ss ds ml mr der
    have dz := additiveZero d hd
    have sz := additiveZero σ hs
    have lz (y : C) : m 0 y = 0 := additiveZero (fun x => m x y) (fun a b => ml a b y)
    have rz (x : C) : m x 0 = 0 := additiveZero (m x) (mr x)
    let prod (x y : Cycle d) : Cycle d :=
      ⟨m x.val y.val, by rw [der, x.property, y.property, lz, rz, zero_add]⟩
    let f (x y : Cycle d) := homolClass (prod x y)
    have right (x y z : Cycle d) (h : HomolRel d y z) : f x y = f x z := by
      obtain ⟨u, hu⟩ := h
      apply Quot.sound
      refine ⟨m (σ x.val) u, ?_⟩
      change m x.val y.val - m x.val z.val = _
      rw [additiveSub (m x.val) (mr x.val), hu, der, ds, x.property, sz,
        neg_zero, lz, zero_add, ss]
    have left (x y z : Cycle d) (h : HomolRel d x y) : f x z = f y z := by
      obtain ⟨u, hu⟩ := h
      apply Quot.sound
      refine ⟨m u z.val, ?_⟩
      change m x.val z.val - m y.val z.val = _
      rw [der, z.property, rz, add_zero, ← hu]
      exact additiveSub (fun a => m a z.val) (fun a b => ml a b z.val) _ _
    let zero : Cycle d := ⟨0, dz⟩
    refine ⟨Quot.lift₂ f right left, homolClass zero, ?_, ?_, ?_, ?_⟩
    · intro u
      refine ⟨⟨d u, dd u⟩, rfl, Quot.sound ?_⟩
      exact ⟨u, sub_zero _⟩
    · intro α
      refine Quot.inductionOn α (fun x => ?_)
      exact congrArg (homolClass (d := d)) (show prod zero x = zero from Subtype.ext (lz _))
    · intros
      rfl
    · intro assoc α β γ
      refine Quot.inductionOn α (fun x => ?_)
      refine Quot.inductionOn β (fun y => ?_)
      refine Quot.inductionOn γ (fun z => ?_)
      exact congrArg (homolClass (d := d))
        (show prod (prod x y) z = prod x (prod y z) from Subtype.ext (assoc _ _ _))
  · intro R _
    refine ⟨inferInstance, inferInstance, ?_, sphere R, ?_, ?_⟩
    · intro a b c
      ext <;> simp [sphereMul] <;> ring
    · intro M _ _ T h a
      exact coassoc T h a
    · intro n
      by_cases h : n % 2 = 0 <;> ext <;> simp [evalTensor, sphereDelta, h]
  · intro n A _ hn van nontriv m add u unit
    obtain ⟨x, hx⟩ := nontriv
    have H (y : A 0) : m n 0 u y = 0 := by
      rw [van n (by omega) u]
      exact additiveZero (fun a => m n 0 a y) (fun a b => add n 0 a b y)
    have eq := (unit x).symm.trans ((H x).trans ((H 0).symm.trans (unit 0)))
    have inj {X Y : Type} (p : X = Y) : Function.Injective (cast p) := by
      cases p
      exact fun _ _ h => h
    exact hx (inj _ eq)
  · intro n A _ van op k hk x
    exact van _ (by omega) _
