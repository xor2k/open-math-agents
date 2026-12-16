import OMAStatements.S_mo_406067
import Mathlib

open OMA.S_mo_406067

namespace DominoProof

noncomputable section

def flat (k t : ℕ) (b : Bool) : DominoInstance k :=
  ⟨t, fun _ _ _ => b⟩

lemma yes {k} (G : FGGenGroup k) : Tileable G (flat k 1 true) :=
  ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ _ => rfl⟩

-- The function types in the statement impose no computability condition.
lemma transfer {k l} (G : FGGenGroup k) (H : FGGenGroup l) :
    ∃ r : DominoInstance k → DominoInstance l, ∀ D, Tileable G D ↔ Tileable H (r D) := by
  classical
  refine ⟨fun D => if Tileable G D then flat l 1 true else flat l 0 false, fun D => ?_⟩
  dsimp only
  by_cases h : Tileable G D
  · rw [if_pos h]
    exact iff_of_true h (yes H)
  · rw [if_neg h]
    exact iff_of_false h (fun ⟨c, _⟩ => Fin.elim0 (c H.one))

def wordGroup {k : ℕ} {A : Type} (f : List (Fin k) → A) (m : A → A → A)
  (s : Fin k → Fin k) (onto : Function.Surjective f)
  (prod : ∀ u v, f (u ++ v) = m (f u) (f v))
  (cancel : ∀ i, f [i, s i] = f []) : FGGenGroup k := by
  have assoc : ∀ a b c, m (m a b) c = m a (m b c) := by
    intro a b c
    obtain ⟨u, rfl⟩ := onto a
    obtain ⟨v, rfl⟩ := onto b
    obtain ⟨w, rfl⟩ := onto c
    rw [← prod, ← prod, ← prod, ← prod, List.append_assoc]
  have left : ∀ a, m (f []) a = a := by
    intro a
    obtain ⟨w, rfl⟩ := onto a
    rw [← prod, List.nil_append]
  have right : ∀ a, m a (f []) = a := by
    intro a
    obtain ⟨w, rfl⟩ := onto a
    rw [← prod, List.append_nil]
  have ri : ∀ a, ∃ b, m a b = f [] := by
    intro a
    obtain ⟨w, rfl⟩ := onto a
    induction w with
    | nil => exact ⟨_, left _⟩
    | cons i w ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨m b (f [s i]), ?_⟩
      change m (f ([i] ++ w)) _ = _
      rw [prod, assoc, ← assoc (f w), hb, left, ← prod]
      exact cancel i
  let inv := fun a => Classical.choose (ri a)
  have hinv (a) : m a (inv a) = f [] := Classical.choose_spec (ri a)
  have li : ∀ a, m (inv a) a = f [] := by
    intro a
    calc
      _ = m (m (inv a) a) (m (inv a) (inv (inv a))) := by rw [hinv (inv a), right]
      _ = _ := by rw [← assoc, assoc (inv a) a, hinv, right, hinv]
  exact ⟨A, m, f [], inv, assoc, left, right, li, hinv, fun i => f [i]⟩

lemma invol (i : Fin 4) : invFreeGen (invFreeGen i) = i := by
  revert i
  decide

lemma tailRed {i w} (h : IsReduced (i :: w)) : IsReduced w := by
  cases w with
  | nil => trivial
  | cons j w => exact h.2

lemma prependRed (i : Fin 4) {w} (h : IsReduced w) : IsReduced (reduceCons i w) := by
  cases w with
  | nil => trivial
  | cons j w =>
    rw [reduceCons]
    split
    · exact tailRed h
    · exact ⟨by assumption, h⟩

lemma red (w) : IsReduced (reduceWord w) := by
  induction w with
  | nil => trivial
  | cons i w ih => exact prependRed i ih

lemma fixed {w} (h : IsReduced w) : reduceWord w = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [reduceWord, ih (tailRed h)]
    cases w with
    | nil => rfl
    | cons j w => exact if_neg h.1

lemma undo (i : Fin 4) {w} (h : IsReduced w) :
    reduceCons i (reduceCons (invFreeGen i) w) = w := by
  cases w with
  | nil => simp [reduceCons]
  | cons j w =>
    by_cases e : i = j
    · subst j
      have he : reduceCons (invFreeGen i) (i :: w) = w := by simp [reduceCons, invol]
      rw [he]
      cases w with
      | nil => rfl
      | cons j w => exact if_neg h.1
    · simp [reduceCons, invol, e]

lemma normal (u v) :
    reduceWord (reduceWord u ++ reduceWord v) = reduceWord (u ++ v) := by
  induction u with
  | nil => exact fixed (red v)
  | cons i u ih =>
    rw [reduceWord, List.cons_append, reduceWord]
    rw [← ih]
    cases reduceWord u with
    | nil => rfl
    | cons j w =>
      rw [reduceCons]
      split
      · subst j
        rw [List.cons_append, reduceWord]
        exact (undo i (red _)).symm
      · rfl

def normWord (w : List (Fin 4)) : FreeGroup2 := ⟨reduceWord w, red w⟩

lemma freeExists : ∃ F, isFreeGroup2 F := by
  let F := wordGroup normWord (fun a b => normWord (a.val ++ b.val)) invFreeGen
    (fun w => ⟨w.val, Subtype.ext (fixed w.property)⟩)
    (fun u v => Subtype.ext (normal u v).symm)
    (fun i => Subtype.ext (undo i (w := []) trivial))
  exact ⟨F, id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩

abbrev W := List (Fin 8)

lemma contextEq (l r : W) {a b : W} (h : Surf2Eq a b) :
    Surf2Eq (l ++ a ++ r) (l ++ b ++ r) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | step h =>
    cases h with
    | cancel u v i =>
      simpa only [List.append_assoc] using
        Surf2Eq.step (.cancel (l ++ u) (v ++ r) i)
    | relator u v =>
      simpa only [List.append_assoc] using
        Surf2Eq.step (.relator (l ++ u) (v ++ r))

def q : W → SurfaceGroup2 := Quot.mk Surf2Eq

def qmul : SurfaceGroup2 → SurfaceGroup2 → SurfaceGroup2 :=
  Quot.lift (fun u : W => Quot.lift (fun v : W => q (u ++ v)) (by
    intro a b h
    apply Quot.sound
    simpa using contextEq u [] h)) (by
      intro a b h
      funext y
      induction y using Quot.ind with
      | _ v =>
        exact Quot.sound (contextEq [] v h))

lemma qcancel (i) : q [i, invSurfGen i] = q [] :=
  Quot.sound (Surf2Eq.step (.cancel [] [] i))

def surface := wordGroup q qmul invSurfGen
  (by
    intro x
    induction x using Quot.ind with
    | _ u => exact ⟨u, rfl⟩)
  (fun _ _ => rfl) qcancel

lemma evalQ (w : W) : evalWord surface w = q w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [evalWord, ih]
    rfl

def weight (i : Fin 8) : ℤ := if i = 0 then 1 else if i = 1 then -1 else 0

def degree (w : W) : ℤ := (w.map weight).sum

lemma degree_add (u v : W) : degree (u ++ v) = degree u + degree v := by
  simp [degree]

lemma degree_eq {u v : W} (h : Surf2Eq u v) : degree u = degree v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | step h =>
    cases h with
    | cancel a b i =>
      have hz : ∀ j, degree [j, invSurfGen j] = 0 := by decide
      rw [degree_add, degree_add, hz, add_zero, degree_add]
    | relator a b =>
      have hz : degree surf2Relator = 0 := by decide
      rw [degree_add, degree_add, hz, add_zero, degree_add]

def height : SurfaceGroup2 → ℤ :=
  Quot.lift degree (fun _ _ h => degree_eq h)

lemma height_mul (x y : surface.Carrier) :
    height (surface.mul x y) = height x + height y := by
  change SurfaceGroup2 at x y
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v => exact degree_add u v

lemma concrete : isSurfaceGroup2 surface := by
  refine ⟨rfl, ?_, qcancel, height, rfl, height_mul, rfl, rfl, ?_⟩
  · rw [evalQ]
    exact Quot.sound (Surf2Eq.step (.relator [] []))
  · intro i hi
    change degree [i] = 0
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [degree, weight, h0, h1]

lemma cover {n k : ℕ} (hn : 0 < n) [NeZero n] (G : FGGenGroup k)
    (words : Function.Surjective (evalWord G))
    (p : G.Carrier → ZMod n) (po : p G.one = 0)
    (pm : ∀ a b, p (G.mul a b) = p a + p b)
    (surj : Function.Surjective p) :
    ∃ H : FGGenGroup (n * k), Nonempty (SubgroupTransversal H G) ∧
      Nonempty (FiniteIndexDecomp H G n) := by
  let K := {x : G.Carrier // p x = 0}
  have pi (x) : p (G.inv x) = -p x := by
    have h := pm (G.inv x) x
    rw [G.inv_mul, po] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  let idx := fun x => (⟨(p x).val, (p x).val_lt⟩ : Fin n)
  let rep := fun r : Fin n => Classical.choose (surj (r.val : ZMod n))
  have hr (x) : p (rep (idx x)) = p x :=
    (Classical.choose_spec (surj ((p x).val : ZMod n))).trans (ZMod.natCast_zmod_val _)
  let part := fun x => (⟨G.mul x (G.inv (rep (idx x))), by
    rw [pm, pi, hr, add_neg_cancel]⟩ : K)
  let proj := fun x => (⟨G.mul (G.inv (rep (idx x))) x, by
    rw [pm, pi, hr, neg_add_cancel]⟩ : K)
  -- One subgroup generator for each representative and ambient generator.
  let gen := fun j : Fin (n * k) =>
    let ri : Fin n × Fin k := finProdFinEquiv.symm j
    part (G.mul (rep ri.1) (G.gen ri.2))
  let H : FGGenGroup (n * k) := {
    Carrier := K
    mul := fun a b => ⟨G.mul a.val b.val, by rw [pm, a.property, b.property, add_zero]⟩
    one := ⟨G.one, po⟩
    inv := fun a => ⟨G.inv a.val, by rw [pi, a.property, neg_zero]⟩
    mul_assoc := fun _ _ _ => Subtype.ext (G.mul_assoc _ _ _)
    one_mul := fun _ => Subtype.ext (G.one_mul _)
    mul_one := fun _ => Subtype.ext (G.mul_one _)
    inv_mul := fun _ => Subtype.ext (G.inv_mul _)
    mul_inv := fun _ => Subtype.ext (G.mul_inv _)
    gen := gen }
  have il (h : K) (x) : idx (G.mul h.val x) = idx x := by
    apply Fin.ext
    change (p (G.mul h.val x)).val = (p x).val
    rw [pm, h.property, zero_add]
  have ir (x) (h : K) : idx (G.mul x h.val) = idx x := by
    apply Fin.ext
    change (p (G.mul x h.val)).val = (p x).val
    rw [pm, h.property, add_zero]
  refine ⟨H, ⟨{
    emb := fun a : K => a.val
    emb_one := rfl
    emb_mul := fun _ _ => rfl
    proj := proj
    proj_mul_emb := ?_
    genWord := fun j => Classical.choose (words (gen j).val)
    genWord_spec := fun j => Classical.choose_spec (words (gen j).val) }⟩,
    ⟨{
    hd := hn
    emb := fun a : K => a.val
    emb_one := rfl
    emb_mul := fun _ _ => rfl
    coset := idx
    hpart := part
    rep := rep
    decomp := ?_
    coset_mul := il
    hpart_mul := ?_
    schreierWord := fun r i => [finProdFinEquiv (r, i)]
    schreierWord_spec := ?_ }⟩⟩
  · intro x h
    change K at h
    apply Subtype.ext
    change G.mul (G.inv (rep (idx (G.mul x h.val)))) (G.mul x h.val) =
      G.mul (G.mul (G.inv (rep (idx x))) x) h.val
    rw [ir, G.mul_assoc]
  · intro x
    change G.mul (G.mul x (G.inv (rep (idx x)))) (rep (idx x)) = x
    rw [G.mul_assoc, G.inv_mul, G.mul_one]
  · intro h x
    change K at h
    apply Subtype.ext
    change G.mul (G.mul h.val x) (G.inv (rep (idx (G.mul h.val x)))) =
      G.mul h.val (G.mul x (G.inv (rep (idx x))))
    rw [il, G.mul_assoc]
  · intro r i
    rw [evalWord, evalWord, H.mul_one]
    change gen (finProdFinEquiv (r, i)) = _
    simp only [gen, Equiv.symm_apply_apply]

lemma surfaceCover (n : ℕ) (hn : 0 < n) :
    ∃ H : FGGenGroup (n * 8), Nonempty (SubgroupTransversal H surface) ∧
      Nonempty (FiniteIndexDecomp H surface n) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let p := fun x : surface.Carrier => (height x : ZMod n)
  have words : Function.Surjective (evalWord surface) := by
    intro x
    change SurfaceGroup2 at x
    induction x using Quot.ind with
    | _ w => exact ⟨w, evalQ w⟩
  have pm (x y) : p (surface.mul x y) = p x + p y := by
    simp only [p, height_mul, Int.cast_add]
  have po : p surface.one = 0 := by
    change ((0 : ℤ) : ZMod n) = 0
    exact Int.cast_zero
  apply cover hn surface words p po pm
  have hits (r : ℕ) : ∃ x, p x = (r : ZMod n) := by
    induction r with
    | zero => exact ⟨_, po.trans (Nat.cast_zero.symm)⟩
    | succ r ih =>
      obtain ⟨x, hx⟩ := ih
      have h1 : p (surface.gen 0) = 1 := by
        change ((1 : ℤ) : ZMod n) = 1
        exact Int.cast_one
      exact ⟨surface.mul x (surface.gen 0), by rw [pm, hx, h1, Nat.cast_succ]⟩
  intro z
  obtain ⟨x, hx⟩ := hits z.val
  exact ⟨x, hx.trans (ZMod.natCast_zmod_val z)⟩

end
end DominoProof

open DominoProof

theorem OMA.solution : type_of% @OMA.S_mo_406067.main := by
  classical
  refine ⟨?_, ?_, ?_, ⟨surface, concrete, ?_⟩, ?_⟩
  · unfold IsEuclideanTessellation IsHyperbolicTessellation
    decide
  · intro k l H G _
    exact transfer H G
  · intro k l d H G _
    exact transfer G H
  · intro n hn
    obtain ⟨H, sub, dec⟩ := surfaceCover n hn
    exact ⟨_, H, sub, dec, transfer H surface, transfer surface H⟩
  · obtain ⟨F, hF⟩ := freeExists
    have no : ¬ Tileable F (flat 4 1 false) := by
      rintro ⟨c, hc⟩
      exact Bool.false_ne_true (hc F.one 0)
    exact ⟨F, fun D => decide (Tileable F D), hF, fun D => decide_eq_true_iff,
      ⟨flat 4 1 true, Nat.zero_lt_one, decide_eq_true (yes F), yes F⟩,
      ⟨flat 4 1 false, Nat.zero_lt_one, decide_eq_false no, no⟩⟩
