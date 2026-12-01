import OMAStatements.S_mo_429864
import Mathlib

namespace OMA.P_mo_429864

open CategoryTheory

/-- There is a zero arrow between any two integers and two additional arrows
from each integer to its successor. -/
private inductive Hom (a b : ℤ)
  | zero
  | ident (h : a = b)
  | step (h : a + 1 = b) (color : Bool)

private def Hom.comp {a b c : ℤ} : Hom a b → Hom b c → Hom a c
  | .ident h, .ident h' => .ident (h.trans h')
  | .ident h, .step h' k => .step (by omega) k
  | .step h k, .ident h' => .step (h.trans h') k
  | _, _ => .zero

local instance intCategory : Category.{0} ℤ where
  Hom := Hom
  id _ := .ident rfl
  comp := Hom.comp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private abbrev zero {a b : ℤ} : a ⟶ b := Hom.zero

private lemma comp_zero {a b c : ℤ} (f : a ⟶ b) : f ≫ (zero : b ⟶ c) = zero := by
  change Hom a b at f
  cases f <;> rfl

private lemma zero_comp {a b c : ℤ} (f : b ⟶ c) : (zero : a ⟶ b) ≫ f = zero := by
  change Hom b c at f
  cases f <;> rfl

/-- The nonidentity arrows in the class determined by `S` have source in
`S` and target in the translate of `S` by one. -/
private def morphisms (S : Set ℤ) : MorphismProperty ℤ := fun a b f =>
  match f with
  | Hom.ident _ => True
  | _ => a ∈ S ∧ b - 1 ∈ S

private lemma zero_mem {S : Set ℤ} {c : ℤ} (hc : c ∈ S) :
    morphisms S (zero : c ⟶ c + 1) :=
  ⟨hc, by simpa only [add_sub_cancel_right] using hc⟩

private lemma factor_top {a b c d : ℤ} {f : a ⟶ b}
    (h : HasLiftingProperty f (zero : c ⟶ d)) (u : a ⟶ c) :
    ∃ l : b ⟶ c, f ≫ l = u := by
  let sq : CommSq u f (zero : c ⟶ d) zero := ⟨by rw [comp_zero, comp_zero]⟩
  obtain ⟨⟨l⟩⟩ := h.sq_hasLift sq
  exact ⟨l.l, l.fac_left⟩

private lemma zero_bottom {a b c d : ℤ}
    (h : HasLiftingProperty (zero : a ⟶ b) (zero : c ⟶ d)) (v : b ⟶ d) :
    v = zero := by
  let sq : CommSq (zero : a ⟶ c) (zero : a ⟶ b) (zero : c ⟶ d) v :=
    ⟨by rw [zero_comp, zero_comp]⟩
  obtain ⟨⟨l⟩⟩ := h.sq_hasLift sq
  exact l.fac_right.symm.trans (comp_zero l.l)

/-- If the endpoints exclude all nonzero horizontal arrows in a commutative
square, the zero arrow fills the square. A bottom identity is also excluded
when the left arrow is nonzero and the top arrow is zero. -/
private lemma lifts_of_cut {S : Set ℤ} {a b : ℤ} {f : a ⟶ b}
    (ha : a ∉ S) (ha' : a + 1 ∉ S) (hb : b ∉ S)
    (hid : b - 1 ∉ S ∨ f ≠ zero) :
    (morphisms S).llp f := by
  intro c d g hg
  have lift_nonidentity {g : c ⟶ d} (hc : c ∈ S) (hd : d - 1 ∈ S) :
      HasLiftingProperty f g := by
    constructor
    intro u v sq
    have hu : u = zero := by
      change Hom a c at u
      cases u with
      | zero => rfl
      | ident h => exact (ha (h.symm ▸ hc)).elim
      | step h _ => exact (ha' (h.symm ▸ hc)).elim
    have hv : v = zero := by
      change Hom b d at v
      cases v with
      | zero => rfl
      | ident h =>
        rcases hid with hS | hf
        · exact (hS (by simpa only [← h] using hd)).elim
        · subst d
          have w := sq.w
          rw [hu, zero_comp] at w
          change zero = f ≫ 𝟙 b at w
          exact (hf (by simpa only [Category.comp_id] using w.symm)).elim
      | step h _ =>
        have he : d - 1 = b := by omega
        exact (hb (he ▸ hd)).elim
    exact CommSq.HasLift.mk'
      { l := zero
        fac_left := (comp_zero f).trans hu.symm
        fac_right := (zero_comp g).trans hv.symm }
  change Hom c d at g
  cases g with
  | zero => exact lift_nonidentity hg.1 hg.2
  | ident h =>
    subst d
    change HasLiftingProperty f (𝟙 c)
    infer_instance
  | step _ _ => exact lift_nonidentity hg.1 hg.2

private lemma zero_llp_iff {S : Set ℤ} {a b : ℤ} :
    (morphisms S).llp (zero : a ⟶ b) ↔
      (a ∉ S ∧ a + 1 ∉ S) ∧ (b - 1 ∉ S ∧ b ∉ S) := by
  constructor
  · intro h
    have top {c : ℤ} (hc : c ∈ S) (u : a ⟶ c) : u = zero := by
      obtain ⟨l, hl⟩ := factor_top (h _ (zero_mem hc)) u
      exact hl.symm.trans (zero_comp l)
    have bottom {d : ℤ} (hd : d - 1 ∈ S) (v : b ⟶ d) : v = zero :=
      zero_bottom (h (zero : d - 1 ⟶ d) ⟨hd, hd⟩) v
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro ha
      cases top ha (Hom.ident rfl)
    · intro ha'
      cases top ha' (Hom.step rfl false)
    · intro hb
      cases bottom hb (Hom.ident rfl)
    · intro hb
      have hb' : (b + 1) - 1 ∈ S := by simpa only [add_sub_cancel_right] using hb
      cases bottom hb' (Hom.step rfl false)
  · rintro ⟨⟨ha, ha'⟩, hb', hb⟩
    exact lifts_of_cut ha ha' hb (Or.inl hb')

private lemma step_llp_iff {S : Set ℤ} {a b : ℤ} (e : a + 1 = b) (k : Bool) :
    (morphisms S).llp (Hom.step e k : a ⟶ b) ↔ a ∉ S ∧ a + 1 ∉ S := by
  subst b
  constructor
  · intro h
    constructor
    · intro ha
      obtain ⟨l, hl⟩ := factor_top (h _ (zero_mem ha)) (Hom.ident rfl)
      change Hom (a + 1) a at l
      change Hom.comp (Hom.step rfl k) l = _ at hl
      cases l <;> cases hl
    · intro ha'
      obtain ⟨l, hl⟩ := factor_top (h _ (zero_mem ha')) (Hom.step rfl (!k))
      change Hom (a + 1) (a + 1) at l
      change Hom.comp (Hom.step rfl k) l = _ at hl
      cases k <;> cases l <;> cases hl
  · rintro ⟨ha, ha'⟩
    exact lifts_of_cut ha ha' ha' (Or.inr (by intro h; cases h))

private def nextCut (S : Set ℤ) : Set ℤ := {a | a ∉ S ∧ a + 1 ∉ S}

private lemma morphisms_llp (S : Set ℤ) : (morphisms S).llp = morphisms (nextCut S) := by
  apply MorphismProperty.ext
  intro a b f
  change Hom a b at f
  cases f with
  | zero =>
    change (morphisms S).llp zero ↔
      (a ∉ S ∧ a + 1 ∉ S) ∧ (b - 1 ∉ S ∧ (b - 1) + 1 ∉ S)
    rw [zero_llp_iff, sub_add_cancel]
  | ident h =>
    subst b
    change (morphisms S).llp (𝟙 a) ↔ True
    exact iff_true_intro ((morphisms S).llp_of_isIso _)
  | step h k =>
    subst b
    change (morphisms S).llp (Hom.step rfl k : a ⟶ a + 1) ↔
      (a ∉ S ∧ a + 1 ∉ S) ∧ ((a + 1) - 1 ∉ S ∧ (a + 1) - 1 + 1 ∉ S)
    rw [step_llp_iff, add_sub_cancel_right, and_self]

private lemma morphisms_injective : Function.Injective morphisms := by
  intro S T h
  ext i
  have hi := congrArg (fun W : MorphismProperty ℤ =>
    W (Hom.step rfl false : i ⟶ i + 1)) h
  change (i ∈ S ∧ i + 1 - 1 ∈ S) = (i ∈ T ∧ i + 1 - 1 ∈ T) at hi
  simpa only [add_sub_cancel_right, and_self] using iff_of_eq hi

private abbrev upper (t : ℤ) := morphisms (Set.Ici t)
private abbrev lower (t : ℤ) := morphisms (Set.Iio t)

private lemma llp_upper (t : ℤ) : (upper t).llp = lower (t - 1) := by
  rw [upper, morphisms_llp]
  apply congrArg morphisms
  ext i
  change (¬ t ≤ i ∧ ¬ t ≤ i + 1) ↔ i < t - 1
  omega

private lemma llp_lower (t : ℤ) : (lower t).llp = upper t := by
  rw [lower, morphisms_llp]
  apply congrArg morphisms
  ext i
  change (¬ i < t ∧ ¬ i + 1 < t) ↔ t ≤ i
  omega

private lemma upper_injective : Function.Injective upper :=
  fun _ _ h => Set.Ici_injective (morphisms_injective h)

private lemma lower_injective : Function.Injective lower := by
  intro a b h
  apply Set.Ici_injective (α := ℤ)
  simpa only [Set.compl_Iio] using
    congrArg (fun S : Set ℤ => Sᶜ) (morphisms_injective h)

private lemma upper_ne_lower (a b : ℤ) : upper a ≠ lower b := by
  intro h
  have h' := Set.ext_iff.mp (morphisms_injective h) (max a b)
  exact (not_lt_of_ge (le_max_right a b)) (h'.mp (le_max_left a b))

/-- Starting at the upper cut at zero, the direction reverses each time and
the boundary decreases by one every two iterations. -/
private lemma iterates (n : ℕ) :
    MorphismProperty.llp^[2 * n] (upper 0) = upper (-(n : ℤ)) ∧
    MorphismProperty.llp^[2 * n + 1] (upper 0) = lower (-(n : ℤ) - 1) := by
  induction n with
  | zero => exact ⟨rfl, llp_upper 0⟩
  | succ n ih =>
    have h : MorphismProperty.llp^[2 * (n + 1)] (upper 0) = upper (-((n + 1 : ℕ) : ℤ)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        Function.iterate_succ_apply', ih.2, llp_lower]
      exact congrArg upper (by omega)
    refine ⟨h, ?_⟩
    rw [Function.iterate_succ_apply', h]
    exact llp_upper _

private lemma even_or_odd (n : ℕ) : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 :=
  ⟨n / 2, by omega⟩

private lemma iterates_injective :
    Function.Injective (fun n : ℕ => MorphismProperty.llp^[n] (upper 0)) := by
  intro m n h
  change MorphismProperty.llp^[m] (upper 0) = MorphismProperty.llp^[n] (upper 0) at h
  obtain ⟨i, rfl | rfl⟩ := even_or_odd m <;> obtain ⟨j, rfl | rfl⟩ := even_or_odd n
  · rw [(iterates i).1, (iterates j).1] at h
    have := upper_injective h
    omega
  · rw [(iterates i).1, (iterates j).2] at h
    exact (upper_ne_lower _ _ h).elim
  · rw [(iterates i).2, (iterates j).1] at h
    exact (upper_ne_lower _ _ h.symm).elim
  · rw [(iterates i).2, (iterates j).2] at h
    have := lower_injective h
    omega

end OMA.P_mo_429864

open OMA.P_mo_429864 in
theorem OMA.solution : type_of% @OMA.S_mo_429864.main := by
  refine ⟨ℤ, intCategory, upper 0, ?_⟩
  intro m n h
  exact Nat.succ.inj (iterates_injective h)
