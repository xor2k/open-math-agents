import OMAStatements.S_arxiv_2107_09272
import Mathlib

open OMA.S_arxiv_2107_09272

namespace OMA.Arxiv210709272

theorem extendOrderIsos {A : Type*} [LinearOrder A] (d : A ≃o ℚ) :
    ∃ (E : (A ≃o A) → ℝ ≃o ℝ),
      (∀ (f : A ≃o A) (a : A), E f (d a : ℝ) = (d (f a) : ℝ)) ∧
      (∀ x, E (OrderIso.refl A) x = x) ∧
      ∀ (f g : A ≃o A) (x : ℝ), E (g.trans f) x = E f (E g x) := by
  let p : A → ℝ := fun a => (d a : ℝ)
  have pd (q : ℚ) : p (d.symm q) = (q : ℝ) := by simp [p]
  have hp : StrictMono p := by
    intro a b hab
    exact Rat.cast_lt.mpr (d.strictMono hab)
  have p_between {x y : ℝ} (h : x < y) : ∃ a : A, x < p a ∧ p a < y := by
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
    exact ⟨d.symm q, by simpa only [pd] using hq₁, by simpa only [pd] using hq₂⟩
  have cut_le {x y : ℝ} (h : ∀ a, p a < x → p a < y) : x ≤ y := by
    by_contra! hxy
    obtain ⟨a, ha₁, ha₂⟩ := p_between hxy
    exact (lt_asymm ha₁) (h a ha₂)
  have cut_eq {x y : ℝ} (h : ∀ a, p a < x ↔ p a < y) : x = y :=
    le_antisymm (cut_le fun a => (h a).mp) (cut_le fun a => (h a).mpr)
  let S (f : A ≃o A) (x : ℝ) : Set ℝ := {r | ∃ a : A, p a < x ∧ r = p (f a)}
  let F (f : A ≃o A) (x : ℝ) : ℝ := sSup (S f x)
  have S_nonempty (f : A ≃o A) (x : ℝ) : (S f x).Nonempty := by
    obtain ⟨y, hy⟩ := exists_lt x
    obtain ⟨a, _, ha⟩ := p_between hy
    exact ⟨p (f a), a, ha, rfl⟩
  have S_bdd (f : A ≃o A) (x : ℝ) : BddAbove (S f x) := by
    obtain ⟨y, hy⟩ := exists_gt x
    obtain ⟨a, ha, _⟩ := p_between hy
    refine ⟨p (f a), ?_⟩
    rintro r ⟨b, hb, rfl⟩
    exact (hp (f.strictMono (hp.lt_iff_lt.mp (hb.trans ha)))).le
  have F_lt (f : A ≃o A) (a : A) (x : ℝ) : p (f a) < F f x ↔ p a < x := by
    constructor
    · intro h
      by_contra! hxa
      have hh : F f x ≤ p (f a) := by
        apply csSup_le (S_nonempty f x)
        rintro r ⟨b, hb, rfl⟩
        exact (hp (f.strictMono (hp.lt_iff_lt.mp (hb.trans_le hxa)))).le
      exact (not_lt_of_ge hh) h
    · intro h
      obtain ⟨b, hab, hbx⟩ := p_between h
      have hbf : p (f b) ≤ F f x :=
        le_csSup (S_bdd f x) (show p (f b) ∈ S f x from ⟨b, hbx, rfl⟩)
      exact (hp (f.strictMono (hp.lt_iff_lt.mp hab))).trans_le hbf
  have F_le (f : A ≃o A) {x y : ℝ} : F f x ≤ F f y ↔ x ≤ y := by
    constructor
    · intro h
      apply cut_le
      intro a ha
      exact (F_lt f a y).mp (((F_lt f a x).mpr ha).trans_le h)
    · intro h
      apply cut_le
      intro a ha
      have hh : p (f (f.symm a)) < F f x := by simpa only [f.apply_symm_apply] using ha
      have hh' := ((F_lt f (f.symm a) x).mp hh).trans_le h
      simpa only [f.apply_symm_apply] using (F_lt f (f.symm a) y).mpr hh'
  have F_inv (f : A ≃o A) (x : ℝ) : F f.symm (F f x) = x := by
    apply cut_eq
    intro a
    simpa only [f.symm_apply_apply] using (F_lt f.symm (f a) (F f x)).trans (F_lt f a x)
  let E (f : A ≃o A) : ℝ ≃o ℝ :=
    { toFun := F f
      invFun := F f.symm
      left_inv := F_inv f
      right_inv := by intro x; simpa only [OrderIso.symm_symm] using F_inv f.symm x
      map_rel_iff' := F_le f }
  refine ⟨E, ?_, ?_, ?_⟩
  · intro f a
    change F f (p a) = p (f a)
    apply cut_eq
    intro b
    obtain ⟨c, rfl⟩ := f.surjective b
    exact (F_lt f c (p a)).trans (by rw [hp.lt_iff_lt, hp.lt_iff_lt, f.lt_iff_lt])
  · intro x
    change F (OrderIso.refl A) x = x
    apply cut_eq
    intro a
    exact F_lt (OrderIso.refl A) a x
  · intro f g x
    change F (g.trans f) x = F f (F g x)
    apply cut_eq
    intro b
    obtain ⟨a, rfl⟩ := (g.trans f).surjective b
    exact (F_lt (g.trans f) a x).trans
      (((F_lt f (g a) (F g x)).trans (F_lt g a x)).symm)

end OMA.Arxiv210709272

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09272.main := by
  classical
  intro G _ _ _ hm
  let A := Lex (G × ℚ)
  let : Countable A := inferInstanceAs (Countable (G × ℚ))
  let d : A ≃o ℚ := Classical.choice (Order.iso_of_countable_dense A ℚ)
  obtain ⟨E, E_point, E_one, E_mul⟩ := OMA.Arxiv210709272.extendOrderIsos d
  let L (g : G) : A ≃o A :=
    { toFun := fun a => toLex (g * (ofLex a).1, (ofLex a).2)
      invFun := fun a => toLex (g⁻¹ * (ofLex a).1, (ofLex a).2)
      left_inv := by
        intro a
        change toLex (g⁻¹ * (g * (ofLex a).1), (ofLex a).2) = a
        simp [← mul_assoc]
      right_inv := by
        intro a
        change toLex (g * (g⁻¹ * (ofLex a).1), (ofLex a).2) = a
        simp [← mul_assoc]
      map_rel_iff' := by
        intro a b
        change toLex (g * (ofLex a).1, (ofLex a).2) ≤
          toLex (g * (ofLex b).1, (ofLex b).2) ↔ toLex (ofLex a) ≤ toLex (ofLex b)
        simp only [Prod.Lex.toLex_le_toLex, (hm g).lt_iff_lt, (hm g).injective.eq_iff] }
  have L_one : L 1 = OrderIso.refl A := by
    apply OrderIso.ext
    funext a
    change toLex (1 * (ofLex a).1, (ofLex a).2) = a
    simp
  have L_mul (g h : G) : L (g * h) = (L h).trans (L g) := by
    apply OrderIso.ext
    funext a
    change toLex ((g * h) * (ofLex a).1, (ofLex a).2) =
      toLex (g * (h * (ofLex a).1), (ofLex a).2)
    rw [mul_assoc]
  let a₀ : A := toLex ((1 : G), (0 : ℚ))
  let N : ℝ := (d a₀ : ℝ)
  have orbit (g : G) : E (L g) N = (d (toLex (g, (0 : ℚ))) : ℝ) := by
    rw [show N = (d a₀ : ℝ) from rfl, E_point]
    change (d (toLex (g * 1, (0 : ℚ))) : ℝ) = _
    rw [mul_one]
  have orbit_lt (g h : G) : E (L g) N < E (L h) N ↔ g < h := by
    rw [orbit, orbit, Rat.cast_lt, d.lt_iff_lt, Prod.Lex.toLex_lt_toLex]
    simp
  refine ⟨fun g => E (L g), N, ?_, ?_, ?_, orbit_lt⟩
  · intro g h hgh
    apply le_antisymm
    · exact le_of_not_gt fun hlt =>
        (lt_irrefl (E (L g) N)) (by simpa only [hgh] using (orbit_lt h g).mpr hlt)
    · exact le_of_not_gt fun hlt =>
        (lt_irrefl (E (L h) N)) (by simpa only [hgh] using (orbit_lt g h).mpr hlt)
  · intro x
    change E (L 1) x = x
    rw [L_one, E_one]
  · intro g h x
    change E (L (g * h)) x = E (L g) (E (L h) x)
    rw [L_mul, E_mul]
