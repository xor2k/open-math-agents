import OMAStatements.S_mo_425323
open OMA.S_mo_425323
open MvPolynomial

noncomputable def omaSegreElt (i j : Bool) : segreRing :=
  ⟨segreMonomial (i, j), Algebra.subset_adjoin (Set.mem_range_self (i, j))⟩

noncomputable def omaLeftPoint : Bool ⊕ Bool → ℂ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

lemma omaSegreEval (p : Ambient) (hp : p ∈ segreRing) :
    eval omaLeftPoint p = eval (fun _ => 0) p := by
  refine Algebra.adjoin_induction
    (p := fun p _ => eval omaLeftPoint p = eval (fun _ => 0) p)
    ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    simp [segreMonomial, omaLeftPoint]
  · intro r
    change eval omaLeftPoint (C r) = eval (fun _ => 0) (C r)
    simp
  · intro x y hx hy hx' hy'
    simp [map_add, hx', hy']
  · intro x y hx hy hx' hy'
    simp [map_mul, hx', hy']

lemma omaSegreUnit (p : segreRing) (hp : IsUnit (p : Ambient)) : IsUnit p := by
  obtain ⟨h₀, hn⟩ := MvPolynomial.isUnit_iff.mp hp
  have he : (p : Ambient) = C (coeff 0 (p : Ambient)) := by
    apply MvPolynomial.ext
    intro d
    by_cases hd : d = 0
    · subst d
      simp
    · have hz := (hn d hd).eq_zero
      simp [coeff_C, Ne.symm hd, hz]
  have hmap : p = algebraMap ℂ segreRing (coeff 0 (p : Ambient)) := Subtype.ext he
  rw [hmap]
  exact h₀.map _

lemma omaSegreFactor (a b : segreRing)
    (h : (omaSegreElt false false : Ambient) = (a : Ambient) * (b : Ambient))
    (ha : (X (Sum.inl false) : Ambient) ∣ (a : Ambient)) : IsUnit b := by
  obtain ⟨q, hq⟩ := ha
  have hc : (X (Sum.inr false) : Ambient) = q * (b : Ambient) := by
    apply mul_left_cancel₀ (a := (X (Sum.inl false) : Ambient)) (X_ne_zero _)
    change (omaSegreElt false false : Ambient) = _
    rw [h, hq, mul_assoc]
  have hirr : Irreducible (X (Sum.inr false) : Ambient) := X_prime.irreducible
  rcases hirr.isUnit_or_isUnit hc with hu | hu
  · have he := omaSegreEval (a : Ambient) a.property
    rw [hq] at he
    simp [omaLeftPoint] at he
    exact False.elim ((hu.map (eval omaLeftPoint)).ne_zero he)
  · exact omaSegreUnit b hu

lemma omaSegreIrreducible : Irreducible (omaSegreElt false false) := by
  constructor
  · intro h
    have hu := (h.map segreRing.val).map (eval (fun _ => 0))
    exact hu.ne_zero (by simp [omaSegreElt, segreMonomial])
  · intro a b h
    have hab : (omaSegreElt false false : Ambient) = (a : Ambient) * (b : Ambient) :=
      congrArg Subtype.val h
    have hdvd : (X (Sum.inl false) : Ambient) ∣ (a : Ambient) * (b : Ambient) :=
      ⟨X (Sum.inr false), hab.symm⟩
    rcases X_prime.dvd_or_dvd hdvd with ha | hb
    · exact Or.inr (omaSegreFactor a b hab ha)
    · exact Or.inl (omaSegreFactor b a (hab.trans (mul_comm _ _)) hb)

lemma omaSegreEvalNotDvd {a b : segreRing} (v : Bool ⊕ Bool → ℂ)
    (ha : eval v (a : Ambient) = 0) (hb : eval v (b : Ambient) ≠ 0) :
    ¬ a ∣ b := by
  rintro ⟨c, hc⟩
  have hd : (b : Ambient) = (a : Ambient) * (c : Ambient) := congrArg Subtype.val hc
  exact hb (by rw [hd, map_mul, ha, zero_mul])

theorem OMA.solution : type_of% @OMA.S_mo_425323.main := by
  intro h
  have hp := (@UniqueFactorizationMonoid.irreducible_iff_prime _ _ h _).mp
    omaSegreIrreducible
  have hm : omaSegreElt false false * omaSegreElt true true =
      omaSegreElt false true * omaSegreElt true false := by
    apply Subtype.ext
    change (X (Sum.inl false) * X (Sum.inr false) : Ambient) *
        (X (Sum.inl true) * X (Sum.inr true)) =
      (X (Sum.inl false) * X (Sum.inr true)) * (X (Sum.inl true) * X (Sum.inr false))
    ac_rfl
  rcases hp.dvd_or_dvd ⟨omaSegreElt true true, hm.symm⟩ with hl | hr
  · refine (omaSegreEvalNotDvd
      (Sum.elim (fun _ => 1) (fun j => if j then 1 else 0)) ?_ ?_) hl
    · simp [omaSegreElt, segreMonomial]
    · simp [omaSegreElt, segreMonomial]
  · refine (omaSegreEvalNotDvd
      (Sum.elim (fun i => if i then 1 else 0) (fun _ => 1)) ?_ ?_) hr
    · simp [omaSegreElt, segreMonomial]
    · simp [omaSegreElt, segreMonomial]
