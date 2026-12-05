import OMAStatements.S_mo_407270

open OMA.S_mo_407270
open CategoryTheory

def mo407270LoopUnits (A : LocalData) : loops A ≃* (H0 A)ˣ :=
  (Aut.unitsEndEquivAut (SingleObj.star (H0 A))).symm.trans
    (Units.mapEquiv (SingleObj.toEnd (H0 A)).symm)

lemma mo407270LoopUnits_val (A : LocalData) (p : loops A) :
    (mo407270LoopUnits A p : H0 A) = underlying A p := by
  rfl

lemma mo407270ClsEq (A : LocalData) (x y : A.Z) :
    cls A x = cls A y ↔ ∃ h : A.M, A.d h = x - y := by
  change cls A x = cls A y ↔ x - y ∈ boundaries A
  exact Ideal.Quotient.eq

theorem OMA.solution : type_of% @OMA.S_mo_407270.main := by
  constructor
  · intro A
    let e := mo407270LoopUnits A
    refine ⟨e, ?_⟩
    intro a
    constructor
    · rintro ⟨p, hp⟩
      let u : (H0 A)ˣ := e p
      have hu : u.val = cls A a := hp
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := boundaries A) u.inv
      have hab : cls A (a * b) = cls A 1 := by
        rw [map_mul, map_one, ← hu, hb]
        exact u.val_inv
      have hba : cls A (b * a) = cls A 1 := by
        rw [map_mul, map_one, hb, ← hu]
        exact u.inv_val
      obtain ⟨h, hh⟩ := (mo407270ClsEq A (a * b) 1).mp hab
      obtain ⟨k, hk⟩ := (mo407270ClsEq A (b * a) 1).mp hba
      exact ⟨b, h, k, hh, hk⟩
    · rintro ⟨b, h, k, hh, hk⟩
      have hab := (mo407270ClsEq A (a * b) 1).mpr ⟨h, hh⟩
      have hba := (mo407270ClsEq A (b * a) 1).mpr ⟨k, hk⟩
      let u : (H0 A)ˣ :=
        ⟨cls A a, cls A b,
          by simpa only [map_mul, map_one] using hab,
          by simpa only [map_mul, map_one] using hba⟩
      refine ⟨e.symm u, ?_⟩
      exact congrArg (fun v : (H0 A)ˣ => v.val) (e.apply_symm_apply u)
  · intro A B f hboundary hsurj
    have hkill : ∀ x : A.Z, x ∈ boundaries A → ((cls B).comp f) x = 0 := by
      intro x hx
      change cls B (f x) = 0
      apply (Ideal.Quotient.eq_zero_iff_mem (I := boundaries B)).mpr
      change ∃ k : B.M, B.d k = f x
      exact (hboundary x).mp hx
    let g : H0 A →+* H0 B :=
      Ideal.Quotient.lift (boundaries A) ((cls B).comp f) hkill
    have hg (x : A.Z) : g (cls A x) = cls B (f x) := by
      rfl
    have hginj : Function.Injective g := by
      intro q r hqr
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := boundaries A) q
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := boundaries A) r
      change g (cls A x) = g (cls A y) at hqr
      simp only [hg] at hqr
      have hdiff := (mo407270ClsEq B (f x) (f y)).mp hqr
      apply (mo407270ClsEq A x y).mpr
      apply (hboundary (x - y)).mpr
      simpa only [map_sub] using hdiff
    have hgsurj : Function.Surjective g := by
      intro q
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := boundaries B) q
      obtain ⟨x, h, hh⟩ := hsurj y
      refine ⟨cls A x, ?_⟩
      rw [hg]
      exact ((mo407270ClsEq B y (f x)).mpr ⟨h, hh⟩).symm
    let G : H0 A ≃* H0 B :=
      MulEquiv.ofBijective g.toMonoidHom ⟨hginj, hgsurj⟩
    let eA := mo407270LoopUnits A
    let eB := mo407270LoopUnits B
    let E : loops A ≃* loops B := (eA.trans (Units.mapEquiv G)).trans eB.symm
    refine ⟨E, ?_⟩
    intro p a hp
    calc
      underlying B (E p) = (eB (E p) : H0 B) :=
        (mo407270LoopUnits_val B (E p)).symm
      _ = (Units.mapEquiv G (eA p) : H0 B) :=
        congrArg (fun v : (H0 B)ˣ => v.val)
          (eB.apply_symm_apply (Units.mapEquiv G (eA p)))
      _ = g (underlying A p) := by rfl
      _ = cls B (f a) := by rw [hp, hg]
