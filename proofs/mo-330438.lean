import OMAStatements.S_mo_330438

open OMA.S_mo_330438

theorem OMA.solution : type_of% @OMA.S_mo_330438.main := by
  intro R A _ _ _ P n x hfree I hx hclosed hmin
  obtain ⟨f, ⟨hf, hbr⟩, _⟩ := hfree.2 R (zeroPoisson R) (fun _ => 0)
  have hfbr (a b : A) : f (P.bracket a b) = 0 := hbr a b
  have hker : I ≤ RingHom.ker f.toRingHom := by
    apply hmin
    · intro i
      exact hf i
    · intro a _ b
      exact hfbr a b
  have hscalar (r : R) (b : A) : P.bracket (algebraMap R A r) b = 0 := by
    have h := P.leibniz b 1 1
    simp only [mul_one, one_mul] at h
    have hb : P.bracket b 1 = 0 := by
      linear_combination -h
    rw [Algebra.algebraMap_eq_smul_one, P.smul_left, P.skew 1 b, hb, neg_zero,
      smul_zero]
  let q : A →ₐ[R] A ⧸ I := Ideal.Quotient.mkₐ R I
  let g : R →ₐ[R] A ⧸ I := Algebra.ofId R (A ⧸ I)
  let S : Subalgebra R A :=
    { carrier := {a | q a = g (f a)}
      zero_mem' := by
        change q 0 = g (f 0)
        simp
      one_mem' := by
        change q 1 = g (f 1)
        simp
      add_mem' := by
        intro a b ha hb
        change q a = g (f a) at ha
        change q b = g (f b) at hb
        change q (a + b) = g (f (a + b))
        simp only [map_add, ha, hb]
      mul_mem' := by
        intro a b ha hb
        change q a = g (f a) at ha
        change q b = g (f b) at hb
        change q (a * b) = g (f (a * b))
        simp only [map_mul, ha, hb]
      algebraMap_mem' := by
        intro r
        change q (algebraMap R A r) = g (f (algebraMap R A r))
        rw [q.commutes, f.commutes]
        rfl }
  have hbr_mem (a : A) (ha : a ∈ S) (b : A) : P.bracket a b ∈ I := by
    change q a = g (f a) at ha
    have hd : a - algebraMap R A (f a) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (a - algebraMap R A (f a)) = 0
      rw [map_sub, q.commutes, ha]
      exact sub_self _
    have he := P.add_left (a - algebraMap R A (f a)) (algebraMap R A (f a)) b
    rw [sub_add_cancel, hscalar, add_zero] at he
    rw [he]
    exact hclosed _ hd _
  have hall : ∀ a : A, q a = g (f a) := by
    apply hfree.1 S
    · intro i
      change q (x i) = g (f (x i))
      rw [hf, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hx i)
    · intro a ha b _
      change q (P.bracket a b) = g (f (P.bracket a b))
      rw [hfbr, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hbr_mem a ha b)
  let F : (A ⧸ I) →ₐ[R] R := Ideal.Quotient.liftₐ I f (fun a ha => hker ha)
  have hF (a : A) : F (q a) = f a := rfl
  have hright (z : A ⧸ I) : g (F z) = z := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change g (F (q a)) = q a
    rw [hF]
    exact (hall a).symm
  have hleft (r : R) : F (g r) = r := by
    change F (algebraMap R (A ⧸ I) r) = r
    simp
  refine ⟨⟨AlgEquiv.ofBijective F ⟨?_, ?_⟩⟩, ?_⟩
  · intro a b h
    simpa only [hright] using congrArg g h
  · intro r
    exact ⟨g r, hleft r⟩
  · intro a b
    have ha : a ∈ S := hall a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hbr_mem a ha b)
