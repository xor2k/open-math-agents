import OMAStatements.S_arxiv_2301_05329

open scoped BigOperators

private lemma stdAddChar_scaled {d N k : ℕ} [NeZero d] [NeZero N]
    (h : N = d * k) (hk : k ≠ 0) (x : ZMod d) :
    ZMod.stdAddChar ((k : ZMod N) * (x.val : ZMod N)) = ZMod.stdAddChar x := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul]
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  congr 1
  rw [show (N : ℂ) = (d : ℂ) * (k : ℂ) by exact_mod_cast h]
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  push_cast
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_05329.main := by
  classical
  intro m n _ _ _ h χ₁ χ₂ χ _ _ _ hprod
  let crt := ZMod.chineseRemainder h
  -- The parametrization n x + m y has CRT coordinates (n x, m y).
  let e : ZMod m × ZMod n ≃ ZMod (m * n) :=
    ((ZMod.unitOfCoprime n h.symm).mulLeft.prodCongr
      (ZMod.unitOfCoprime m h).mulLeft).trans crt.symm.toEquiv
  have hcrt (p : ZMod m × ZMod n) :
      crt (e p) = ((n : ZMod m) * p.1, (m : ZMod n) * p.2) :=
    crt.apply_symm_apply _
  have he (p : ZMod m × ZMod n) :
      e p = (n : ZMod (m * n)) * (p.1.val : ZMod (m * n)) +
        (m : ZMod (m * n)) * (p.2.val : ZMod (m * n)) := by
    apply crt.injective
    rw [hcrt]
    simp only [map_add, map_mul, map_natCast, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, ZMod.natCast_self,
      ZMod.natCast_zmod_val, zero_mul, zero_add, add_zero, and_self]
  unfold gaussSum
  calc
    _ = ∑ p : ZMod m × ZMod n, χ (e p) * ZMod.stdAddChar (e p) :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = ∑ p : ZMod m × ZMod n, (χ₂ (m : ZMod n) * χ₁ (n : ZMod m)) *
          ((χ₁ p.1 * ZMod.stdAddChar p.1) * (χ₂ p.2 * ZMod.stdAddChar p.2)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [hprod, hcrt p, he p, AddChar.map_add_eq_mul,
        stdAddChar_scaled rfl (NeZero.ne n),
        stdAddChar_scaled (mul_comm m n) (NeZero.ne m), map_mul, map_mul]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      dsimp only
      rw [← Fintype.sum_mul_sum]
      exact (mul_assoc _ _ _).symm
