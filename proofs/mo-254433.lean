import OMAStatements.S_mo_254433

namespace OMA.S_mo_254433.Proof

private theorem galoisAbHom_ext {G : GaloisGroup} {M N : GaloisAbModule G}
    {f g : GaloisAbHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk fFun f0 fAdd fAct =>
    cases g with
    | mk gFun g0 gAdd gAct =>
      have hfun : fFun = gFun := funext h
      subst hfun
      rfl

private theorem add_zero {G : GaloisGroup} (M : GaloisAbModule G) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem nsmul_add {G : GaloisGroup} (M : GaloisAbModule G) (a b : Nat) (x : M.Carrier) :
    nsmul M (a + b) x = M.add (nsmul M a x) (nsmul M b x) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    exact (add_zero M (nsmul M a x)).symm
  | succ b ih =>
    rw [Nat.add_succ]
    change M.add (nsmul M (a + b) x) x = M.add (nsmul M a x) (M.add (nsmul M b x) x)
    rw [ih, M.add_assoc]

private theorem nsmul_mul {G : GaloisGroup} (M : GaloisAbModule G) (a b : Nat) (x : M.Carrier) :
    nsmul M (a * b) x = nsmul M b (nsmul M a x) := by
  induction b with
  | zero =>
    rfl
  | succ b ih =>
    rw [Nat.mul_succ, nsmul_add, ih]
    rfl

private theorem tateModule_nsmul_val {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p)
    (k : Nat) (x : (tateModule A).Carrier) (n : Nat) :
    (nsmul (tateModule A) k x).1 n = nsmul (A.level n) k (x.1 n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (A.level n).add ((nsmul (tateModule A) k x).1 n) (x.1 n) =
      (A.level n).add (nsmul (A.level n) k (x.1 n)) (x.1 n)
    rw [ih]

private theorem tateModule_p_torsion_free {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p)
    (x : (tateModule A).Carrier)
    (hx : nsmul (tateModule A) p x = (tateModule A).zero) :
    x = (tateModule A).zero := by
  apply Subtype.ext
  funext n
  apply A.incl_inj n
  rw [← x.2 n, A.incl_proj n (x.1 (n + 1)), ← tateModule_nsmul_val A p x (n + 1), hx]
  exact ((A.incl n).map_zero).symm

private theorem tateModule_pow_torsion_free {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p)
    (m : Nat) (x : (tateModule A).Carrier)
    (hx : nsmul (tateModule A) (p ^ m) x = (tateModule A).zero) :
    x = (tateModule A).zero := by
  induction m with
  | zero =>
    change (tateModule A).add (tateModule A).zero x = (tateModule A).zero at hx
    rw [(tateModule A).zero_add] at hx
    exact hx
  | succ m ih =>
    have h1 : nsmul (tateModule A) p (nsmul (tateModule A) (p ^ m) x) = (tateModule A).zero := by
      rw [← nsmul_mul]
      exact hx
    exact ih (tateModule_p_torsion_free A _ h1)

end OMA.S_mo_254433.Proof

theorem OMA.solution : type_of% @OMA.S_mo_254433.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G p A
    apply OMA.S_mo_254433.Proof.galoisAbHom_ext
    intro x
    exact Subtype.ext rfl
  · intro G p A B C ψ φ
    apply OMA.S_mo_254433.Proof.galoisAbHom_ext
    intro x
    exact Subtype.ext rfl
  · intro G p A B e
    refine ⟨{
      toHom := OMA.S_mo_254433.tateMap e.toHom
      invHom := OMA.S_mo_254433.tateMap e.invHom
      left_inv := fun x => Subtype.ext (funext fun n => e.left_inv n (x.1 n))
      right_inv := fun y => Subtype.ext (funext fun n => e.right_inv n (y.1 n))
    }, rfl, rfl⟩
  · intro G p A m x hx
    exact OMA.S_mo_254433.Proof.tateModule_pow_torsion_free A m x hx
  · intro G p A B φ n x
    refine ⟨?_, rfl⟩
    change (OMA.S_mo_254433.nsmul (OMA.S_mo_254433.tateModule A) (p ^ n) x).1 n = (A.level n).zero
    rw [OMA.S_mo_254433.Proof.tateModule_nsmul_val]
    exact A.killed_by_pow n (x.1 n)
