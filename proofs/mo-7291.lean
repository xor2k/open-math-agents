import OMAStatements.S_mo_7291
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

namespace BlockProof
open Matrix
variable {n m : ℕ} {R S : Type} [CommRing R] [CommRing S]

abbrev G (n : ℕ) (R : Type) [CommRing R] := SpecialLinearGroup (Fin n) R
abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def splitFin (h : n ≤ m) : Fin m ≃ Fin n ⊕ Fin (m-n) where
  toFun i := if hi : i.val < n then .inl ⟨i.val, hi⟩ else .inr ⟨i.val-n, by omega⟩
  invFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨n+i.val, by omega⟩)
  left_inv i := by dsimp only; split <;> simp [Fin.ext_iff]; omega
  right_inv i := by
    cases i <;> simp

def join (h : n ≤ m) (F : G n R →* G (m-n) R) : G n R →* G m R where
  toFun A := ⟨reindex (splitFin h).symm (splitFin h).symm
    (fromBlocks A.val 0 0 (F A).val), by
      rw [det_reindex_self, det_fromBlocks_zero₂₁, A.property, (F A).property, one_mul]⟩
  map_one' := by
    apply Subtype.ext
    change reindex _ _ (fromBlocks (1 : G n R).val 0 0 (F 1).val) = (1 : M m R)
    rw [map_one, SpecialLinearGroup.coe_one, SpecialLinearGroup.coe_one, fromBlocks_one]
    ext i j
    simp [reindex_apply, Matrix.one_apply]
  map_mul' A B := by
    apply Subtype.ext
    change reindex _ _ (fromBlocks (A * B).val 0 0 (F (A * B)).val) =
      reindex (splitFin h).symm (splitFin h).symm (fromBlocks A.val 0 0 (F A).val) *
      reindex (splitFin h).symm (splitFin h).symm (fromBlocks B.val 0 0 (F B).val)
    simp only [SpecialLinearGroup.coe_mul, map_mul, reindex_apply]
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp

lemma entry (h : n ≤ m) (F : G n R →* G (m-n) R) (A : G n R) (i j : Fin m) :
    (join h F A).val i j =
      if hi : i.val < n then
        if hj : j.val < n then A.val ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
      else if hj : j.val < n then 0 else
        (F A).val ⟨i.val-n, by omega⟩ ⟨j.val-n, by omega⟩ := by
  change fromBlocks A.val 0 0 (F A).val (splitFin h i) (splitFin h j) = _
  simp only [splitFin, Equiv.coe_fn_mk]
  split_ifs <;> rfl

lemma tr (h : n ≤ m) (F : G n R →* G (m-n) R) (A : G n R) :
    trace (join h F A).val = trace A.val + trace (F A).val := by
  let B := fromBlocks A.val 0 0 (F A).val
  change (∑ i, B (splitFin h i) (splitFin h i)) = _
  rw [(splitFin h).sum_comp (fun i => B i i), Fintype.sum_sum_type]
  rfl

lemma inj (h : n ≤ m) (F : G n R →* G (m-n) R) : Function.Injective (join h F) := by
  intro A B e
  apply SpecialLinearGroup.ext
  intro i j
  have t := congrArg (fun X : G m R => X.val (i.castLE h) (j.castLE h)) e
  simpa [entry] using t

abbrev pad (h : n ≤ m) : G n R →* G m R := join h 1

lemma padEntry (h : n ≤ m) (A : G n R) (i j : Fin m) :
    (pad h A).val i j =
      if hi : i.val < n then
        if hj : j.val < n then A.val ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
      else if i = j then 1 else 0 := by
  rw [pad, entry]
  simp only [MonoidHom.one_apply, SpecialLinearGroup.coe_one, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

lemma natural (h : n ≤ m) (f : R →+* S) (F : G n R →* G (m-n) R)
    (H : G n S →* G (m-n) S)
    (e : ∀ A, H (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (F A))
    (A : G n R) :
    join h H (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (join h F A) := by
  apply SpecialLinearGroup.ext
  intro i j
  change (join h H _).val i j = f ((join h F A).val i j)
  rw [entry, entry, e]
  split_ifs <;> first | rfl | exact (map_zero f).symm

lemma padMap (h : n ≤ m) (f : R →+* S) (A : G n R) :
    pad h (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (pad h A) :=
  natural h f 1 1 (by simp) A

def dual : G n R →* G n R where
  toFun A := SpecialLinearGroup.transpose A⁻¹
  map_one' := by
    rw [inv_one]
    apply Subtype.ext
    exact transpose_one
  map_mul' A B := by
    rw [_root_.mul_inv_rev]
    apply Subtype.ext
    exact transpose_mul (B⁻¹).val (A⁻¹).val

lemma dualInj : Function.Injective (dual (n := n) (R := R)) := by
  intro A B e
  apply inv_injective
  apply SpecialLinearGroup.ext
  intro i j
  exact congrArg (fun X : G n R => X.val j i) e

lemma dualMap (f : R →+* S) (A : G n R) :
    dual (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (dual A) := by
  change SpecialLinearGroup.transpose _⁻¹ = _
  rw [← map_inv]
  rfl

def rot : G 2 ℤ := ⟨!![0,-1;1,0], by norm_num [det_fin_two]⟩

lemma rotate (f : ℤ →+* R) (A : G 2 R) :
    SpecialLinearGroup.map f rot * A * (SpecialLinearGroup.map f rot)⁻¹ = dual A := by
  apply mul_inv_eq_iff_eq_mul.mpr
  change _ = SpecialLinearGroup.transpose A⁻¹ * _
  rw [SpecialLinearGroup.SL2_inv_expl]
  apply SpecialLinearGroup.ext
  intro i j
  change ((rot.val.map f) * A.val) i j =
    ((!![A.val 1 1, -A.val 0 1; -A.val 1 0, A.val 0 0]).transpose * rot.val.map f) i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two]

lemma trPad (h : n ≤ m) (A : G n R) :
    trace (pad h A).val = trace A.val + ((m-n : ℕ) : R) := by
  rw [pad, tr]
  simp

lemma witness [CharZero R] (hn : 3 ≤ n) :
    ∃ A : G n R, trace A.val ≠ trace (dual A).val := by
  let X : G 3 R := ⟨!![0,0,1;1,0,0;0,1,1], by simp [det_fin_three]⟩
  let Y : G 3 R := ⟨!![0,1,0;-1,0,1;1,0,0], by simp [det_fin_three]⟩
  have he : X⁻¹ = Y := by
    apply inv_eq_of_mul_eq_one_right
    apply SpecialLinearGroup.ext
    intro i j
    change (X.val * Y.val) i j = (1 : M 3 R) i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨pad hn X, ?_⟩
  change _ ≠ trace ((pad hn X)⁻¹).val.transpose
  rw [trace_transpose, ← map_inv, he, trPad, trPad]
  simp [X, Y, trace, Fin.sum_univ_succ]

lemma secondEntry (h : n ≤ m) (k : n ≤ m-n) (A : G n R) (i j : Fin m) :
    (join h (pad k) A).val i j =
      if hi : i.val < n then
        if hj : j.val < n then A.val ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
      else if hi' : i.val < 2*n then
        if hj' : n ≤ j.val ∧ j.val < 2*n then
          A.val ⟨i.val-n, by omega⟩ ⟨j.val-n, by omega⟩ else 0
      else if i = j then 1 else 0 := by
  rw [entry]
  simp only [padEntry, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

lemma distinct [CharZero R] (hn : 2 ≤ n) (h : n ≤ m) (k : n ≤ m-n) :
    ∃ A : G n R, trace (pad h A).val ≠ trace (join h (pad k) A).val := by
  let X : G 2 R := ⟨!![0,-1;1,0], by simp [det_fin_two]⟩
  refine ⟨pad hn X, ?_⟩
  have hx : trace X.val = 0 := by simp [trace, X, Fin.sum_univ_two]
  rw [trPad h, tr h (pad k), trPad k, trPad hn, hx, zero_add]
  intro e
  have eq : m-n = n-2 + (m-n-n) := by
    exact_mod_cast (add_left_cancel e)
  omega

lemma conjugate (g : (M m R)ˣ) :
    ∃ f : G m R →* G m R, Function.Injective f ∧
      ∀ A, (f A).val = g.val * A.val * (g⁻¹).val := by
  let f : G m R →* G m R :=
    { toFun := fun A => ⟨g.val * A.val * (g⁻¹).val, by
        rw [det_mul, det_mul, A.property, mul_one, ← det_mul, Units.mul_inv, det_one]⟩
      map_one' := by
        apply Subtype.ext
        change g.val * (1 : M m R) * (g⁻¹).val = 1
        rw [mul_one, Units.mul_inv]
      map_mul' := by
        intro A B
        apply Subtype.ext
        change g.val * (A.val * B.val) * (g⁻¹).val =
          (g.val * A.val * (g⁻¹).val) * (g.val * B.val * (g⁻¹).val)
        simp only [← mul_assoc, Units.inv_mul_cancel_right] }
  refine ⟨f, ?_, fun _ => rfl⟩
  intro A B e
  apply Subtype.ext
  have t := congrArg (fun X : G m R => (g⁻¹).val * X.val * g.val) e
  change (g⁻¹).val * (g.val * A.val * (g⁻¹).val) * g.val =
    (g⁻¹).val * (g.val * B.val * (g⁻¹).val) * g.val at t
  simp only [← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_right] at t
  exact t

end BlockProof
open BlockProof Matrix.SpecialLinearGroup

theorem OMA.solution : type_of% @OMA.S_mo_7291.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp n A B e
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    apply Int.cast_injective (α := ℤ_[p])
    exact congrArg (fun X : G n ℤ_[p] => X.val i j) e
  · intro p hp n m hn
    have h := hn.le
    let f := Int.castRingHom ℤ_[p]
    refine ⟨pad h, (pad h).comp dual, inj h 1, (inj h 1).comp dualInj,
      padEntry h, fun A => padEntry h (dual A),
      ⟨pad h, inj h 1, padMap h f⟩,
      ⟨(pad h).comp dual, (inj h 1).comp dualInj, ?_⟩, ?_, ?_⟩
    · intro A
      simp only [MonoidHom.comp_apply, dualMap, padMap]
    · rintro hn' ⟨g, hg⟩
      obtain ⟨A, ha⟩ := witness (R := ℤ_[p]) hn'
      have t := Matrix.trace_units_conj g (pad h A).val
      rw [hg A, MonoidHom.comp_apply, trPad, trPad] at t
      exact ha (add_right_cancel t.symm)
    · intro eq
      subst n
      refine ⟨pad h rot, ?_⟩
      intro A
      rw [← padMap, ← map_inv, ← map_mul, ← map_mul, rotate]
      rfl
  · intro p hp n m φ hi
    constructor
    · intro g
      obtain ⟨u, hu, eu⟩ := BlockProof.conjugate g
      exact ⟨u.comp φ, hu.comp hi, fun A => eu (φ A)⟩
    · intro φZ he g
      let x := Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g
      refine ⟨(MulAut.conj x).toMonoidHom.comp φ, (MulAut.conj g).toMonoidHom.comp φZ,
        (MulAut.conj x).injective.comp hi, fun _ => rfl, ?_⟩
      intro A
      let u := Matrix.SpecialLinearGroup.map (n := Fin m) (Int.castRingHom ℤ_[p])
      change x * φ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) * x⁻¹ =
        u (g * φZ A * g⁻¹)
      rw [he, map_mul, map_mul, map_inv]
  · intro p hp n m hn hm
    have h : n ≤ m := by omega
    have k : n ≤ m-n := by omega
    let f := Int.castRingHom ℤ_[p]
    refine ⟨pad h, join h (pad k), inj h 1, inj h (pad k), padEntry h, secondEntry h k,
      ⟨join h (pad k), inj h (pad k), natural h f _ _ (padMap k f)⟩, ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨A, ha⟩ := distinct (R := ℤ_[p]) hn h k
    have t := Matrix.trace_units_conj g (pad h A).val
    rw [hg A] at t
    exact ha t.symm
