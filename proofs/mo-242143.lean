import OMAStatements.S_mo_242143
import Mathlib

open OMA.S_mo_242143
open scoped BigOperators TensorProduct

noncomputable section

namespace OMA242143

private abbrev W (n : ℕ) := CrossBasis n

private def v {n : ℕ} (i : Fin n) : W n := ([i], [])
private def e {n : ℕ} (i j : Fin n) : W n := ([], [(i, j)])

private def rows {n : ℕ} (x : W n) := x.1 ++ x.2.map Prod.fst
private def cols {n : ℕ} (x : W n) := x.2.map Prod.snd

private def encode {n : ℕ} (x : W n) :
    FreeMonoid (Fin n) × FreeMonoid (Fin n) × Multiplicative ℕ :=
  (FreeMonoid.ofList (rows x), FreeMonoid.ofList (cols x), Multiplicative.ofAdd x.1.length)

private def decode {n : ℕ} (a b : List (Fin n)) (k : ℕ) : W n :=
  (a.take k, (a.drop k).zip b)

private theorem enc_inj {n : ℕ} : Function.Injective (@encode n) := by
  have h (x : W n) : decode (rows x) (cols x) x.1.length = x := by
    rcases x with ⟨u, h⟩
    simp [decode, rows, cols]
    simpa only [List.unzip_eq_map] using List.zip_unzip h
  intro x y he
  exact (h x).symm.trans ((congrArg (fun z =>
    decode (FreeMonoid.toList z.1) (FreeMonoid.toList z.2.1) z.2.2.toAdd) he).trans (h y))

private instance {n : ℕ} : One (W n) := ⟨([], [])⟩
private instance {n : ℕ} : Mul (W n) :=
  ⟨fun x y => decode (rows x ++ rows y) (cols x ++ cols y) (x.1.length + y.1.length)⟩

private theorem enc_one {n : ℕ} : encode (1 : W n) = 1 := rfl

private theorem enc_mul {n : ℕ} (x y : W n) :
    encode (x * y) = encode x * encode y := by
  have h : (rows x ++ rows y).length = (x.1.length + y.1.length) + (cols x ++ cols y).length := by
    simp [rows, cols]
    omega
  have h₁ : x.1.length + y.1.length ≤ (rows x ++ rows y).length := by omega
  have h₂ : ((rows x ++ rows y).drop (x.1.length + y.1.length)).length =
      (cols x ++ cols y).length := by rw [List.length_drop, h]; omega
  change encode (decode (rows x ++ rows y) (cols x ++ cols y) _) = _
  apply Prod.ext
  · change FreeMonoid.ofList _ = FreeMonoid.ofList (rows x ++ rows y)
    congr 1
    change (rows x ++ rows y).take _ ++ ((rows x ++ rows y).drop _ |>.zip (cols x ++ cols y)).map Prod.fst = _
    rw [List.map_fst_zip h₂.le, List.take_append_drop]
  · apply Prod.ext
    · change FreeMonoid.ofList _ = FreeMonoid.ofList (cols x ++ cols y)
      congr 1
      exact List.map_snd_zip h₂.ge
    · change Multiplicative.ofAdd _ = Multiplicative.ofAdd (x.1.length + y.1.length)
      congr 1
      simp only [decode, List.length_take, Nat.min_eq_left h₁]

private instance {n : ℕ} : Monoid (W n) where
  mul_assoc x y z := enc_inj (by simp only [enc_mul, mul_assoc])
  one_mul x := enc_inj (by simp only [enc_mul, enc_one, one_mul])
  mul_one x := enc_inj (by simp only [enc_mul, enc_one, mul_one])

private theorem vv {n : ℕ} (u w : WordV n) :
    ((u, []) : W n) * (w, []) = (u ++ w, []) := by
  apply enc_inj
  rw [enc_mul]
  simp [encode, rows, cols, List.length_append, ← FreeMonoid.ofList_append]

private theorem ee {n : ℕ} (h k : WordE n) :
    (([], h) : W n) * ([], k) = ([], h ++ k) := by
  apply enc_inj
  rw [enc_mul]
  simp [encode, rows, cols, ← FreeMonoid.ofList_append]

private theorem ve {n : ℕ} (u : WordV n) (h : WordE n) :
    ((u, []) : W n) * ([], h) = (u, h) := by
  apply enc_inj
  rw [enc_mul]
  simp [encode, rows, cols, ← FreeMonoid.ofList_append]

private theorem ev {n : ℕ} (i j r : Fin n) :
    e i j * v r = v i * e r j := rfl

private theorem v_cons {n : ℕ} (i : Fin n) (x : W n) :
    v i * x = (i :: x.1, x.2) := by
  apply enc_inj
  rw [enc_mul]
  cases x
  simp [encode, rows, cols, v, mul_comm]

private theorem e_cons {n : ℕ} (p : Fin n × Fin n) (h : WordE n) :
    e p.1 p.2 * ([], h) = ([], p :: h) := ee _ _

private theorem factor {n : ℕ} {A : Type*} [Monoid A] (F : W n →* A) (x : W n) :
    F x = (x.1.map (F ∘ v)).prod * (x.2.map (fun p => F (e p.1 p.2))).prod := by
  rcases x with ⟨u, h⟩
  have hu : F (u, []) = (u.map (F ∘ v)).prod := by
    induction u with
    | nil => exact map_one F
    | cons i t ih =>
      rw [← v_cons i (t, []), map_mul, ih]
      rfl
  have hh : F ([], h) = (h.map (fun p => F (e p.1 p.2))).prod := by
    induction h with
    | nil => exact map_one F
    | cons p t ih => rw [← e_cons p t, map_mul, ih, List.map_cons, List.prod_cons]
  exact (congrArg F (ve u h).symm).trans (by rw [map_mul, hu, hh])

private theorem monoid_ext {n : ℕ} {A : Type*} [Monoid A] {F G : W n →* A}
    (hv : ∀ i, F (v i) = G (v i)) (he : ∀ i j, F (e i j) = G (e i j)) : F = G := by
  ext x
  rw [factor F, factor G]
  simp only [Function.comp_def, hv, he]

private def eval {n : ℕ} {A : Type*} [Monoid A] (V : Fin n → A) (E : Fin n → Fin n → A)
    (x : W n) : A := (x.1.map V).prod * (x.2.map (fun p => E p.1 p.2)).prod

private theorem eval_cv {n : ℕ} {A : Type*} [Monoid A] (V : Fin n → A) (E : Fin n → Fin n → A)
    (h : ∀ i j r, E i j * V r = V i * E r j) (l : WordE n) (r : Fin n) :
    eval V E ((([], l) : W n) * v r) = (l.map (fun p => E p.1 p.2)).prod * V r := by
  induction l generalizing r with
  | nil => change eval V E (1 * v r) = 1 * V r; simp [eval, v]
  | cons p t ih =>
    cases t with
    | nil =>
      change eval V E (e p.1 p.2 * v r) = (E p.1 p.2 * 1) * V r
      rw [ev]
      simpa [eval, v, e, ve] using (h p.1 p.2 r).symm
    | cons q t =>
      have hw : (([], q :: t) : W n) * v r =
          v q.1 * ([], ((t.map Prod.fst ++ [r]).zip ((q :: t).map Prod.snd))) := by
        rw [v_cons]
        change decode (rows ([], q :: t) ++ rows (v r)) (cols ([], q :: t) ++ cols (v r)) 1 = _
        simp [decode, rows, cols, v]
      have hv : ∀ (i : Fin n) (x : W n), eval V E (v i * x) = V i * eval V E x := by
        intro i x
        rw [v_cons]
        simp [eval, mul_assoc]
      rw [← e_cons, mul_assoc, hw, ← mul_assoc, ev, mul_assoc, hv]
      have ht := ih r
      rw [hw, hv] at ht
      simp only [List.map_cons, List.prod_cons] at ht ⊢
      rw [e_cons (q.1, p.2)]
      simp only [eval, List.map_nil, List.prod_nil, one_mul,
        List.map_cons, List.prod_cons] at ht ⊢
      rw [← mul_assoc, ← h, mul_assoc, ht]
      simp only [mul_assoc]

private theorem eval_right_v {n : ℕ} {A : Type*} [Monoid A] (V : Fin n → A)
    (E : Fin n → Fin n → A) (h : ∀ i j r, E i j * V r = V i * E r j) (x : W n) (r : Fin n) :
    eval V E (x * v r) = eval V E x * V r := by
  rcases x with ⟨u, l⟩
  have hu (x : W n) : eval V E (((u, []) : W n) * x) = (u.map V).prod * eval V E x := by
    induction u with
    | nil => change eval V E (1 * x) = 1 * eval V E x; simp
    | cons i t ih =>
      rw [← v_cons i (t, []), mul_assoc, v_cons]
      simpa only [eval, Prod.fst, Prod.snd, List.map_cons, List.prod_cons, mul_assoc] using
        congrArg (V i * ·) ih
  rw [← ve u l, mul_assoc, hu, eval_cv V E h]
  simp [ve, eval, mul_assoc]

private theorem eval_right_e {n : ℕ} {A : Type*} [Monoid A] (V : Fin n → A)
    (E : Fin n → Fin n → A) (x : W n) (p : Fin n × Fin n) :
    eval V E (x * e p.1 p.2) = eval V E x * E p.1 p.2 := by
  rcases x with ⟨u, l⟩
  rw [← ve u l, mul_assoc, show ([], l) * e p.1 p.2 = (([], l ++ [p]) : W n) from ee _ _,
    ve, ve]
  simp [eval, mul_assoc]

private def wordHom {n : ℕ} {A : Type*} [Monoid A] (V : Fin n → A) (E : Fin n → Fin n → A)
    (h : ∀ i j r, E i j * V r = V i * E r j) : W n →* A where
  toFun := eval V E
  map_one' := show eval V E ([], []) = 1 by simp [eval]
  map_mul' x y := by
    rcases y with ⟨u, l⟩
    have hu (x : W n) : eval V E (x * (u, [])) = eval V E x * (u.map V).prod := by
      induction u generalizing x with
      | nil => change eval V E (x * 1) = eval V E x * 1; simp
      | cons i t ih =>
        rw [← v_cons i (t, []), ← mul_assoc, ih, eval_right_v V E h]
        simp [mul_assoc]
    have hl (x : W n) : eval V E (x * ([], l)) =
        eval V E x * (l.map (fun p => E p.1 p.2)).prod := by
      induction l generalizing x with
      | nil => change eval V E (x * 1) = eval V E x * 1; simp
      | cons p t ih =>
        rw [← e_cons p t, ← mul_assoc, ih, eval_right_e]
        simp [mul_assoc]
    rw [← ve u l, ← mul_assoc, hl, hu]
    simp [ve, eval, mul_assoc]

private abbrev A (R : Type) [CommRing R] (n : ℕ) := MonoidAlgebra R (W n)

private abbrev ofW (R : Type) [CommRing R] {n : ℕ} : W n →* A R n :=
  MonoidAlgebra.of R (W n)

private def genHom {R : Type} [CommRing R] {n : ℕ} {D : Type*} [Ring D] [Algebra R D]
    (V : Fin n → D) (E : Fin n → Fin n → D)
    (h : ∀ i j r, E i j * V r = V i * E r j) : A R n →ₐ[R] D :=
  MonoidAlgebra.lift R D (W n) (wordHom V E h)

private theorem genHom_v {R : Type} [CommRing R] {n : ℕ} {D : Type*} [Ring D] [Algebra R D]
    (V : Fin n → D) (E : Fin n → Fin n → D)
    (h : ∀ i j r, E i j * V r = V i * E r j) (i : Fin n) :
    genHom V E h (ofW R (v i)) = V i := by
  rw [genHom, MonoidAlgebra.lift_of]
  change eval V E (v i) = _
  simp [eval, v]

private theorem genHom_e {R : Type} [CommRing R] {n : ℕ} {D : Type*} [Ring D] [Algebra R D]
    (V : Fin n → D) (E : Fin n → Fin n → D)
    (h : ∀ i j r, E i j * V r = V i * E r j) (i j : Fin n) :
    genHom V E h (ofW R (e i j)) = E i j := by
  rw [genHom, MonoidAlgebra.lift_of]
  change eval V E (e i j) = _
  simp [eval, e]

private theorem alg_ext {R : Type} [CommRing R] {n : ℕ} {D : Type*} [Ring D] [Algebra R D]
    {F G : A R n →ₐ[R] D}
    (hv : ∀ i, F (ofW R (v i)) = G (ofW R (v i)))
    (he : ∀ i j, F (ofW R (e i j)) = G (ofW R (e i j))) : F = G := by
  have hh : F.toMonoidHom.comp (ofW R) = G.toMonoidHom.comp (ofW R) := monoid_ext hv he
  exact MonoidAlgebra.algHom_ext
    (fun m => DFunLike.congr_fun hh m)
    (AlgHom.ext fun r => (AlgHom.commutes F r).trans (AlgHom.commutes G r).symm)

private abbrev V (R : Type) [CommRing R] {n : ℕ} (i : Fin n) := ofW R (v i)
private abbrev E (R : Type) [CommRing R] {n : ℕ} (i j : Fin n) := ofW R (e i j)

private theorem EV {R : Type} [CommRing R] {n : ℕ} (i j r : Fin n) :
    E R i j * V R r = V R i * E R r j := by
  simpa only [map_mul] using congrArg (ofW R) (ev i j r)

private def dV (R : Type) [CommRing R] {n : ℕ} (i : Fin n) : A R n ⊗[R] A R n :=
  V R i ⊗ₜ[R] 1 + ∑ j, E R i j ⊗ₜ[R] V R j

private def dE (R : Type) [CommRing R] {n : ℕ} (i j : Fin n) : A R n ⊗[R] A R n :=
  ∑ k, E R i k ⊗ₜ[R] E R k j

private def delta (R : Type) [CommRing R] (n : ℕ) : A R n →ₐ[R] (A R n ⊗[R] A R n) :=
  genHom (dV R) (dE R) fun i j r => by
    simp only [dE, dV, mul_add, add_mul, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, EV]
    simp only [Finset.sum_add_distrib]

private def epsilon (R : Type) [CommRing R] (n : ℕ) : A R n →ₐ[R] R :=
  genHom (fun _ => 0) (fun i j => if i = j then 1 else 0) (by simp)

private theorem delta_v {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    delta R n (V R i) = dV R i := genHom_v _ _ _ _
private theorem delta_e {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) :
    delta R n (E R i j) = dE R i j := genHom_e _ _ _ _ _
private theorem epsilon_v {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    epsilon R n (V R i) = 0 := genHom_v _ _ _ _
private theorem epsilon_e {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) :
    epsilon R n (E R i j) = (if i = j then 1 else 0) := genHom_e _ _ _ _ _

private theorem coassoc_alg (R : Type) [CommRing R] (n : ℕ) :
    (Algebra.TensorProduct.assoc R R R (A R n) (A R n) (A R n)).toAlgHom.comp
      ((Algebra.TensorProduct.map (delta R n) (AlgHom.id R (A R n))).comp (delta R n)) =
      (Algebra.TensorProduct.map (AlgHom.id R (A R n)) (delta R n)).comp (delta R n) := by
  apply alg_ext
  · intro i
    simp only [AlgHom.comp_apply, delta_v, dV, map_add, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, delta_e, dE,
      TensorProduct.add_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sum, AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.assoc_tmul,
      Algebra.TensorProduct.one_def, Finset.sum_add_distrib]
    simp only [add_assoc]
    congr 1
    congr 1
    exact Finset.sum_comm (f := fun a b : Fin n => E R i b ⊗ₜ[R] (E R b a ⊗ₜ[R] V R a))
  · intro i j
    simp only [AlgHom.comp_apply, delta_e, dE, map_sum, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.assoc_tmul]
    exact Finset.sum_comm (f := fun a b : Fin n => E R i b ⊗ₜ[R] (E R b a ⊗ₜ[R] E R a j))

private theorem counit_l (R : Type) [CommRing R] (n : ℕ) :
    (Algebra.TensorProduct.lid R (A R n)).toAlgHom.comp
      ((Algebra.TensorProduct.map (epsilon R n) (AlgHom.id R (A R n))).comp (delta R n)) =
      AlgHom.id R (A R n) := by
  apply alg_ext
  · intro i
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      map_add, map_sum, map_one, delta_v, dV, epsilon_v, epsilon_e, Algebra.TensorProduct.lid_tmul,
      zero_smul, zero_add, ite_smul, one_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · intro i j
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      map_sum, delta_e, dE, epsilon_e, Algebra.TensorProduct.lid_tmul,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem counit_r (R : Type) [CommRing R] (n : ℕ) :
    (Algebra.TensorProduct.rid R R (A R n)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R (A R n)) (epsilon R n)).comp (delta R n)) =
      AlgHom.id R (A R n) := by
  apply alg_ext
  · intro i
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      map_add, map_sum, map_one, delta_v, dV, epsilon_v, Algebra.TensorProduct.rid_tmul,
      one_smul, zero_smul, Finset.sum_const_zero, add_zero]
  · intro i j
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      map_sum, delta_e, dE, epsilon_e, Algebra.TensorProduct.rid_tmul,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private abbrev cRing {R : Type} (c : CommRingData R) : CommRing R := by
  letI : Zero R := ⟨c.zero⟩
  letI : One R := ⟨c.one⟩
  letI : Add R := ⟨c.add⟩
  letI : Neg R := ⟨c.neg⟩
  letI : Mul R := ⟨c.mul⟩
  apply CommRing.ofMinimalAxioms
  all_goals first
    | exact c.add_assoc
    | exact c.zero_add
    | exact c.add_comm
    | exact fun a => (c.add_comm (c.neg a) a).trans (c.add_neg_cancel a)
    | exact c.mul_assoc
    | exact c.one_mul
    | exact c.mul_comm
    | exact c.left_distrib

private def asData (R : Type) [CommRing R] : CommRingData R where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add

private theorem asData_cRing {R : Type} (c : CommRingData R) :
    @asData R (cRing c) = c := by cases c; rfl

section
variable {R : Type} [CommRing R]

private abbrev Q (R : Type) [CommRing R] (α : Type) [DecidableEq α] :=
  FreeMod R α (asData R)

private def rawF {α : Type} (l : List (α × R)) : α →₀ R :=
  l.foldr (fun p t => Finsupp.single p.1 p.2 + t) 0

private theorem rawF_apply {α : Type} [DecidableEq α] (l : List (α × R)) (a : α) :
    rawF l a = rawCoeff (asData R) l a := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [rawF, List.foldr_cons, Finsupp.add_apply, Finsupp.single_apply] at ih ⊢
    rw [ih]
    change (if p.1 = a then p.2 else 0) + _ = (if p.1 = a then p.2 + _ else _)
    split <;> first | rfl | exact zero_add _

private def qF {α : Type} [DecidableEq α] : Q R α → α →₀ R :=
  Quotient.lift rawF fun l m h => Finsupp.ext fun a => by rw [rawF_apply, rawF_apply, h a]

private theorem qF_add {α : Type} [DecidableEq α] (x y : Q R α) :
    qF (FreeMod.add x y) = qF x + qF y := by
  induction x using Quotient.inductionOn with
  | _ l =>
    induction y using Quotient.inductionOn with
    | _ m =>
      change rawF (l ++ m) = rawF l + rawF m
      induction l with
      | nil => simp [rawF]
      | cons p t ih => simpa [rawF, add_assoc] using congrArg (Finsupp.single p.1 p.2 + ·) ih

private theorem qF_bij {α : Type} [DecidableEq α] : Function.Bijective (@qF R _ α _) := by
  constructor
  · intro l m
    induction l using Quotient.inductionOn with
    | _ l =>
      induction m using Quotient.inductionOn with
      | _ m =>
        intro h
        change rawF l = rawF m at h
        apply Quotient.sound
        intro a
        simpa only [rawF_apply] using DFunLike.congr_fun h a
  · intro f
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨FreeMod.zero, rfl⟩
    | single a r => exact ⟨FreeMod.single a r, by simp [qF, FreeMod.single, rawF]⟩
    | add f g hf hg =>
      obtain ⟨x, hx⟩ := hf
      obtain ⟨y, hy⟩ := hg
      exact ⟨FreeMod.add x y, by rw [qF_add, hx, hy]⟩

private theorem qF_smul {α : Type} [DecidableEq α] (r : R) (x : Q R α) :
    qF (FreeMod.smul r x) = r • qF x := by
  induction x using Quotient.inductionOn with
  | _ l =>
    change rawF (l.map fun p => (p.1, r * p.2)) = r • rawF l
    induction l with
    | nil => simp [rawF]
    | cons p t ih =>
      simp only [List.map_cons, rawF, List.foldr_cons, smul_add, Finsupp.smul_single, smul_eq_mul] at ih ⊢
      rw [ih]

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {P S T : Type*} [AddCommGroup P] [Module R P] [AddCommGroup S] [Module R S]
  [AddCommGroup T] [Module R T]

private def equivQ (b : Module.Basis α R P) : Q R α ≃ P :=
  (Equiv.ofBijective qF qF_bij).trans b.repr.symm.toEquiv

private theorem q_zero (b : Module.Basis α R P) : equivQ b FreeMod.zero = 0 := by
  change b.repr.symm 0 = 0
  exact map_zero _

private theorem q_add (b : Module.Basis α R P) (x y : Q R α) :
    equivQ b (FreeMod.add x y) = equivQ b x + equivQ b y := by
  change b.repr.symm (qF (FreeMod.add x y)) = _
  rw [qF_add, map_add]
  rfl

private theorem q_smul (b : Module.Basis α R P) (r : R) (x : Q R α) :
    equivQ b (FreeMod.smul r x) = r • equivQ b x := by
  change b.repr.symm (qF (FreeMod.smul r x)) = _
  rw [qF_smul, map_smul]
  rfl

private theorem q_single (b : Module.Basis α R P) (a : α) (r : R) :
    equivQ b (FreeMod.single a r) = r • b a := by
  change b.repr.symm (Finsupp.single a r + 0) = _
  rw [add_zero, Module.Basis.repr_symm_single]

private theorem q_unit (b : Module.Basis α R P) (a : α) :
    equivQ b (FreeMod.single a (asData R).one) = b a := by
  rw [q_single]
  exact one_smul _ _

private theorem q_lift (b : Module.Basis α R P) (d : Module.Basis β R S)
    (F : P →ₗ[R] S) (f : α → Q R β) (h : ∀ a, equivQ d (f a) = F (b a))
    (x : Q R α) : equivQ d (FreeMod.lift f x) = F (equivQ b x) := by
  induction x using Quotient.inductionOn with
  | _ l =>
    induction l with
    | nil => change equivQ d FreeMod.zero = F (equivQ b FreeMod.zero); simp only [q_zero, map_zero]
    | cons p t ih =>
      change equivQ d (FreeMod.add (FreeMod.smul p.2 (f p.1))
        (FreeMod.lift f (Quotient.mk _ t))) =
        F (equivQ b (FreeMod.add (FreeMod.single p.1 p.2) (Quotient.mk _ t)))
      rw [q_add, q_smul, ih, h, q_add, q_single, map_add, map_smul]

private theorem q_sum (b : Module.Basis α R P) {n : ℕ} (f : Fin n → Q R α) :
    equivQ b (FreeMod.finSum f) = ∑ i, equivQ b (f i) := by
  rw [← List.toFinset_finRange n, List.sum_toFinset _ (List.nodup_finRange n)]
  unfold FreeMod.finSum
  induction List.finRange n with
  | nil => exact q_zero b
  | cons i l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, q_add, ih]

end

section
variable {R : Type} [CommRing R]
variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {P S T : Type*} [AddCommGroup P] [Module R P] [AddCommGroup S] [Module R S]
  [AddCommGroup T] [Module R T]

private theorem q_tensor (b : Module.Basis α R P) (d : Module.Basis β R S)
    (x : Q R α) (y : Q R β) :
    equivQ (b.tensorProduct d) (FreeMod.tensor x y) = equivQ b x ⊗ₜ[R] equivQ d y := by
  unfold FreeMod.tensor
  refine q_lift b (b.tensorProduct d) ((TensorProduct.mk R P S).flip (equivQ d y)) _ ?_ x
  intro i
  refine q_lift d (b.tensorProduct d) (TensorProduct.mk R P S (b i)) _ ?_ y
  intro j
  rw [q_unit, Module.Basis.tensorProduct_apply]
  rfl

private theorem q_mapLeft (b : Module.Basis α R P) (d : Module.Basis β R S)
    (c : Module.Basis γ R T) (F : P →ₗ[R] S) (f : Q R α → Q R β)
    (h : ∀ x, equivQ d (f x) = F (equivQ b x)) (x : Q R (α × γ)) :
    equivQ (d.tensorProduct c) (FreeMod.mapLeft f x) =
      TensorProduct.map F (LinearMap.id : T →ₗ[R] T) (equivQ (b.tensorProduct c) x) := by
  refine q_lift (b.tensorProduct c) (d.tensorProduct c) _ _ ?_ x
  rintro ⟨i, j⟩
  simp only [q_tensor, h, q_unit, Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    LinearMap.id_apply]

private theorem q_mapRight (b : Module.Basis α R P) (d : Module.Basis β R S)
    (c : Module.Basis γ R T) (F : S →ₗ[R] T) (f : Q R β → Q R γ)
    (h : ∀ x, equivQ c (f x) = F (equivQ d x)) (x : Q R (α × β)) :
    equivQ (b.tensorProduct c) (FreeMod.mapRight f x) =
      TensorProduct.map (LinearMap.id : P →ₗ[R] P) F (equivQ (b.tensorProduct d) x) := by
  refine q_lift (b.tensorProduct d) (b.tensorProduct c) _ _ ?_ x
  rintro ⟨i, j⟩
  simp only [q_tensor, h, q_unit, Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    LinearMap.id_apply]

private theorem q_reassoc (b : Module.Basis α R P) (d : Module.Basis β R S)
    (c : Module.Basis γ R T) (x : Q R ((α × β) × γ)) :
    equivQ (b.tensorProduct (d.tensorProduct c)) (FreeMod.reassoc x) =
      TensorProduct.assoc R P S T (equivQ ((b.tensorProduct d).tensorProduct c) x) := by
  refine q_lift ((b.tensorProduct d).tensorProduct c) (b.tensorProduct (d.tensorProduct c))
    (TensorProduct.assoc R P S T).toLinearMap _ ?_ x
  rintro ⟨⟨i, j⟩, k⟩
  simp only [q_unit, Module.Basis.tensorProduct_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]

private theorem q_counitLeft (b : Module.Basis α R P) (d : Module.Basis β R S)
    (F : P →ₗ[R] R) (x : Q R (α × β)) :
    equivQ d (FreeMod.counitLeft (fun y => F (equivQ b y)) x) =
      TensorProduct.lid R S (TensorProduct.map F (LinearMap.id : S →ₗ[R] S)
        (equivQ (b.tensorProduct d) x)) := by
  refine q_lift (b.tensorProduct d) d
    ((TensorProduct.lid R S).toLinearMap.comp (TensorProduct.map F LinearMap.id)) _ ?_ x
  rintro ⟨i, j⟩
  change equivQ d (FreeMod.single j (F (equivQ b (FreeMod.single i (asData R).one)))) = _
  rw [q_single, q_unit]
  simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]

private theorem q_counitRight (b : Module.Basis α R P) (d : Module.Basis β R S)
    (F : S →ₗ[R] R) (x : Q R (α × β)) :
    equivQ b (FreeMod.counitRight (fun y => F (equivQ d y)) x) =
      TensorProduct.rid R P (TensorProduct.map (LinearMap.id : P →ₗ[R] P) F
        (equivQ (b.tensorProduct d) x)) := by
  refine q_lift (b.tensorProduct d) b
    ((TensorProduct.rid R P).toLinearMap.comp (TensorProduct.map LinearMap.id F)) _ ?_ x
  rintro ⟨i, j⟩
  change equivQ b (FreeMod.single i (F (equivQ d (FreeMod.single j (asData R).one)))) = _
  rw [q_single, q_unit]
  simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul]

private theorem q_tensorMul {D : Type*} [Ring D] [Algebra R D] (b : Module.Basis α R D)
    (m : Q R α → Q R α → Q R α)
    (h : ∀ x y, equivQ b (m x y) = equivQ b x * equivQ b y) (x y : Q R (α × α)) :
    equivQ (b.tensorProduct b) (FreeMod.tensorMul m x y) =
      equivQ (b.tensorProduct b) x * equivQ (b.tensorProduct b) y := by
  unfold FreeMod.tensorMul
  refine q_lift (b.tensorProduct b) (b.tensorProduct b)
    (LinearMap.mulRight R (equivQ (b.tensorProduct b) y)) _ ?_ x
  rintro ⟨i, j⟩
  rw [Module.Basis.tensorProduct_apply, LinearMap.mulRight_apply]
  refine q_lift (b.tensorProduct b) (b.tensorProduct b)
    (LinearMap.mulLeft R (b i ⊗ₜ[R] b j)) _ ?_ y
  rintro ⟨k, l⟩
  simp only [q_tensor, h, q_unit, Module.Basis.tensorProduct_apply, LinearMap.mulLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

end

section
variable {R : Type} [CommRing R] {n : ℕ}

private def bA (R : Type) [CommRing R] (n : ℕ) : Module.Basis (W n) R (A R n) :=
  MonoidAlgebra.basis (W n) R

private theorem bA_apply (p : W n) : bA R n p = ofW R p := by
  rw [bA, MonoidAlgebra.basis_apply]
  rfl

private abbrev ab : Q R (W n) ≃ A R n := equivQ (bA R n)
private abbrev tb : Q R (W n × W n) ≃ (A R n ⊗[R] A R n) :=
  equivQ ((bA R n).tensorProduct (bA R n))

private def qmul (x y : Q R (W n)) : Q R (W n) :=
  ab.symm (ab x * ab y)

private def qdelta (x : Q R (W n)) : Q R (W n × W n) :=
  tb.symm (delta R n (ab x))

private theorem ab_qmul (x y : Q R (W n)) : ab (qmul x y) = ab x * ab y :=
  Equiv.apply_symm_apply _ _

private theorem tb_qdelta (x : Q R (W n)) : tb (qdelta x) = delta R n (ab x) :=
  Equiv.apply_symm_apply _ _

private def structureB (R : Type) [CommRing R] (n : ℕ) :
    BialgebraData R (W n) (asData R) where
  mul := qmul
  one := ab.symm 1
  comul := qdelta
  counit x := epsilon R n (ab x)
  mul_bilinear := by
    constructor
    · intro y
      constructor
      · intro x x'
        apply ab.injective
        simp only [ab_qmul, q_add, add_mul]
      · intro r x
        apply ab.injective
        simp only [ab_qmul, q_smul, smul_mul_assoc]
    · intro x
      constructor
      · intro y y'
        apply ab.injective
        simp only [ab_qmul, q_add, mul_add]
      · intro r y
        apply ab.injective
        simp only [ab_qmul, q_smul, Algebra.mul_smul_comm]
  mul_assoc x y z := by
    apply ab.injective
    simp only [ab_qmul, mul_assoc]
  one_mul x := by
    apply ab.injective
    simp only [ab_qmul, Equiv.apply_symm_apply, one_mul]
  mul_one x := by
    apply ab.injective
    simp only [ab_qmul, Equiv.apply_symm_apply, mul_one]
  comul_linear := by
    constructor
    · intro x y
      apply tb.injective
      simp only [tb_qdelta, q_add, map_add]
    · intro r x
      apply tb.injective
      rw [tb_qdelta, q_smul, q_smul, tb_qdelta]
      exact (delta R n).toLinearMap.map_smul r (ab x)
  counit_add x y := by
    change epsilon R n (ab (FreeMod.add x y)) = _ + _
    rw [q_add, map_add]
  counit_smul r x := by
    change epsilon R n (ab (FreeMod.smul r x)) = r • epsilon R n (ab x)
    rw [q_smul]
    exact (epsilon R n).toLinearMap.map_smul r (ab x)
  coassoc x := by
    let _ : DecidableEq (W n) := inferInstanceAs
      (DecidableEq (List (Fin n) × List (Fin n × Fin n)))
    let _ : DecidableEq (W n × W n) := inferInstance
    let _ : DecidableEq (W n × (W n × W n)) := inferInstance
    let _ : DecidableEq ((W n × W n) × W n) := inferInstance
    let b := bA R n
    let t : Q R (W n × (W n × W n)) ≃ (A R n ⊗[R] (A R n ⊗[R] A R n)) :=
      equivQ (b.tensorProduct (b.tensorProduct b))
    apply t.injective
    change equivQ (b.tensorProduct (b.tensorProduct b))
        (FreeMod.reassoc (FreeMod.mapLeft qdelta (qdelta x))) =
      equivQ (b.tensorProduct (b.tensorProduct b)) (FreeMod.mapRight qdelta (qdelta x))
    rw [q_reassoc b b b,
      q_mapLeft b (b.tensorProduct b) b (delta R n).toLinearMap qdelta tb_qdelta,
      q_mapRight b b (b.tensorProduct b) (delta R n).toLinearMap qdelta tb_qdelta]
    rw [show equivQ (b.tensorProduct b) (qdelta x) = delta R n (ab x) from tb_qdelta x]
    exact DFunLike.congr_fun (coassoc_alg R n) (ab x)
  counit_left x := by
    apply ab.injective
    refine (q_counitLeft (bA R n) (bA R n) (epsilon R n).toLinearMap (qdelta x)).trans ?_
    change TensorProduct.lid R (A R n)
      (TensorProduct.map (epsilon R n).toLinearMap LinearMap.id (tb (qdelta x))) = ab x
    rw [tb_qdelta]
    exact DFunLike.congr_fun (counit_l R n) (ab x)
  counit_right x := by
    apply ab.injective
    refine (q_counitRight (bA R n) (bA R n) (epsilon R n).toLinearMap (qdelta x)).trans ?_
    change TensorProduct.rid R (A R n)
      (TensorProduct.map LinearMap.id (epsilon R n).toLinearMap (tb (qdelta x))) = ab x
    rw [tb_qdelta]
    exact DFunLike.congr_fun (counit_r R n) (ab x)
  comul_one := by
    apply tb.injective
    change tb (qdelta (ab.symm 1)) = tb (FreeMod.tensor (ab.symm 1) (ab.symm 1))
    rw [tb_qdelta, q_tensor, Equiv.apply_symm_apply, map_one, Algebra.TensorProduct.one_def]
  comul_mul x y := by
    apply tb.injective
    change tb (qdelta (qmul x y)) = tb (FreeMod.tensorMul qmul (qdelta x) (qdelta y))
    rw [tb_qdelta, q_tensorMul (bA R n) qmul ab_qmul, tb_qdelta, tb_qdelta, ab_qmul, map_mul]
  counit_one := by
    change epsilon R n (ab (ab.symm 1)) = 1
    rw [Equiv.apply_symm_apply, map_one]
  counit_mul x y := by
    change epsilon R n (ab (qmul x y)) = _ * _
    rw [ab_qmul, map_mul]

private theorem ab_basis (u : WordV n) (h : WordE n) :
    ab (basisElem (asData R) u h) = ofW R (u, h) := by
  unfold basisElem
  rw [q_unit, bA_apply]

private theorem ab_v (i : Fin n) : ab (genV (asData R) i) = V R i :=
  ab_basis [i] []

private theorem ab_e (i j : Fin n) : ab (genE (asData R) i j) = E R i j :=
  ab_basis [] [(i, j)]

private theorem ab_one : ab (unitElem (asData R) n) = 1 :=
  (ab_basis [] []).trans (map_one (ofW R))

private theorem main_aux (R : Type) [CommRing R] (n : ℕ) :
    ∃ B : BialgebraData R (CrossBasis n) (asData R),
      B.one = unitElem (asData R) n ∧
      (∀ u₁ u₂ : WordV n,
        B.mul (basisElem (asData R) u₁ []) (basisElem (asData R) u₂ []) =
          basisElem (asData R) (u₁ ++ u₂) []) ∧
      (∀ h₁ h₂ : WordE n,
        B.mul (basisElem (asData R) [] h₁) (basisElem (asData R) [] h₂) =
          basisElem (asData R) [] (h₁ ++ h₂)) ∧
      (∀ (u : WordV n) (h : WordE n),
        B.mul (basisElem (asData R) u []) (basisElem (asData R) [] h) =
          basisElem (asData R) u h) ∧
      (∀ i j : Fin n,
        B.comul (genE (asData R) i j) =
          FreeMod.finSum (fun k : Fin n =>
            FreeMod.tensor (genE (asData R) i k) (genE (asData R) k j)) ∧
        B.counit (genE (asData R) i j) = if i = j then (asData R).one else (asData R).zero) ∧
      (∀ i j r : Fin n,
        B.mul (genE (asData R) i j) (genV (asData R) r) =
          FreeMod.finSum (fun k : Fin n =>
            if k = r then basisElem (asData R) [i] [(k, j)] else FreeMod.zero)) ∧
      (∀ r : Fin n,
        B.comul (genV (asData R) r) =
          FreeMod.add
            (FreeMod.tensor (genV (asData R) r) (unitElem (asData R) n))
            (FreeMod.finSum (fun s : Fin n =>
              FreeMod.tensor (genE (asData R) r s) (genV (asData R) s))) ∧
        B.counit (genV (asData R) r) = (asData R).zero) ∧
      ((asData R).one ≠ (asData R).zero → (h2 : 2 ≤ n) →
        B.mul (genE (asData R) ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩ ⟨1, h2⟩)
              (genV (asData R) ⟨1, h2⟩) ≠
        B.mul (genV (asData R) ⟨1, h2⟩)
              (genE (asData R) ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩ ⟨1, h2⟩)) := by
  refine ⟨structureB R n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ab.injective
    change ab (ab.symm 1) = ab (unitElem (asData R) n)
    rw [Equiv.apply_symm_apply, ab_one]
  · intro u₁ u₂
    apply ab.injective
    change ab (qmul _ _) = _
    rw [ab_qmul, ab_basis, ab_basis, ab_basis, ← map_mul, vv]
  · intro h₁ h₂
    apply ab.injective
    change ab (qmul _ _) = _
    rw [ab_qmul, ab_basis, ab_basis, ab_basis, ← map_mul, ee]
  · intro u h
    apply ab.injective
    change ab (qmul _ _) = _
    rw [ab_qmul, ab_basis, ab_basis, ab_basis, ← map_mul, ve]
  · intro i j
    refine ⟨?_, ?_⟩
    · apply tb.injective
      change tb (qdelta _) = tb _
      rw [tb_qdelta, ab_e, delta_e, dE, q_sum]
      simp only [q_tensor, ab_e]
    · change epsilon R n (ab (genE (asData R) i j)) = _
      exact (congrArg (epsilon R n) (ab_e i j)).trans (epsilon_e i j)
  · intro i j r
    apply ab.injective
    change ab (qmul _ _) = _
    rw [ab_qmul, ab_e, ab_v, ← map_mul, ev, v_cons, q_sum]
    have hite : ∀ k : Fin n,
        ab (if k = r then basisElem (asData R) [i] [(k, j)] else FreeMod.zero) =
          if k = r then ofW R ([i], [(k, j)]) else 0 := by
      intro k
      split_ifs
      · exact ab_basis [i] [(k, j)]
      · exact q_zero (bA R n)
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  · intro r
    refine ⟨?_, ?_⟩
    · apply tb.injective
      change tb (qdelta _) = tb _
      rw [tb_qdelta, ab_v, delta_v, dV, q_add, q_tensor, q_sum, ab_v, ab_one]
      simp only [q_tensor, ab_e, ab_v]
    · change epsilon R n (ab (genV (asData R) r)) = _
      exact (congrArg (epsilon R n) (ab_v r)).trans (epsilon_v r)
  · intro h10 h2 heq
    let i : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩
    let j : Fin n := ⟨1, h2⟩
    have hij : i ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      exact Nat.zero_ne_one hv
    have hmul := congrArg ab heq
    change ab (qmul (genE (asData R) i j) (genV (asData R) j)) =
      ab (qmul (genV (asData R) j) (genE (asData R) i j)) at hmul
    simp only [ab_qmul, ab_e, ab_v, ← map_mul] at hmul
    change ofW R ([i], [(j, j)]) = ofW R ([j], [(i, j)]) at hmul
    have hcoeff := congrArg (fun z : A R n => z.coeff ([i], [(j, j)])) hmul
    apply h10
    change (1 : R) = 0
    simpa [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      hij, Ne.symm hij] using hcoeff

end

end OMA242143

theorem OMA.solution : type_of% @OMA.S_mo_242143.main := by
  intro R cR n
  let _ : CommRing R := OMA242143.cRing cR
  have hc := OMA242143.main_aux R n
  rw [OMA242143.asData_cRing cR] at hc
  exact hc

end
