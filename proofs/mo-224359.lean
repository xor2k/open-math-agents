import OMAStatements.S_mo_224359
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace Work224359

open OMA.S_mo_224359 Equiv Equiv.Perm MvPolynomial
open Partition4

private abbrev S := Perm (Fin 2 × Fin 2)
private abbrev P := MvPolynomial (Fin 4) ℚ

private noncomputable def wreath (m n : ℕ) (hm : 1 ≤ m) :
    wreathSubgroup m n ≃ Perm (Fin n) × (Fin n → Perm (Fin m)) := by
  let z : Fin m := ⟨0, hm⟩
  let make : Perm (Fin n) × (Fin n → Perm (Fin m)) → wreathSubgroup m n :=
    fun p => ⟨{ toFun := fun x => (p.1 x.1, p.2 x.1 x.2)
                invFun := fun x => (p.1.symm x.1, (p.2 (p.1.symm x.1)).symm x.2)
                left_inv := fun x => by simp
                right_inv := fun x => by simp }, fun _ _ _ => rfl⟩
  refine (Equiv.ofBijective make ⟨?_, ?_⟩).symm
  · intro p q h
    have e (i : Fin n) (j : Fin m) :=
      DFunLike.congr_fun (congrArg Subtype.val h) (i,j)
    exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (e i z))
      (funext fun i => Equiv.ext fun j => congrArg Prod.snd (e i j))
  · intro σ
    let a := fun i => (σ.1 (i,z)).1
    let b := fun i j => (σ.1 (i,j)).2
    have ha : Function.Surjective a := by
      intro i
      let x := σ.1.symm (i,z)
      exact ⟨x.1, (σ.2 x.1 z x.2).trans (congrArg Prod.fst (σ.1.apply_symm_apply (i,z)))⟩
    have hb (i : Fin n) : Function.Injective (b i) := by
      intro j k e
      exact congrArg Prod.snd (σ.1.injective (Prod.ext (σ.2 i j k) e))
    refine ⟨(Equiv.ofBijective a (Finite.surjective_iff_bijective.mp ha),
      fun i => Equiv.ofBijective (b i) (Finite.injective_iff_bijective.mp (hb i))), ?_⟩
    exact Subtype.ext (Equiv.ext fun x => Prod.ext (σ.2 x.1 z x.2) rfl)

open Classical in
private lemma cardinal (m n : ℕ) (hm : 1 ≤ m) :
    Fintype.card (wreathSubgroup m n) = (Nat.factorial m)^n * Nat.factorial n := by
  rw [Fintype.card_congr (wreath m n hm)]
  simp [Fintype.card_perm, mul_comm]

section
open Classical
variable {G : Type} [Group G] [Fintype G] (H : Subgroup G) (ψ : G → ℚ)

private lemma invariant (x g : G) : indChar H ψ (x*g*x⁻¹) = indChar H ψ g := by
  unfold indChar
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => ?_
  change _ = if (x*y)⁻¹ * (x*g*x⁻¹) * (x*y) ∈ H then ψ ((x*y)⁻¹ * (x*g*x⁻¹) * (x*y)) else 0
  rw [show (x*y)⁻¹ * (x*g*x⁻¹) * (x*y) = y⁻¹*g*y by group]

private lemma reciprocity (χ : G → ℚ) (hc : ∀ x g, χ (x*g*x⁻¹) = χ g) :
    charInner G (indChar H ψ) χ =
      (Fintype.card H : ℚ)⁻¹ * ∑ h : H, ψ h * χ (h : G)⁻¹ := by
  classical
  have e (x : G) :
      ∑ g, (if x⁻¹*g*x ∈ H then ψ (x⁻¹*g*x) else 0) * χ g⁻¹ =
        ∑ h : H, ψ h * χ (h : G)⁻¹ := by
    calc
      _ = ∑ g : G, if g ∈ H then ψ g * χ g⁻¹ else 0 := by
        symm
        refine Fintype.sum_equiv (MulAut.conj x).toEquiv _ _ fun g => ?_
        change _ = (if x⁻¹*(x*g*x⁻¹)*x ∈ H then ψ (x⁻¹*(x*g*x⁻¹)*x) else 0) * χ (x*g*x⁻¹)⁻¹
        rw [show x⁻¹*(x*g*x⁻¹)*x = g by group, show (x*g*x⁻¹)⁻¹ = x*g⁻¹*x⁻¹ by group,
          hc, ite_mul, zero_mul]
      _ = _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (by simp) (fun g => ψ g * χ g⁻¹)
  unfold charInner indChar
  simp_rw [mul_assoc (_ : ℚ), Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

end

private lemma lin (α : Type) [Fintype α] [DecidableEq α] (k : ℕ)
    (f g : Perm α → ℚ) (c : ℚ) :
    frobeniusChar k (fun σ => f σ + g σ) = frobeniusChar k f + frobeniusChar k g ∧
    frobeniusChar k (fun σ => c * f σ) = c • frobeniusChar k f := by
  unfold frobeniusChar
  constructor
  · simp only [map_add, add_mul, Finset.sum_add_distrib, smul_add]
  · simp only [map_mul, mul_assoc, ← Finset.mul_sum, MvPolynomial.smul_eq_C_mul]
    ring

private def rep : Partition4 → S
  | p1111 => 1
  | p211 => swap (0, 0) (0, 1)
  | p22 => swap (0, 0) (0, 1) * swap (1, 0) (1, 1)
  | p31 => swap (0, 0) (0, 1) * swap (0, 1) (1, 0)
  | p4 => swap (0, 0) (0, 1) * swap (0, 1) (1, 0) * swap (1, 0) (1, 1)

private def fp (g : S) := (Finset.univ.filter fun i => g i = i).card

private def cl (g : S) : Partition4 :=
  match fp g with
  | 4 => p1111
  | 2 => p211
  | 1 => p31
  | _ => if fp (g*g) = 4 then p22 else p4

private def size (i : Partition4) := (Finset.univ.filter fun g : S => cl g = i).card

set_option maxHeartbeats 2000000 in
private lemma conjugate : ∀ g : S, ∃ x : S, x * rep (cl g) * x⁻¹ = g := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma sizes : size p4 = 6 ∧ size p31 = 8 ∧ size p22 = 3 ∧
    size p211 = 6 ∧ size p1111 = 1 := by
  decide +kernel

private def ClassFn {M : Type} (f : S → M) := ∀ x g : S, f (x*g*x⁻¹) = f g

private lemma onRep {M : Type} {f : S → M} (h : ClassFn f) (g : S) :
    f g = f (rep (cl g)) := by
  obtain ⟨x, hx⟩ := conjugate g
  exact (congrArg f hx).symm.trans (h x _)

set_option maxHeartbeats 2000000 in
private lemma chars : ∀ i g, irredChar4 i g = irredChar4 i (rep (cl g)) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma charsInv : ∀ i g, irredChar4 i g⁻¹ = irredChar4 i (rep (cl g)) := by
  decide +kernel

private lemma byClass {M : Type} [AddCommMonoid M] (f : S → M)
    (h : ∀ g, f g = f (rep (cl g))) :
    ∑ g, f g = ∑ i, size i • f (rep i) := by
  rw [← Finset.sum_fiberwise Finset.univ cl f]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h' : ∀ g ∈ Finset.univ.filter (fun g => cl g = i), f g = f (rep i) :=
    fun g hg => (h g).trans (by rw [(Finset.mem_filter.mp hg).2])
  rw [Finset.sum_congr rfl h', Finset.sum_const, size]

private lemma cS : Fintype.card S = 24 := by decide +kernel

private lemma inner (f : S → ℚ) (hf : ∀ g, f g = f (rep (cl g))) (i : Partition4) :
    charInner S f (irredChar4 i) =
      (24 : ℚ)⁻¹ * ∑ j, (size j : ℚ) * (f (rep j) * irredChar4 i (rep j)) := by
  have inv (g : S) : irredChar4 i g⁻¹ = irredChar4 i g :=
    (charsInv i g).trans (chars i g).symm
  unfold charInner
  simp_rw [cS, inv]
  rw [byClass (fun g => f g * irredChar4 i g)
    (fun g => congrArg₂ (· * ·) (hf g) (chars i g))]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

set_option maxHeartbeats 2000000 in
private lemma ortho (i j : Partition4) :
    charInner S (irredChar4 i) (irredChar4 j) = if i = j then 1 else 0 := by
  rw [inner _ (chars i)]
  revert i j
  decide +kernel

private lemma parts : ∀ i : Partition4,
    (rep i).partition.parts = match i with
      | p1111 => {1,1,1,1}
      | p211 => {2,1,1}
      | p22 => {2,2}
      | p31 => {3,1}
      | p4 => {4} := by
  decide +kernel

private lemma partsCl (g : S) : g.partition.parts = (rep (cl g)).partition.parts := by
  apply onRep (f := fun x => x.partition.parts) _ g
  intro x y
  simp only [parts_partition, ← sum_cycleType, cycleType_conj]

section
variable {A : Type} [DecidableEq A] (f : A → P)

private noncomputable def H (s : Finset A) (n : ℕ) : P :=
  ∑ t ∈ s.sym n, (t.1.map f).prod

private lemma hz (s : Finset A) : H f s 0 = 1 := by
  simp [H, Finset.sym_zero]
  rfl

private lemma he (n : ℕ) : H f ∅ (n+1) = 0 := by
  simp [H]

private lemma hs {a : A} {s : Finset A} (ha : a ∉ s) (n : ℕ) :
    H f (insert a s) (n+1) = f a * H f (insert a s) n + H f s (n+1) := by
  unfold H
  rw [← Finset.sum_filter_add_sum_filter_not ((insert a s).sym (n+1)) (fun t => a ∈ t)]
  congr 1
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun t _ => Sym.cons a t) ?_ ?_ ?_ ?_
    · intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_sym_iff.mpr ?_, Sym.mem_cons_self _ _⟩
      intro b hb
      rcases Sym.mem_cons.mp hb with rfl | hb
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_sym_iff.mp ht b hb
    · exact fun t _ u _ h => (Sym.cons_inj_right _ _ _).mp h
    · intro t ht
      obtain ⟨h, e⟩ := Finset.mem_filter.mp ht
      refine ⟨t.erase a e, Finset.mem_sym_iff.mpr ?_, Sym.cons_erase e⟩
      intro b hb
      exact Finset.mem_sym_iff.mp h b (by
        have h' := Sym.mem_cons_of_mem (b := a) hb
        rwa [Sym.cons_erase] at h')
    · intro t _
      simp [Sym.cons]
  · suffices h : ((insert a s).sym (n+1)).filter (fun t => a ∉ t) = s.sym (n+1) by rw [h]
    ext t
    rw [Finset.mem_filter, Finset.mem_sym_iff, Finset.mem_sym_iff]
    constructor
    · rintro ⟨h, e⟩ b hb
      exact (Finset.mem_insert.mp (h b hb)).resolve_left (fun eq => e (eq ▸ hb))
    · intro h
      exact ⟨fun b hb => Finset.mem_insert_of_mem (h b hb), fun e => ha (h a e)⟩

private lemma hOne (s : Finset A) : H f s 1 = ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp [he]
  | insert a s ha ih => rw [hs f ha 0, hz, mul_one, Finset.sum_insert ha, ih]

private lemma hTwo (s : Finset A) :
    2 * H f s 2 = (∑ i ∈ s, f i)^2 + ∑ i ∈ s, f i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [he]
  | insert a s ha ih =>
    rw [hs f ha 1, hOne, Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]
    ring

end

private noncomputable abbrev p (n : ℕ) := psum (Fin 4) ℚ n

private lemma ple :
    8 * plethysmH2H2 = p 1 ^ 4 + 2 * p 1 ^ 2 * p 2 + 3 * p 2 ^ 2 + 2 * p 4 := by
  let f : Sym (Fin 4) 2 → P := fun t => (t.1.map X).prod
  have hp : plethysmH2H2 = H f Finset.univ 2 := by
    simp only [plethysmH2H2, hsymm, H, Finset.sym_univ, map_sum,
      map_multiset_prod, Multiset.map_map, Function.comp_def, aeval_X, f]
  have h1 := hTwo f Finset.univ
  rw [← hp] at h1
  have h2 : 2 * ∑ s, f s = p 1 ^ 2 + p 2 := by
    simpa only [pow_one, f, H, Finset.sym_univ, p, psum] using hTwo (X : Fin 4 → P) Finset.univ
  have h3 : 2 * ∑ s, f s ^ 2 = p 2 ^ 2 + p 4 := by
    have hsq (s : Sym (Fin 4) 2) : f s ^ 2 = (s.1.map fun i => X i ^ 2).prod := by
      simp [f, ← Multiset.prod_map_pow]
    simp_rw [hsq]
    have q := hTwo (fun i : Fin 4 => (X i : P) ^ 2) Finset.univ
    simp only [H, Finset.sym_univ] at q
    rw [q]
    unfold p psum
    refine congrArg (fun t : P => (∑ i : Fin 4, (X i : P)^2)^2 + t) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linear_combination 4 * h1 + (2 * (∑ s, f s) + p 1 ^ 2 + p 2) * h2 + 2 * h3

private lemma allSum {M : Type} [AddCommMonoid M] (f : Partition4 → M) :
    ∑ i, f i = f p4 + (f p31 + (f p22 + (f p211 + f p1111))) := by
  rw [show (Finset.univ : Finset Partition4) = {p4,p31,p22,p211,p1111} from rfl]
  simp

private def row (a b c d e : ℚ) : Partition4 → ℚ
  | p4 => a
  | p31 => b
  | p22 => c
  | p211 => d
  | p1111 => e

private def tab : Partition4 → Partition4 → ℚ
  | p4 => row 1 1 1 1 1
  | p31 => row (-1) 0 (-1) 1 3
  | p22 => row 0 (-1) 2 0 2
  | p211 => row 1 0 (-1) (-1) 3
  | p1111 => row (-1) 1 1 (-1) 1

private lemma values : ∀ i j, irredChar4 i (rep j) = tab i j := by decide +kernel

private lemma pp (i : Partition4) :
    psumPart (Fin 4) ℚ (rep i).partition = match i with
      | p4 => p 4
      | p31 => p 3 * p 1
      | p22 => p 2 ^ 2
      | p211 => p 2 * p 1 ^ 2
      | p1111 => p 1 ^ 4 := by
  unfold psumPart
  rw [parts]
  cases i <;> simp [p, pow_succ, mul_assoc]

private lemma frob (i : Partition4) :
    frobeniusChar 4 (irredChar4 i) =
      (24 : ℚ)⁻¹ • ∑ j, size j • (C (tab i j) * psumPart (Fin 4) ℚ (rep j).partition) := by
  have hc : (Fintype.card (Fin 2 × Fin 2)).factorial = 24 := by decide
  unfold frobeniusChar
  rw [hc, Nat.cast_ofNat]
  have h (g : S) : C (irredChar4 i g) * psumPart (Fin 4) ℚ g.partition =
      C (irredChar4 i (rep (cl g))) * psumPart (Fin 4) ℚ (rep (cl g)).partition := by
    unfold psumPart
    rw [chars i g, partsCl g]
  rw [byClass _ h]
  simp_rw [values]

private lemma hu (n : ℕ) :
    hsymm (Fin 4) ℚ n = H X (insert 0 (insert 1 (insert 2 (insert 3 ∅)))) n := by
  have hu' : (Finset.univ : Finset (Fin 4)) = insert 0 (insert 1 (insert 2 (insert 3 ∅))) :=
    by decide
  rw [← hu']
  simp only [H, Finset.sym_univ, hsymm]

private lemma eu :
    esymm (Fin 4) ℚ 4 = (X 0 : P) * X 1 * X 2 * X 3 := by
  have h : ((Finset.univ : Finset (Fin 4)).powersetCard 4) = {Finset.univ} := by decide
  rw [esymm, h, Finset.sum_singleton, Fin.prod_univ_four]

set_option maxHeartbeats 3000000 in
private lemma sch (i : Partition4) : frobeniusChar 4 (irredChar4 i) = schur4 i := by
  rw [frob, inv_smul_eq_iff₀ (by norm_num : (24 : ℚ) ≠ 0), allSum]
  simp only [pp, sizes, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  have last (n : ℕ) : H X ({3} : Finset (Fin 4)) (n+1) = X 3 * H X {3} n + H X ∅ (n+1) :=
    hs X (by decide : (3 : Fin 4) ∉ (∅ : Finset _)) n
  cases i <;> norm_num [map_ofNat, tab, row, schur4, eu, p, psum, Fin.sum_univ_four, hu]
  all_goals
    try simp only [hs X (by decide : (0 : Fin 4) ∉ ({1,2,3} : Finset _)),
      hs X (by decide : (1 : Fin 4) ∉ ({2,3} : Finset _)),
      hs X (by decide : (2 : Fin 4) ∉ ({3} : Finset _)),
      last, hz, he]
  all_goals ring

private lemma linSum (c : Partition4 → ℚ) (s : Finset Partition4) :
    frobeniusChar 4 (fun g => ∑ i ∈ s, c i * irredChar4 i g) =
      ∑ i ∈ s, c i • schur4 i := by
  induction s using Finset.induction_on with
  | empty => simp [frobeniusChar]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [(lin _ 4 _ _ 1).1, (lin _ 4 _ (irredChar4 i) (c i)).2, ih, sch]

set_option maxHeartbeats 1500000 in
private lemma expansion (f : S → ℚ) (hf : ClassFn f) :
    (∀ g, f g = ∑ i, charInner S f (irredChar4 i) * irredChar4 i g) ∧
    frobeniusChar 4 f = ∑ i, charInner S f (irredChar4 i) • schur4 i := by
  have h (g : S) : f g = ∑ i, charInner S f (irredChar4 i) * irredChar4 i g := by
    rw [onRep hf g]
    simp only [inner f (onRep hf), fun i => chars i g, allSum, sizes, values]
    cases cl g <;> norm_num [tab, row] <;> ring
  refine ⟨h, ?_⟩
  exact (congrArg (frobeniusChar 4) (funext h)).trans
    (linSum (fun i => charInner S f (irredChar4 i)) _)

private noncomputable abbrev ind := indChar (wreathSubgroup 2 2) (fun _ => 1)

private lemma indClass : ClassFn ind := invariant _ _

private def block (g : S) : Prop :=
  ∀ i j k : Fin 2, (g (i,j)).1 = (g (i,k)).1

private instance decBlock (g : S) : Decidable (block g) := by
  unfold block
  infer_instance

private def count (g : S) := (Finset.univ.filter fun x : S => block (x⁻¹*g*x)).card

open Classical in
private lemma indVal (g : S) : ind g = (8 : ℚ)⁻¹ * count g := by
  have e : Fintype.card (wreathSubgroup 2 2) = 8 := by
    rw [cardinal _ _ (by decide)]
    rfl
  unfold ind indChar count
  rw [e, Nat.cast_ofNat, Finset.card_filter]
  simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> first | rfl | contradiction

set_option maxHeartbeats 2000000 in
private lemma mult (i : Partition4) :
    charInner S ind (irredChar4 i) = if i = p4 ∨ i = p22 then 1 else 0 := by
  rw [inner _ (onRep indClass)]
  simp only [indVal, values]
  revert i
  decide +kernel

private lemma degree : ind 1 = 3 := by
  rw [indVal]
  decide +kernel

private lemma pleSchur : plethysmH2H2 = schur4 p4 + schur4 p22 := by
  rw [← sch, ← sch, frob, frob, ← smul_add, eq_inv_smul_iff₀ (by norm_num : (24 : ℚ) ≠ 0)]
  simp only [allSum, pp, sizes, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  norm_num [tab, row, map_ofNat]
  have h := ple
  norm_num at h
  linear_combination 3 * h

private lemma indFrob : frobeniusChar 4 ind = plethysmH2H2 := by
  rw [(expansion _ indClass).2, pleSchur, allSum]
  simp [mult]

end Work224359

open Work224359 in
theorem OMA.solution : type_of% @OMA.S_mo_224359.main := by
  refine ⟨cardinal, ?_, lin, ortho, sch, expansion, indFrob, mult, pleSchur, degree⟩
  intro G _ _ H ψ
  exact ⟨invariant H ψ, reciprocity H ψ⟩
