import OMAStatements.S_mo_279384
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
open OMA.S_mo_279384

namespace OMA.Mo279384

private def ringHom {A B : Type} [CommRing A] [CommRing B]
    (φ : RingMap A B) : A →+* B where
  toFun := φ.toFun
  map_zero' := φ.map_zero
  map_one' := φ.map_one
  map_add' := φ.map_add
  map_mul' := φ.map_mul

private theorem finSum_eq_sum {A : Type} [AddCommMonoid A]
    (n : ℕ) (f : Fin n → A) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + f (Fin.last n)) (ih _)

private theorem finiteFamily {k K I : Type} [CommRing k] [CommRing K] [Finite I]
    (ι : RingMap k K) (f : I → K) (hf : ∀ i, IsAlgOver ι (f i)) :
    ∃ S : K → Prop, FinSpanSubalg ι S ∧ ∀ i, S (f i) := by
  let : Algebra k K := (ringHom ι).toAlgebra
  have hint (i : I) : IsIntegral k (f i) := by
    obtain ⟨d, c, _, hc⟩ := hf i
    refine ⟨Polynomial.X ^ d - ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ j.val,
      Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt c), ?_⟩
    change Polynomial.aeval (f i) _ = 0
    simp only [map_sub, map_sum, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_C]
    exact sub_eq_zero.mpr (hc.trans (finSum_eq_sum _ _))
  let S := Algebra.adjoin k (Set.range f)
  have hfg : S.toSubmodule.FG :=
    fg_adjoin_of_finite (Set.finite_range f) (by rintro _ ⟨i, rfl⟩; exact hint i)
  obtain ⟨n, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  refine ⟨fun x => x ∈ S, ⟨⟨S.algebraMap_mem, fun _ _ => S.add_mem,
    fun _ => S.neg_mem, fun _ _ => S.mul_mem⟩, n, b, ?_, ?_⟩,
    fun i => Algebra.subset_adjoin (Set.mem_range_self i)⟩
  · intro i
    change b i ∈ S.toSubmodule
    rw [← hb]
    exact Submodule.subset_span (Set.mem_range_self i)
  · intro x hx
    change x ∈ S.toSubmodule at hx
    rw [← hb] at hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
    refine ⟨c, ?_⟩
    rw [finSum_eq_sum]
    exact hc.symm

private theorem polyInv {k K : Type} [Field k] [Field K]
    (ι : RingMap k K) (S : K → Prop) (x : K)
    (hS : IsSubalg ι S) (hx : S x) (hpoly : HasNonzeroConstPoly ι x) : S x⁻¹ := by
  classical
  obtain ⟨hbase, hadd, hneg, hmul⟩ := hS
  obtain ⟨d, c, hc, hp⟩ := hpoly
  let a := c 0
  let t (j : Fin d) := ι.toFun (c j.succ) * x ^ j.val
  let y := x ^ d + ∑ j, t j
  have hpow (n : ℕ) : S (x ^ n) := by
    induction n with
    | zero => simpa only [pow_zero, ι.map_one] using hbase 1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hx
  have hsum (s : Finset (Fin d)) : S (∑ j ∈ s, t j) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, ι.map_zero] using hbase 0
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact hadd _ _ (hmul _ _ (hbase _) (hpow _)) ih
  have hy : S y := hadd _ _ (hpow d) (hsum Finset.univ)
  have ha : a ≠ 0 := by
    intro h
    apply hc
    change ι.toFun a = 0
    rw [h, ι.map_zero]
  have hxy : x * y = -ι.toFun a := by
    rw [finSum_eq_sum, Fin.sum_univ_succ] at hp
    change x ^ (d + 1) + (ι.toFun a * x ^ 0 +
      ∑ j : Fin d, ι.toFun (c j.succ) * x ^ (j.val + 1)) = 0 at hp
    simp only [pow_zero, mul_one, pow_succ] at hp
    have hs : (∑ j : Fin d, ι.toFun (c j.succ) * (x ^ j.val * x)) =
        x * ∑ j, t j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [t]
      ring
    rw [hs] at hp
    dsimp [y]
    linear_combination hp
  have hinv : x * (-(ι.toFun a⁻¹) * y) = 1 := by
    calc
      _ = -(ι.toFun a⁻¹) * (x * y) := by ring
      _ = ι.toFun (a⁻¹ * a) := by rw [hxy, ι.map_mul, neg_mul_neg]
      _ = 1 := by rw [inv_mul_cancel₀ ha, ι.map_one]
  rw [← eq_inv_of_mul_eq_one_right hinv]
  exact hmul _ _ (hneg _ (hbase _)) hy

private theorem partTwo : Part2 := by
  intro k K _ _ ι r m p M hM
  let f : Fin r × Fin m × Fin p → K := fun (i, j, l) => M i j l
  obtain ⟨L, hL, hf⟩ := finiteFamily ι f (fun (i, j, l) => hM i j l)
  exact ⟨L, fun i j l => ⟨M i j l, hf (i, j, l)⟩, hL, fun _ _ _ => rfl⟩

private theorem partFour : Part4 := by
  intro k K _ _ ι N r m M g hM hg hid hcomp
  let f : (Fin N × Fin r × Fin m) ⊕ (Fin N × Fin N × Fin r × Fin r) → K :=
    Sum.elim (fun (a, i, j) => M a i j) (fun (a, b, i, j) => g a b i j)
  have hfAlg : ∀ i, IsAlgOver ι (f i) := by
    rintro (⟨a, i, j⟩ | ⟨a, b, i, j⟩)
    · exact hM a i j
    · exact hg a b i j
  obtain ⟨L, hL, hf⟩ := finiteFamily ι f hfAlg
  exact ⟨L, fun a i j => ⟨M a i j, hf (.inl (a, i, j))⟩,
    fun a b i j => ⟨g a b i j, hf (.inr (a, b, i, j))⟩, hL,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun a i j => congrFun (congrFun (hid a) i) j,
    fun a b c i j => congrFun (congrFun (hcomp a b c) i) j⟩

private def unitVec (R : Type) [CommRing R] {r : ℕ} (i : Fin r) : Fin r → R :=
  fun j => if j = i then 1 else 0

private def repAddHom {R N : Type} [CommRing R] [AddCommGroup N]
    {act : ModAction R N} {r m : ℕ} {M : Fin r → Fin m → R}
    (f : CokerHom act M) : (Fin r → R) →+ N where
  toFun v := f.toFun (cokerMk M v)
  map_zero' := by
    let a := f.toFun (cokerMk M 0)
    have h := f.map_add (cokerMk M 0) (cokerMk M 0)
    change f.toFun (cokerMk M ((0 : Fin r → R) + 0)) = a + a at h
    rw [add_zero] at h
    change a = 0
    exact (add_left_cancel ((add_zero a).trans h)).symm
  map_add' v w := f.map_add (cokerMk M v) (cokerMk M w)

private theorem repFormula {R N : Type} [CommRing R] [AddCommGroup N]
    {act : ModAction R N} {r m : ℕ} {M : Fin r → Fin m → R}
    (f : CokerHom act M) (v : Fin r → R) :
    f.toFun (cokerMk M v) = ∑ i, act.smul (v i) (f.toFun (cokerMk M (unitVec R i))) := by
  have hv : (∑ i, v i • unitVec R i) = v := by
    funext j
    simp [Finset.sum_apply, unitVec, mul_ite]
  change repAddHom f v = _
  conv_lhs => rw [← hv, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    f.map_smul (v i) (cokerMk M (unitVec R i))

private abbrev actionModule {R N : Type} [CommRing R] [AddCommGroup N]
    (act : ModAction R N) : Module R N where
  smul := act.smul
  one_smul := act.one_smul
  mul_smul := act.mul_smul
  smul_zero := act.smul_zero
  zero_smul := act.zero_smul
  smul_add := act.smul_add
  add_smul := act.add_smul

private theorem cokerHom_eq {R N : Type} [CommRing R] [AddCommGroup N]
    {act : ModAction R N} {r m : ℕ} {M : Fin r → Fin m → R}
    {f g : CokerHom act M} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem partThree : Part3 := by
  intro R_L R_K N _ _ _ φ act r m M_L M_K f
  let : Module R_K N := actionModule act
  let w (i : Fin r) := f.toFun (cokerMk M_L (unitVec R_L i))
  let F : (Fin r → R_K) →ₗ[R_K] N :=
    { toFun := fun v => ∑ i, v i • w i
      map_add' := by
        intro v z
        change (∑ i, (v i + z i) • w i) = (∑ i, v i • w i) + ∑ i, z i • w i
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        change (∑ i, (a * v i) • w i) = a • ∑ i, v i • w i
        simp only [mul_smul, Finset.smul_sum] }
  have hcompare (v : Fin r → R_L) :
      F (fun i => φ.toFun (v i)) = f.toFun (cokerMk M_L v) :=
    (repFormula f v).symm
  have hcol (j : Fin m) : F (fun i => M_K i j) = 0 := by
    have hc : cokerMk M_L (fun i => M_L i j) = cokerMk M_L 0 := by
      apply Quotient.sound
      refine ⟨unitVec R_L j, ?_⟩
      intro i
      simp [finSum_eq_sum, unitVec, mul_ite]
    rw [hcompare (fun i => M_L i j), hc]
    exact (repAddHom f).map_zero
  have hrel (v z : Fin r → R_K) (h : CokerRel M_K v z) : F v = F z := by
    obtain ⟨u, hu⟩ := h
    have hdiff : v - z = ∑ j, u j • (fun i => M_K i j) := by
      funext i
      simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm (u _), ← finSum_eq_sum] using hu i
    apply sub_eq_zero.mp
    rw [← F.map_sub, hdiff, map_sum]
    simp only [map_smul, hcol, smul_zero, Finset.sum_const_zero]
  let g : CokerHom act M_K :=
    { toFun := Quotient.lift F hrel
      map_add := by
        intro x y
        induction x using Quotient.inductionOn with
        | _ v =>
          induction y using Quotient.inductionOn with
          | _ z => exact F.map_add v z
      map_smul := by
        intro a x
        induction x using Quotient.inductionOn with
        | _ v => exact F.map_smul a v }
  refine ⟨g, ?_, ?_⟩
  · intro x
    induction x using Quotient.inductionOn with
    | _ v => exact hcompare v
  · intro g' hg'
    have hb (i : Fin r) :
        baseChangeMap φ M_L (cokerMk M_L (unitVec R_L i)) =
          cokerMk M_K (unitVec R_K i) := by
      change cokerMk M_K (fun j => φ.toFun (unitVec R_L i j)) = _
      congr 1
      funext j
      by_cases h : j = i <;> simp [unitVec, h, φ.map_one, φ.map_zero]
    have hw (i : Fin r) : g'.toFun (cokerMk M_K (unitVec R_K i)) = w i := by
      rw [← hb, hg']
    have hfun : g'.toFun = g.toFun := by
      funext x
      induction x using Quotient.inductionOn with
      | _ v =>
        change g'.toFun (cokerMk M_K v) = F v
        rw [repFormula, show F v = ∑ i, act.smul (v i) (w i) from rfl]
        simp only [hw]
    exact cokerHom_eq hfun

end OMA.Mo279384

theorem OMA.solution : type_of% @OMA.S_mo_279384.main := by
  refine ⟨⟨?_, ?_⟩, OMA.Mo279384.partTwo, OMA.Mo279384.partThree, OMA.Mo279384.partFour⟩
  · intro k K _ _ ι s f hf
    exact OMA.Mo279384.finiteFamily ι f hf
  · intro k K _ _ ι S x hS hx hp
    exact OMA.Mo279384.polyInv ι S x hS hx hp
