import OMAStatements.S_mo_265523
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

namespace OMA.S_mo_265523.Proof

private lemma ε_curv {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) (C : S1Connection D) :
    D.ε (D.d C.θ) = D.d C.θ := by
  rw [D.ε_d, C.ε_θ, map_neg, neg_neg]

private lemma ι_curv_pow_mul {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) (C : S1Connection D) (k : ℕ) (x : E) :
    D.ι ((D.d C.θ) ^ k * x) = (D.d C.θ) ^ k * D.ι x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, D.ι_leibniz, C.ι_curv, zero_mul, zero_add, ε_curv, ih, ← mul_assoc]

private lemma d_curv_pow_mul {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) (C : S1Connection D) (k : ℕ) (x : E) :
    D.d ((D.d C.θ) ^ k * x) = (D.d C.θ) ^ k * D.d x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, D.d_leibniz, D.d_sq, zero_mul, zero_add, ε_curv, ih, ← mul_assoc]

private lemma ι_chernWeilMap {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (f : Fin (N + 1) → E) :
    D.ι (chernWeilMap D C N f) = 0 := by
  change D.ι (∑ k : Fin (N + 1), ((D.d C.θ) ^ k.val * f k - (D.d C.θ) ^ k.val * C.θ * D.ι (f k))) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_sub, mul_assoc ((D.d C.θ) ^ k.val), ι_curv_pow_mul, ι_curv_pow_mul,
    D.ι_leibniz, C.ι_θ, one_mul, D.ι_sq, mul_zero, add_zero, sub_self]

private lemma d_ι_of_mem_inv {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) {a : E} (ha : a ∈ invSubmodule D) :
    D.d (D.ι a) = -D.ι (D.d a) := by
  have h : lieDeriv D a = 0 := ha
  simp only [lieDeriv, LinearMap.add_apply, LinearMap.comp_apply] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma cartanDiff_sq {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) (N : ℕ) (f : Fin (N + 1) → E) (hf : ∀ k, f k ∈ invSubmodule D) :
    cartanDiff D N (cartanDiff D N f) = 0 := by
  ext k
  simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs
  · exact D.d_sq (f k)
  · rw [map_sub, D.d_sq, zero_sub, d_ι_of_mem_inv D (hf _), neg_neg, sub_self]
  · rw [map_sub, D.d_sq, zero_sub, map_sub, D.ι_sq, sub_zero,
      d_ι_of_mem_inv D (hf _), neg_neg, sub_self]

private lemma d_chernWeilMap {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) (C : S1Connection D) (N : ℕ)
    (hΩ : (D.d C.θ) ^ (N + 1) = 0) (f : Fin (N + 1) → E) (hf : ∀ k, f k ∈ invSubmodule D) :
    D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f) := by
  change D.d (∑ k : Fin (N + 1), ((D.d C.θ) ^ k.val * f k - (D.d C.θ) ^ k.val * C.θ * D.ι (f k))) =
    ∑ k : Fin (N + 1), ((D.d C.θ) ^ k.val * cartanDiff D N f k -
      (D.d C.θ) ^ k.val * C.θ * D.ι (cartanDiff D N f k))
  rw [map_sum]
  have hl : ∀ k : Fin (N + 1),
      D.d ((D.d C.θ) ^ k.val * f k - (D.d C.θ) ^ k.val * C.θ * D.ι (f k)) =
      ((D.d C.θ) ^ k.val * D.d (f k) - (D.d C.θ) ^ k.val * C.θ * D.ι (D.d (f k))) -
        (D.d C.θ) ^ (k.val + 1) * D.ι (f k) := by
    intro k
    rw [map_sub, d_curv_pow_mul, mul_assoc ((D.d C.θ) ^ k.val), d_curv_pow_mul,
      D.d_leibniz, C.ε_θ, d_ι_of_mem_inv D (hf k), neg_mul, mul_neg, neg_neg]
    simp only [mul_add, ← mul_assoc, ← pow_succ]
    abel
  have hr : ∀ k : Fin (N + 1),
      (D.d C.θ) ^ k.val * cartanDiff D N f k -
        (D.d C.θ) ^ k.val * C.θ * D.ι (cartanDiff D N f k) =
      ((D.d C.θ) ^ k.val * D.d (f k) - (D.d C.θ) ^ k.val * C.θ * D.ι (D.d (f k))) -
        if h : k.val = 0 then 0 else (D.d C.θ) ^ k.val * D.ι (f ⟨k.val - 1, by omega⟩) := by
    intro k
    simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · simp
    · rw [mul_sub, map_sub, D.ι_sq, sub_zero]
      abel
  simp_rw [hl, hr, Finset.sum_sub_distrib]
  congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_last, hΩ, zero_mul, add_zero, Fin.val_zero, ↓reduceDIte, zero_add,
    Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k _
  rfl

private lemma part1 {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (A : Submodule R E)
    (hA : A ≤ invSubmodule D)
    (_hAdι : ∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A)
    (hΩ : (D.d C.θ) ^ (N + 1) = 0) :
    (∀ f : Fin (N + 1) → E, (∀ k, f k ∈ A) →
      cartanDiff D N (cartanDiff D N f) = 0 ∧
      chernWeilMap D C N f ∈ basicSubmodule D ∧
      D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f)) ∧
    (∃ HΦ : CartanCohomology D N A →ₗ[R] BasicCohomology D,
      ∀ (f : Fin (N + 1) → E)
        (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N))
        (hΦ : chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
        HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
          Submodule.Quotient.mk ⟨chernWeilMap D C N f, hΦ⟩) := by
  have chain (f : Fin (N + 1) → E) (hf : ∀ k, f k ∈ A) :=
    d_chernWeilMap D C N hΩ f (fun k => hA (hf k))
  have basic (f : Fin (N + 1) → E) (hf : ∀ k, f k ∈ A) :
      chernWeilMap D C N f ∈ basicSubmodule D := by
    refine ⟨ι_chernWeilMap D C N f, ?_⟩
    change D.d (D.ι (chernWeilMap D C N f)) + D.ι (D.d (chernWeilMap D C N f)) = 0
    rw [ι_chernWeilMap, map_zero, zero_add, chain f hf, ι_chernWeilMap]
  refine ⟨fun f hf => ⟨cartanDiff_sq D N f (fun k => hA (hf k)), basic f hf, chain f hf⟩, ?_⟩
  let subA : Submodule R (Fin (N + 1) → E) := Submodule.pi Set.univ (fun _ => A)
  let Z₁ : Submodule R (Fin (N + 1) → E) := subA ⊓ LinearMap.ker (cartanDiff D N)
  let Z₂ : Submodule R E := basicSubmodule D ⊓ LinearMap.ker D.d
  let φ : Z₁ →ₗ[R] Z₂ :=
    ((chernWeilMap D C N).comp Z₁.subtype).codRestrict Z₂ (fun x => by
      have hx : ∀ k, x.1 k ∈ A := fun k => x.2.1 k (Set.mem_univ k)
      have hz : cartanDiff D N x.1 = 0 := x.2.2
      refine ⟨basic x.1 hx, ?_⟩
      change D.d (chernWeilMap D C N x.1) = 0
      rw [chain x.1 hx, hz, map_zero])
  let B₁ : Submodule R Z₁ := (LinearMap.range ((cartanDiff D N).domRestrict subA)).comap Z₁.subtype
  let B₂ : Submodule R Z₂ := (LinearMap.range (D.d.domRestrict (basicSubmodule D))).comap Z₂.subtype
  have hB : B₁ ≤ B₂.comap φ := by
    intro x hx
    rcases hx with ⟨g, hg⟩
    have hgA : ∀ k, g.1 k ∈ A := fun k => g.2 k (Set.mem_univ k)
    refine ⟨⟨chernWeilMap D C N g.1, basic g.1 hgA⟩, ?_⟩
    change D.d (chernWeilMap D C N g.1) = chernWeilMap D C N x.1
    rw [chain g.1 hgA]
    exact congrArg (chernWeilMap D C N) hg
  refine ⟨Submodule.mapQ B₁ B₂ φ hB, ?_⟩
  intro f hf hΦ
  rfl

open TrivSqZeroExt

private abbrev Model (K : Type) := DualNumber (DualNumber K)

private def contraction {K : Type} [CommRing K] : Model K →ₗ[K] Model K where
  toFun x := inl x.snd
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact (add_zero (0 : DualNumber K)).symm
  map_smul' r x := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact (smul_zero r : r • (0 : DualNumber K) = 0).symm

private def differential {K : Type} [CommRing K] (curv : DualNumber K) :
    Model K →ₗ[K] Model K where
  toFun x := inl (curv * x.snd)
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact mul_add curv x.snd y.snd
    · exact (add_zero (0 : DualNumber K)).symm
  map_smul' r x := by
    apply TrivSqZeroExt.ext
    · exact mul_smul_comm r curv x.snd
    · exact (smul_zero r : r • (0 : DualNumber K) = 0).symm

private def parity {K : Type} [CommRing K] : Model K →ₗ[K] Model K where
  toFun x := (x.fst, -x.snd)
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact neg_add _ _
  map_smul' r x := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact (smul_neg r x.snd).symm

private lemma model_mul_snd {K : Type} [CommRing K] (x y : Model K) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  rfl

private def modelD {K : Type} [CommRing K] (curv : DualNumber K) : S1DGA K (Model K) where
  d := differential curv
  ι := contraction (K := K)
  ε := parity (K := K)
  d_sq x := by
    change inl (curv * 0) = (0 : Model K)
    rw [mul_zero]
    rfl
  ι_sq _ := by rfl
  ε_invol x := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact neg_neg _
  ε_mul x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change -(x * y).snd = ((parity (K := K) x) * (parity (K := K) y)).snd
      rw [model_mul_snd, model_mul_snd]
      change -(x.fst * y.snd + x.snd * y.fst) = x.fst * -y.snd + -x.snd * y.fst
      ring
  ε_one := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact neg_zero
  ε_d x := by
    apply TrivSqZeroExt.ext
    · change curv * x.snd = -(curv * -x.snd)
      rw [mul_neg, neg_neg]
    · change -(0 : DualNumber K) = -0
      rfl
  ε_ι x := by
    apply TrivSqZeroExt.ext
    · change x.snd = - -x.snd
      exact (neg_neg x.snd).symm
    · change -(0 : DualNumber K) = -0
      rfl
  d_leibniz x y := by
    apply TrivSqZeroExt.ext
    · change curv * (x * y).snd = curv * x.snd * y.fst + x.fst * (curv * y.snd)
      rw [model_mul_snd]
      ring
    · change (0 : DualNumber K) = (inl (curv * x.snd) * y).snd +
        (parity (K := K) x * inl (curv * y.snd)).snd
      rw [model_mul_snd, model_mul_snd]
      change 0 = (curv * x.snd * y.snd + 0 * y.fst) +
        (x.fst * 0 + -x.snd * (curv * y.snd))
      ring
  ι_leibniz x y := by
    apply TrivSqZeroExt.ext
    · change (x * y).snd = x.snd * y.fst + x.fst * y.snd
      rw [model_mul_snd, add_comm]
    · change (0 : DualNumber K) = (inl x.snd * y).snd + (parity (K := K) x * inl y.snd).snd
      rw [model_mul_snd, model_mul_snd]
      change 0 = (x.snd * y.snd + 0 * y.fst) + (x.fst * 0 + -x.snd * y.snd)
      ring

private def modelC {K : Type} [CommRing K] (curv : DualNumber K) : S1Connection (modelD curv) where
  θ := inr 1
  ε_θ := by
    apply TrivSqZeroExt.ext
    · exact (neg_zero : -(0 : DualNumber K) = 0).symm
    · rfl
  ι_θ := rfl
  ι_curv := by rfl

private def scalar {K : Type} [CommRing K] : K →ₗ[K] Model K :=
  Algebra.linearMap K (Model K)

private abbrev coeffs (K : Type) [CommRing K] : Submodule K (Model K) :=
  LinearMap.range (scalar (K := K))

private lemma model_d_zero {K : Type} [CommRing K] (curv : DualNumber K)
    {x : Model K} (hx : x.snd = 0) : (modelD curv).d x = 0 := by
  change inl (curv * x.snd) = (0 : Model K)
  rw [hx, mul_zero, inl_zero]

private lemma model_ι_zero {K : Type} [CommRing K] (curv : DualNumber K)
    {x : Model K} (hx : x.snd = 0) : (modelD curv).ι x = 0 := by
  change inl x.snd = (0 : Model K)
  rw [hx, inl_zero]

private lemma model_basic {K : Type} [CommRing K] (curv : DualNumber K) (x : Model K) :
    x ∈ basicSubmodule (modelD curv) ↔ x.snd = 0 := by
  constructor
  · intro hx
    exact congrArg TrivSqZeroExt.fst (show (modelD curv).ι x = 0 from hx.1)
  · intro hx
    have hi := model_ι_zero curv hx
    have hd := model_d_zero curv hx
    refine ⟨hi, ?_⟩
    change (modelD curv).d ((modelD curv).ι x) + (modelD curv).ι ((modelD curv).d x) = 0
    rw [hi, hd, map_zero, map_zero, add_zero]

private lemma coeff_snd {K : Type} [CommRing K] {x : Model K} (hx : x ∈ coeffs K) :
    x.snd = 0 := by
  obtain ⟨r, rfl⟩ := hx
  rfl

private lemma coeff_inner_snd {K : Type} [CommRing K] {x : Model K} (hx : x ∈ coeffs K) :
    x.fst.snd = 0 := by
  obtain ⟨r, rfl⟩ := hx
  rfl

private lemma model_curv {K : Type} [CommRing K] (curv : DualNumber K) :
    (modelD curv).d (modelC curv).θ = (inl curv : Model K) := by
  change inl (curv * 1) = inl curv
  rw [mul_one]

private lemma model_curv_sq {K : Type} [CommRing K] (curv : DualNumber K)
    (h : curv * curv = 0) : ((modelD curv).d (modelC curv).θ) ^ 2 = 0 := by
  rw [model_curv, pow_two]
  apply TrivSqZeroExt.ext
  · exact h
  · rw [model_mul_snd]
    change curv * 0 + 0 * curv = 0
    simp

private lemma model_diff_coeffs {K : Type} [CommRing K] (curv : DualNumber K)
    (f : Fin 3 → Model K) (hf : ∀ k, f k ∈ coeffs K) :
    cartanDiff (modelD curv) 2 f = 0 := by
  funext k
  simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs
  · exact model_d_zero curv (coeff_snd (hf k))
  · rw [model_d_zero curv (coeff_snd (hf k)), model_ι_zero curv (coeff_snd (hf _)), sub_zero]

private lemma model_eval {K : Type} [CommRing K] (curv : DualNumber K)
    (h : curv * curv = 0) (f : Fin 3 → Model K) (hf : ∀ k, f k ∈ coeffs K) :
    chernWeilMap (modelD curv) (modelC curv) 2 f = f 0 + inl curv * f 1 := by
  let Ω := (modelD curv).d (modelC curv).θ
  change ∑ k : Fin 3, (Ω ^ k.val * f k - Ω ^ k.val * (modelC curv).θ * (modelD curv).ι (f k)) = _
  rw [Fin.sum_univ_three]
  rw [model_ι_zero curv (coeff_snd (hf 0)), model_ι_zero curv (coeff_snd (hf 1)),
    model_ι_zero curv (coeff_snd (hf 2))]
  have hsq : Ω ^ 2 = 0 := model_curv_sq curv h
  have he : Ω = inl curv := model_curv curv
  change (Ω ^ 0 * f 0 - Ω ^ 0 * (modelC curv).θ * 0) +
    (Ω ^ 1 * f 1 - Ω ^ 1 * (modelC curv).θ * 0) +
    (Ω ^ 2 * f 2 - Ω ^ 2 * (modelC curv).θ * 0) = _
  simp only [hsq, mul_zero, sub_zero, pow_zero, pow_one, one_mul, zero_mul, add_zero]
  rw [he]

private def poly {K : Type} [CommRing K] (a b c : K) (k : Fin 3) : Model K :=
  scalar (![a, b, c] k)

private lemma poly_coeffs {K : Type} [CommRing K] (a b c : K) (k : Fin 3) :
    poly a b c k ∈ coeffs K :=
  ⟨_, rfl⟩

private abbrev modelCartanCycles {K : Type} [CommRing K] (curv : DualNumber K) :
    Submodule K (Fin 3 → Model K) :=
  Submodule.pi Set.univ (fun _ => coeffs K) ⊓ LinearMap.ker (cartanDiff (modelD curv) 2)

private abbrev modelBasicCycles {K : Type} [CommRing K] (curv : DualNumber K) :
    Submodule K (Model K) :=
  basicSubmodule (modelD curv) ⊓ LinearMap.ker (modelD curv).d

private lemma model_cycle {K : Type} [CommRing K] (curv : DualNumber K)
    {f : Fin 3 → Model K} (hf : ∀ k, f k ∈ coeffs K) :
    f ∈ modelCartanCycles curv :=
  ⟨fun k _ => hf k, model_diff_coeffs curv f hf⟩

private lemma model_image_cycle {K : Type} [CommRing K] (curv : DualNumber K)
    (f : Fin 3 → Model K) :
    chernWeilMap (modelD curv) (modelC curv) 2 f ∈ modelBasicCycles curv := by
  let x := chernWeilMap (modelD curv) (modelC curv) 2 f
  have hx : x.snd = 0 := congrArg TrivSqZeroExt.fst (ι_chernWeilMap (modelD curv) (modelC curv) 2 f)
  exact ⟨(model_basic curv x).mpr hx, model_d_zero curv hx⟩

private def Compatible {K : Type} [CommRing K] (curv : DualNumber K)
    (HΦ : CartanCohomology (modelD curv) 2 (coeffs K) →ₗ[K] BasicCohomology (modelD curv)) : Prop :=
  ∀ (f : Fin 3 → Model K) (hf : f ∈ modelCartanCycles curv)
      (hΦ : chernWeilMap (modelD curv) (modelC curv) 2 f ∈ modelBasicCycles curv),
    HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
      Submodule.Quotient.mk ⟨chernWeilMap (modelD curv) (modelC curv) 2 f, hΦ⟩

private lemma model_inv {K : Type} [CommRing K] (curv : DualNumber K) :
    coeffs K ≤ invSubmodule (modelD curv) :=
  fun _ hx => ((model_basic curv _).mpr (coeff_snd hx)).2

private lemma model_closed {K : Type} [CommRing K] (curv : DualNumber K) :
    ∀ x ∈ coeffs K, (modelD curv).d x ∈ coeffs K ∧ (modelD curv).ι x ∈ coeffs K := by
  intro x hx
  rw [model_d_zero curv (coeff_snd hx), model_ι_zero curv (coeff_snd hx)]
  exact ⟨zero_mem _, zero_mem _⟩

private lemma model_curv_cube {K : Type} [CommRing K] (curv : DualNumber K)
    (h : curv * curv = 0) : ((modelD curv).d (modelC curv).θ) ^ 3 = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, model_curv_sq curv h, zero_mul]

private lemma model_pullback {K : Type} [Field K] (curv : DualNumber K) (h : curv * curv = 0) :
    ∃ HΦ : CartanCohomology (modelD curv) 2 (coeffs K) →ₗ[K] BasicCohomology (modelD curv),
      Compatible curv HΦ ∧ ¬ Function.Injective HΦ := by
  obtain ⟨_, HΦ, hΦ⟩ := part1 (modelD curv) (modelC curv) 2 (coeffs K)
    (model_inv curv) (model_closed curv) (model_curv_cube curv h)
  refine ⟨HΦ, hΦ, ?_⟩
  intro hinj
  let f : Fin 3 → Model K := poly 0 0 1
  have hf := model_cycle curv (poly_coeffs (0 : K) 0 1)
  have he : chernWeilMap (modelD curv) (modelC curv) 2 f = 0 := by
    rw [model_eval curv h f (poly_coeffs (0 : K) 0 1)]
    change scalar (0 : K) + inl curv * scalar (0 : K) = 0
    simp
  have he' : (⟨_, model_image_cycle curv f⟩ : modelBasicCycles curv) = 0 := Subtype.ext he
  have hz : HΦ (Submodule.Quotient.mk ⟨f, hf⟩) = HΦ 0 := by
    rw [hΦ f hf (model_image_cycle curv f), he', map_zero]
    rfl
  have hq := hinj hz
  rw [Submodule.Quotient.mk_eq_zero] at hq
  rcases hq with ⟨g, hg⟩
  change cartanDiff (modelD curv) 2 g.val = f at hg
  rw [model_diff_coeffs curv g.val (fun k => g.property k (Set.mem_univ k))] at hg
  have hone : (0 : K) = 1 := congrArg (fun p : Fin 3 → Model K => (p 2).fst.fst) hg
  exact zero_ne_one hone

private lemma model_not_surj {K : Type} [Field K]
    (HΦ : CartanCohomology (modelD (0 : DualNumber K)) 2 (coeffs K) →ₗ[K]
      BasicCohomology (modelD (0 : DualNumber K))) (hΦ : Compatible 0 HΦ) :
    ¬ Function.Surjective HΦ := by
  intro hsurj
  let α : Model K := inl (DualNumber.eps : DualNumber K)
  have hα : α ∈ modelBasicCycles (0 : DualNumber K) :=
    ⟨(model_basic 0 α).mpr rfl, model_d_zero 0 rfl⟩
  obtain ⟨q, hq⟩ := hsurj (Submodule.Quotient.mk ⟨α, hα⟩)
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [hΦ f hf (model_image_cycle 0 f), Submodule.Quotient.eq] at hq
  rcases hq with ⟨g, hg⟩
  change (modelD (0 : DualNumber K)).d g.val =
    chernWeilMap (modelD (0 : DualNumber K)) (modelC (0 : DualNumber K)) 2 f - α at hg
  rw [model_d_zero 0 ((model_basic 0 g.val).mp g.property)] at hg
  have he := sub_eq_zero.mp hg.symm
  have hfA : ∀ k, f k ∈ coeffs K := fun k => hf.1 k (Set.mem_univ k)
  rw [model_eval 0 (mul_zero _) f hfA, inl_zero, zero_mul, add_zero] at he
  have hone : (f 0).fst.snd = (1 : K) := congrArg (fun v : Model K => v.fst.snd) he
  exact zero_ne_one ((coeff_inner_snd (hfA 0)).symm.trans hone)

private lemma model_surj {K : Type} [Field K]
    (HΦ : CartanCohomology (modelD (DualNumber.eps : DualNumber K)) 2 (coeffs K) →ₗ[K]
      BasicCohomology (modelD (DualNumber.eps : DualNumber K)))
    (hΦ : Compatible DualNumber.eps HΦ) : Function.Surjective HΦ := by
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let f := poly x.fst.fst x.fst.snd 0
  have hfA : ∀ k, f k ∈ coeffs K := poly_coeffs _ _ _
  have hx0 := (model_basic DualNumber.eps x).mp hx.1
  refine ⟨Submodule.Quotient.mk ⟨f, model_cycle _ hfA⟩, ?_⟩
  rw [hΦ f (model_cycle _ hfA) (model_image_cycle _ f)]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change chernWeilMap (modelD _) (modelC _) 2 f = x
  rw [model_eval _ DualNumber.eps_mul_eps f hfA]
  change (inl (inl x.fst.fst : DualNumber K) : Model K) +
    inl (DualNumber.eps : DualNumber K) * inl (inl x.fst.snd : DualNumber K) = x
  apply TrivSqZeroExt.ext
  · apply TrivSqZeroExt.ext
    · change x.fst.fst + 0 * x.fst.snd = x.fst.fst
      simp
    · change 0 + (0 * 0 + 1 * x.fst.snd) = x.fst.snd
      simp
  · change (0 : DualNumber K) + (inl (DualNumber.eps : DualNumber K) *
      (inl (inl x.fst.snd : DualNumber K) : Model K)).snd = x.snd
    rw [model_mul_snd, hx0]
    change 0 + (DualNumber.eps * 0 + 0 * inl x.fst.snd) = (0 : DualNumber K)
    simp

end OMA.S_mo_265523.Proof

open OMA.S_mo_265523.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_265523.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R E _ _ _ D C N A hA hAdι hΩ
    exact part1 D C N A hA hAdι hΩ
  · intro K _
    have h : (0 : DualNumber K) * 0 = 0 := mul_zero _
    obtain ⟨HΦ, hΦ, hi⟩ := model_pullback 0 h
    exact ⟨Model K, inferInstance, inferInstance, modelD 0, modelC 0, coeffs K,
      model_inv 0, model_closed 0, model_curv_cube 0 h, HΦ, hΦ, model_not_surj HΦ hΦ, hi⟩
  · intro K _
    have h : (DualNumber.eps : DualNumber K) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
    obtain ⟨HΦ, hΦ, hi⟩ := model_pullback DualNumber.eps h
    exact ⟨Model K, inferInstance, inferInstance, modelD DualNumber.eps, modelC DualNumber.eps,
      coeffs K, model_inv _, model_closed _, model_curv_cube _ h, HΦ, hΦ, model_surj HΦ hΦ, hi⟩
