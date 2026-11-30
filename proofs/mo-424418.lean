import OMAStatements.S_mo_424418
import Mathlib

namespace OMA.P_mo_424418

open Polynomial

abbrev K := AlgebraicClosure (ZMod 2)

lemma finite_good (L : Type) [Field L] [Fintype L] [CharP L 2] :
    ∃ μ : L →+ ZMod 2, ∀ x : L, x ≠ 0 → ∃ k : ℕ, μ (x ^ 2 ^ k) ≠ 0 := by
  let _ : Algebra (ZMod 2) L := ZMod.algebra L 2
  have : IsGalois (ZMod 2) L := inferInstance
  let b := IsGalois.normalBasis (ZMod 2) L
  refine ⟨(b.coord 1).toAddMonoidHom, fun x hx => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, b.repr x σ ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    have : b.repr x = 0 := Finsupp.ext h
    simpa using this
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 2) L).2 σ⁻¹
  have key : (b.coord 1).comp (σ⁻¹ : Gal(L/ZMod 2)).toLinearMap = b.coord σ := by
    refine b.ext fun ρ => ?_
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self]
    have h1 : (σ⁻¹ : Gal(L/ZMod 2)) (b ρ) = b (σ⁻¹ * ρ) := by
      rw [IsGalois.normalBasis_apply ρ, IsGalois.normalBasis_apply (σ⁻¹ * ρ)]
      rfl
    rw [h1, Module.Basis.repr_self]
    by_cases hρ : ρ = σ
    · subst hρ; simp
    · rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
      · intro h; exact hρ (h.symm)
      · intro h; apply hρ; rw [eq_comm, inv_mul_eq_one] at h; exact h.symm
  refine ⟨n, ?_⟩
  have hx2 : x ^ 2 ^ (n : ℕ) = (σ⁻¹ : Gal(L/ZMod 2)) x := by
    rw [← hn]
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  rw [hx2]
  have := LinearMap.congr_fun key x
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at this
  show b.coord 1 ((σ⁻¹ : Gal(L/ZMod 2)) x) ≠ 0
  rw [this, Module.Basis.coord_apply]
  exact hσ

lemma period_exists (x : K) : ∃ n : ℕ, 0 < n ∧ x ^ 2 ^ n = x := by
  have hint : IsIntegral (ZMod 2) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let F := IntermediateField.adjoin (ZMod 2) ({x} : Set K)
  haveI : FiniteDimensional (ZMod 2) F := IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite F := Module.finite_of_finite (ZMod 2)
  letI : Fintype F := Fintype.ofFinite F
  haveI : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card (⟨x, IntermediateField.subset_adjoin _ _ rfl⟩ : F)
  rw [hn] at h
  exact congrArg Subtype.val h

lemma pow_reduce (x : K) (n : ℕ) (hx : x ^ 2 ^ n = x) (k : ℕ) :
    x ^ 2 ^ k = x ^ 2 ^ (k % n) := by
  have hm : ∀ m : ℕ, x ^ 2 ^ (n * m) = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
  conv_lhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hm]

lemma good_of_finite
    (hfin : ∀ L : IntermediateField (ZMod 2) K, FiniteDimensional (ZMod 2) L →
      ∃ μ : L →+ ZMod 2, ∀ x : L, x ≠ 0 → ∃ k : ℕ, μ (x ^ 2 ^ k) ≠ 0) :
    ∃ l : K →+ ZMod 2, ∀ x : K, x ≠ 0 → ∃ k : ℕ, l (x ^ 2 ^ k) ≠ 0 := by
  classical
  letI : TopologicalSpace (ZMod 2) := ⊥
  haveI : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  choose N hNpos hN using period_exists
  let A : Finset K → Set (K → ZMod 2) := fun S =>
    {g | (∀ x ∈ S, ∀ y ∈ S, g (x + y) = g x + g y) ∧
      ∀ x ∈ S, x ≠ 0 → ∃ k < N x, g (x ^ 2 ^ k) ≠ 0}
  have hAnti : ∀ S T : Finset K, S ⊆ T → A T ⊆ A S := by
    intro S T hST g hg
    exact ⟨fun x hx y hy => hg.1 x (hST hx) y (hST hy), fun x hx => hg.2 x (hST hx)⟩
  have hclosed : ∀ S, IsClosed (A S) := by
    intro S
    have hP : ∀ x y : K, IsClosed {g : K → ZMod 2 | g (x + y) = g x + g y} := by
      intro x y
      have hc : Continuous fun g : K → ZMod 2 => (g (x + y), g x, g y) :=
        (continuous_apply _).prodMk ((continuous_apply _).prodMk (continuous_apply _))
      exact (isClosed_discrete
        {p : ZMod 2 × ZMod 2 × ZMod 2 | p.1 = p.2.1 + p.2.2}).preimage hc
    have hD : ∀ x : K, IsClosed {g : K → ZMod 2 | x ≠ 0 → ∃ k < N x, g (x ^ 2 ^ k) ≠ 0} := by
      intro x
      have hc : Continuous fun g : K → ZMod 2 => fun k : Fin (N x) => g (x ^ 2 ^ (k : ℕ)) :=
        continuous_pi fun k => continuous_apply _
      have := (isClosed_discrete
        {v : Fin (N x) → ZMod 2 | x ≠ 0 → ∃ k : Fin (N x), v k ≠ 0}).preimage hc
      convert this using 1
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
      constructor
      · intro h hx
        obtain ⟨k, hk, hk'⟩ := h hx
        exact ⟨⟨k, hk⟩, hk'⟩
      · intro h hx
        obtain ⟨k, hk'⟩ := h hx
        exact ⟨k, k.2, hk'⟩
    have : A S = (⋂ x ∈ S, ⋂ y ∈ S, {g : K → ZMod 2 | g (x + y) = g x + g y}) ∩
        ⋂ x ∈ S, {g : K → ZMod 2 | x ≠ 0 → ∃ k < N x, g (x ^ 2 ^ k) ≠ 0} := by
      ext g; simp [A]
    rw [this]
    exact (isClosed_biInter fun x _ => isClosed_biInter fun y _ => hP x y).inter
      (isClosed_biInter fun x _ => hD x)
  have hne : ∀ S, (A S).Nonempty := by
    intro S
    let L := IntermediateField.adjoin (ZMod 2) (S : Set K)
    haveI : FiniteDimensional (ZMod 2) L :=
      IntermediateField.finiteDimensional_adjoin fun x _ =>
        (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    obtain ⟨μ, hμ⟩ := hfin L inferInstance
    let ι : L →ₗ[ZMod 2] K := L.val.toLinearMap
    have hι : LinearMap.ker ι = ⊥ := LinearMap.ker_eq_bot.mpr Subtype.val_injective
    obtain ⟨r, hr⟩ := ι.exists_leftInverse_of_injective hι
    have hr' : ∀ y : L, r (y : K) = y := fun y => LinearMap.congr_fun hr y
    refine ⟨fun z => μ (r z), ?_, ?_⟩
    · intro x _ y _
      simp only [map_add]
    · intro x hx hx0
      let y : L := ⟨x, IntermediateField.subset_adjoin _ _ hx⟩
      have hy0 : y ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
      obtain ⟨k, hk⟩ := hμ y hy0
      refine ⟨k % N x, Nat.mod_lt _ (hNpos x), ?_⟩
      rw [← pow_reduce x (N x) (hN x) k]
      have : x ^ 2 ^ k = ((y ^ 2 ^ k : L) : K) := rfl
      simp only [this, hr']
      exact hk
  haveI : Nonempty (Finset K) := ⟨∅⟩
  have hdir : Directed (· ⊇ ·) A := by
    intro S T
    exact ⟨S ∪ T, hAnti _ _ Finset.subset_union_left, hAnti _ _ Finset.subset_union_right⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hdir hne
    (fun S => (hclosed S).isCompact) hclosed
  rw [Set.mem_iInter] at hg
  have hadd : ∀ x y : K, g (x + y) = g x + g y := by
    intro x y
    exact (hg {x, y}).1 x (by simp) y (by simp)
  refine ⟨AddMonoidHom.mk' g hadd, ?_⟩
  intro x hx
  obtain ⟨k, -, hk⟩ := (hg {x}).2 x (by simp) hx
  exact ⟨k, hk⟩

lemma good_exists : ∃ l : K →+ ZMod 2, ∀ x : K, x ≠ 0 → ∃ k : ℕ, l (x ^ 2 ^ k) ≠ 0 :=
  good_of_finite fun L _ => by
    have : Finite L := Module.finite_of_finite (ZMod 2)
    let : Fintype L := Fintype.ofFinite L
    exact finite_good L

open IntermediateField

lemma aeval_frob (p : (ZMod 2)[X]) (x : K) (t : ℕ) :
    aeval (x ^ 2 ^ t) p = (aeval x p) ^ 2 ^ t := by
  have h := Polynomial.hom_eval₂ p (algebraMap (ZMod 2) K) (iterateFrobenius K 2 t) x
  have hc : (iterateFrobenius K 2 t).comp (algebraMap (ZMod 2) K) = algebraMap (ZMod 2) K :=
    Subsingleton.elim _ _
  rw [hc] at h
  simpa [aeval_def, iterateFrobenius_def] using h.symm

lemma card_adj (x : K) : ∃ _ : Fintype (ZMod 2)⟮x⟯,
    Fintype.card (ZMod 2)⟮x⟯ = 2 ^ (minpoly (ZMod 2) x).natDegree := by
  have hi : IsIntegral (ZMod 2) x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional (ZMod 2) (ZMod 2)⟮x⟯ := IntermediateField.adjoin.finiteDimensional hi
  have : Finite (ZMod 2)⟮x⟯ := Module.finite_of_finite (ZMod 2)
  let _ : Fintype (ZMod 2)⟮x⟯ := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, IntermediateField.adjoin.finrank hi]

lemma pow_deg (x : K) : x ^ 2 ^ (minpoly (ZMod 2) x).natDegree = x := by
  obtain ⟨_, hc⟩ := card_adj x
  have := FiniteField.pow_card
    (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : (ZMod 2)⟮x⟯)
  rw [hc] at this
  exact congrArg Subtype.val this

lemma deg_pos (x : K) : 0 < (minpoly (ZMod 2) x).natDegree :=
  minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)

open Classical in
lemma deg_le (x : K) (t : ℕ) (ht : 0 < t) (hx : x ^ 2 ^ t = x) :
    (minpoly (ZMod 2) x).natDegree ≤ t := by
  obtain ⟨_, hc⟩ := card_adj x
  have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht.ne'
  have hmem : ∀ z ∈ (Finset.univ : Finset (ZMod 2)⟮x⟯).image Subtype.val,
      z ∈ ((X ^ 2 ^ t - X : K[X]).roots.toFinset) := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨⟨z, hz⟩, rfl⟩ := hz
    rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K h1)]
    simp only [IsRoot, eval_sub, eval_pow, eval_X]
    have hz' : z ∈ ((ZMod 2)⟮x⟯).toSubalgebra := hz
    rw [IntermediateField.adjoin_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨p, rfl⟩ := hz'
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← aeval_frob, hx, sub_self]
  have hle := Finset.card_le_card hmem
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, hc] at hle
  have h2 := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (FiniteField.X_pow_card_sub_X_natDegree_eq K h1).le)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (hle.trans h2)

open Classical in
lemma conj (x y : K) (h : minpoly (ZMod 2) x = minpoly (ZMod 2) y) :
    ∃ i : ℕ, y = x ^ 2 ^ i := by
  set d := (minpoly (ZMod 2) x).natDegree with hd
  have hx0 : minpoly (ZMod 2) x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hmap : (minpoly (ZMod 2) x).map (algebraMap (ZMod 2) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap (ZMod 2) K).injective).2 hx0
  let s := (Finset.range d).image (fun i => x ^ 2 ^ i)
  have hinj : Set.InjOn (fun i => x ^ 2 ^ i) (Finset.range d : Set ℕ) := by
    have key : ∀ i j, i < j → j < d → x ^ 2 ^ i ≠ x ^ 2 ^ j := by
      intro i j hij hj heq
      have h3 : x ^ 2 ^ (j - i) = x := by
        have hf : Function.Injective (iterateFrobenius K 2 i) := (iterateFrobenius K 2 i).injective
        apply hf
        simp only [iterateFrobenius_def]
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hij.le]
        exact heq.symm
      have := deg_le x (j - i) (Nat.sub_pos_of_lt hij) h3
      omega
    intro i hi j hj heq
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd heq (key i j hij hj)
    · exact hij
    · exact absurd heq.symm (key j i hij hi)
  have hsub : s ⊆ ((minpoly (ZMod 2) x).map (algebraMap (ZMod 2) K)).roots.toFinset := by
    intro z hz
    simp only [s, Finset.mem_image, Finset.mem_range] at hz
    obtain ⟨i, _, rfl⟩ := hz
    rw [Multiset.mem_toFinset, mem_roots hmap, IsRoot, eval_map, ← aeval_def, aeval_frob,
      minpoly.aeval, zero_pow (by positivity)]
  have hcard : ((minpoly (ZMod 2) x).map (algebraMap (ZMod 2) K)).roots.toFinset.card ≤ s.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le))
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hy : y ∈ ((minpoly (ZMod 2) x).map (algebraMap (ZMod 2) K)).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hmap, IsRoot, eval_map, ← aeval_def, h, minpoly.aeval]
  rw [← heq] at hy
  simp only [s, Finset.mem_image, Finset.mem_range] at hy
  obtain ⟨i, _, hi⟩ := hy
  exact ⟨i, hi.symm⟩

open Classical in
lemma card_fixed (t : ℕ) (ht : 0 < t) : 2 ^ t ≤ Nat.card {x : K // x ^ 2 ^ t = x} := by
  have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht.ne'
  have hfin : Finite {x : K // x ^ 2 ^ t = x} := by
    apply Set.Finite.to_subtype
    apply ((X ^ 2 ^ t - X : K[X]).roots.toFinset.finite_toSet).subset
    intro z (hz : z ^ 2 ^ t = z)
    simp only [Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K h1), IsRoot, eval_sub, eval_pow, eval_X,
      hz, sub_self]
  let f : GaloisField 2 t →ₐ[ZMod 2] K := IsAlgClosed.lift
  have hc := GaloisField.card 2 t ht.ne'
  let _ : Fintype (GaloisField 2 t) := Fintype.ofFinite _
  have hc' : Fintype.card (GaloisField 2 t) = 2 ^ t := by rw [← Nat.card_eq_fintype_card, hc]
  let g : GaloisField 2 t → {x : K // x ^ 2 ^ t = x} := fun z =>
    ⟨f z, by rw [← map_pow, ← hc', FiniteField.pow_card]⟩
  have hg : Function.Injective g := by
    intro a b hab
    exact f.toRingHom.injective (congrArg Subtype.val hab)
  have := Nat.card_le_card_of_injective g hg
  rwa [hc] at this

/-- the Frobenius automorphism of the algebraic closure -/
noncomputable def σ : RingAut K := frobeniusEquiv K 2

lemma sigma_apply (x : K) : σ x = x ^ 2 := frobeniusEquiv_apply K 2 x

lemma mul_apply' (g h : RingAut K) (x : K) : (g * h) x = g (h x) := rfl

lemma sigma_pow (n : ℕ) (x : K) : (σ ^ n) x = x ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply', sigma_apply, map_pow, ih, ← pow_mul, pow_succ]

lemma zpow_apply_add (a b : ℤ) (x : K) : (σ ^ a) ((σ ^ b) x) = (σ ^ (a + b)) x := by
  rw [zpow_add, mul_apply']

lemma fixed_zpow (n : ℕ) (x : K) (hx : x ^ 2 ^ n = x) (m : ℤ) : (σ ^ ((n : ℤ) * m)) x = x := by
  have h1 : σ ^ n ∈ MulAction.stabilizer (RingAut K) x := by
    rw [MulAction.mem_stabilizer_iff, RingAut.smul_def, sigma_pow, hx]
  have h2 := Subgroup.zpow_mem _ h1 m
  rw [MulAction.mem_stabilizer_iff, RingAut.smul_def, ← zpow_natCast, ← zpow_mul] at h2
  exact h2

lemma periodic_mod {α : Type*} (g : ℤ → α) (t : ℕ) (h : ∀ j, g j = g (j + t)) (j : ℤ) :
    g j = g (j % t) := by
  have hn : ∀ m : ℕ, ∀ i, g (i + t * m) = g i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro i
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, ← h, ih]
  have he : j % t = j + t * (-(j / t)) := by
    rw [Int.emod_def]; ring
  rcases Int.eq_nat_or_neg (-(j / t)) with ⟨m, hm | hm⟩
  · rw [he, hm, hn]
  · have : j = j % t + t * m := by rw [he, hm]; ring
    conv_lhs => rw [this]
    rw [hn]

end OMA.P_mo_424418

open OMA.P_mo_424418 OMA.S_mo_424418 in
theorem OMA.solution : type_of% @OMA.S_mo_424418.main := by
  obtain ⟨l, hl⟩ := good_exists
  set F : K → ℤ → ZMod 2 := fun x j => l ((σ ^ (-j)) x) with hF
  have hFz : ∀ x : K, ∀ j, F x j = l ((σ ^ (-j)) x) := fun _ _ => rfl
  have hperiod : ∀ (x : K) (n : ℕ), x ^ 2 ^ n = x → ∀ j, F x j = F x (j + n) := by
    intro x n hx j
    rw [hFz, hFz, neg_add, ← zpow_apply_add, show (-(n : ℤ)) = n * (-1) by ring,
      fixed_zpow n x hx]
  have hper : ∀ x : K, HasPeriod (F x) (minpoly (ZMod 2) x).natDegree :=
    fun x => ⟨deg_pos x, hperiod x _ (pow_deg x)⟩
  have key0 : ∀ z : K, (∀ j, F z j = 0) → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨k, hk⟩ := hl z hne
    apply hk
    have := hz (-(k : ℤ))
    rwa [hFz, neg_neg, zpow_natCast, sigma_pow] at this
  have hsub : ∀ x y : K, ∀ j, F (x - y) j = F x j - F y j := by
    intro x y j; simp only [hFz, map_sub]
  have inj : ∀ x y : K, F x = F y → x = y := by
    intro x y h
    have := key0 (x - y) (fun j => by rw [hsub, h, sub_self])
    exact sub_eq_zero.mp this
  let f0 : K → PeriodicSequence := fun x => ⟨F x, _, hper x⟩
  have surj : Function.Surjective f0 := by
    rintro ⟨s, t, ht0, hs⟩
    let W := {x : K // x ^ 2 ^ t = x}
    let Φ : W → (Fin t → ZMod 2) := fun x i => F x.1 (i : ℕ)
    have hΦ : Function.Injective Φ := by
      intro x y hxy
      apply Subtype.ext
      apply inj
      funext j
      rw [periodic_mod (F x.1) t (hperiod x.1 t x.2), periodic_mod (F y.1) t (hperiod y.1 t y.2)]
      have hj0 : 0 ≤ j % t := Int.emod_nonneg _ (by exact_mod_cast ht0.ne')
      have hj1 : j % t < t := Int.emod_lt_of_pos _ (by exact_mod_cast ht0)
      have := congrFun hxy ⟨(j % t).toNat, by omega⟩
      simp only [Φ] at this
      rwa [Int.toNat_of_nonneg hj0] at this
    have hfinW : Finite W := Finite.of_injective Φ hΦ
    have hcard : Nat.card (Fin t → ZMod 2) ≤ Nat.card W := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin t), Fintype.card_fin, Nat.card_zmod]
      exact card_fixed t ht0
    have hbij : Function.Bijective Φ := by
      refine ⟨hΦ, ?_⟩
      exact (Function.Injective.bijective_of_nat_card_le hΦ hcard).2
    obtain ⟨x, hx⟩ := hbij.2 (fun i => s (i : ℕ))
    refine ⟨x.1, Subtype.ext ?_⟩
    funext j
    show F x.1 j = s j
    rw [periodic_mod (F x.1) t (hperiod x.1 t x.2), periodic_mod s t hs]
    have hj0 : 0 ≤ j % t := Int.emod_nonneg _ (by exact_mod_cast ht0.ne')
    have hj1 : j % t < t := Int.emod_lt_of_pos _ (by exact_mod_cast ht0)
    have := congrFun hx ⟨(j % t).toNat, by omega⟩
    simp only [Φ] at this
    rwa [Int.toNat_of_nonneg hj0] at this
  refine ⟨Equiv.ofBijective f0 ⟨fun x y h => inj x y (congrArg Subtype.val h), surj⟩, ?_, ?_, ?_, ?_⟩
  · intro x y j
    show F (x + y) j = F x j + F y j
    simp only [hFz, map_add]
  · intro x hx
    refine ⟨hper x, ?_⟩
    rintro t ⟨ht0, ht⟩
    change ∀ j, F x j = F x (j + t) at ht
    apply deg_le x t ht0
    have h1 : x = (σ ^ (-(t : ℤ))) x := by
      have := key0 (x - (σ ^ (-(t : ℤ))) x) (fun j => by
        rw [hsub]
        change F x j - l ((σ ^ (-j)) ((σ ^ (-(t : ℤ))) x)) = 0
        rw [zpow_apply_add, ← neg_add, ← hFz, ← ht, sub_self])
      exact sub_eq_zero.mp this
    have h2 : (σ ^ (t : ℤ)) x = x := by
      conv_lhs => rw [h1]
      rw [zpow_apply_add, add_neg_cancel, zpow_zero]
      rfl
    rwa [zpow_natCast, sigma_pow] at h2
  · intro x y hxy
    obtain ⟨i, rfl⟩ := conj x y hxy
    refine ⟨i, fun j => ?_⟩
    change F x j = l ((σ ^ (-(j + i))) (x ^ 2 ^ i))
    rw [← sigma_pow, ← zpow_natCast, zpow_apply_add, hFz]
    congr 2
    ring
  · intro x j
    change l ((σ ^ (-(j + 1))) (x ^ 2)) = l ((σ ^ (-j)) x)
    rw [← sigma_apply, show σ x = (σ ^ (1 : ℤ)) x by rw [zpow_one], zpow_apply_add]
    congr 2
    ring
