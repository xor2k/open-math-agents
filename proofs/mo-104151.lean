import OMAStatements.S_mo_104151

namespace OMA.P_mo_104151

open OMA.S_mo_104151 FirstOrder

/-! ### Finite fields as points of rings of finite type over the integers -/

lemma jac_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hpp
    have hprime : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).2 hpZ
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      hprime.isMaximal (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero)
    have hm : x ∈ Ideal.span {(p : ℤ)} := by
      rw [Ideal.jacobson, Submodule.mem_sInf] at hx
      exact hx _ ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hm
    have h1 := Int.natAbs_dvd_natAbs.2 hm
    rw [Int.natAbs_natCast] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hx0) h1
    omega
  · haveI : P.IsMaximal := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma finite_field (k : Type) [Field k] [inst : Algebra ℤ k] [Algebra.FiniteType ℤ k] : Finite k := by
  obtain rfl : inst = Ring.toIntAlgebra k := Subsingleton.elim _ _
  haveI := jac_int
  haveI : Module.Finite ℤ k := finite_of_finite_type_of_isJacobsonRing ℤ k
  by_cases hinj : Function.Injective (algebraMap ℤ k)
  · exact absurd (isField_of_isIntegral_of_isField hinj (Field.toIsField k)) Int.not_isField
  · have : ∃ n : ℤ, n ≠ 0 ∧ (n : k) = 0 := by
      rw [injective_iff_map_eq_zero] at hinj
      push Not at hinj
      obtain ⟨n, h1, h2⟩ := hinj
      exact ⟨n, h2, by rwa [eq_intCast] at h1⟩
    obtain ⟨n, hn, hn0⟩ := this
    apply Module.finite_of_fg_torsion k
    intro x
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    show n • x = 0
    rw [zsmul_eq_mul, hn0, zero_mul]

lemma field_point (R : Type) [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R] (δ : R) (hδ : δ ≠ 0) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (ψ : R →+* k), ψ δ ≠ 0 := by
  haveI := jac_int
  haveI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℤ)
  have h1 : (⊥ : Ideal R).jacobson = ⊥ := IsJacobsonRing.out ‹_› (Ideal.isPrime_bot).isRadical
  have h2 : δ ∉ (⊥ : Ideal R).jacobson := by
    rw [h1, Ideal.mem_bot]; exact hδ
  rw [Ideal.jacobson, Submodule.mem_sInf] at h2
  push Not at h2
  obtain ⟨m, ⟨-, hm⟩, hδm⟩ := h2
  letI := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℤ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) (Ideal.Quotient.mkₐ_surjective ℤ m)
  refine ⟨R ⧸ m, inferInstance, finite_field _, Ideal.Quotient.mk m, ?_⟩
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact hδm

/-! ### Residual finiteness -/

lemma bound (l : List ℕ) : ∃ N, ∀ i ∈ l, i < N := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N (a + 1), fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | h
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hN i h) (le_max_left _ _)

lemma bound_inst (q : Instance ℕ) : ∃ N, (∀ e ∈ q.1, (∀ i ∈ e.1, i < N) ∧ ∀ i ∈ e.2, i < N) ∧
    (∀ i ∈ q.2.1, i < N) ∧ ∀ i ∈ q.2.2, i < N := by
  obtain ⟨N, hN⟩ := bound ((q.1.flatMap fun e => e.1 ++ e.2) ++ (q.2.1 ++ q.2.2))
  refine ⟨N, fun e he => ⟨fun i hi => hN i ?_, fun i hi => hN i ?_⟩, fun i hi => hN i ?_, fun i hi => hN i ?_⟩
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, List.mem_append_left _ hi⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, List.mem_append_right _ hi⟩)
  · exact List.mem_append_right _ (List.mem_append_left _ hi)
  · exact List.mem_append_right _ (List.mem_append_right _ hi)

variable {K : Type} [Field K]

lemma rf_matrix (q : Instance ℕ) (hq : HoldsInFiniteMonoids q) (n : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) K)
    (h : ∀ e ∈ q.1, (e.1.map A).prod = (e.2.map A).prod) : (q.2.1.map A).prod = (q.2.2.map A).prod := by
  by_contra hne
  have : ∃ r s, (q.2.1.map A).prod r s ≠ (q.2.2.map A).prod r s := by
    by_contra hh
    push Not at hh
    exact hne (Matrix.ext hh)
  obtain ⟨r, s, hrs⟩ := this
  obtain ⟨N, hN1, hN2, hN3⟩ := bound_inst q
  let T : Set K := Set.range fun t : Fin N × Fin n × Fin n => A t.1 t.2.1 t.2.2
  let R : Subalgebra ℤ K := Algebra.adjoin ℤ T
  haveI : Algebra.FiniteType ℤ R :=
    (Subalgebra.fg_iff_finiteType R).1 (Subalgebra.fg_def.2 ⟨T, Set.finite_range _, rfl⟩)
  let A' : ℕ → Matrix (Fin n) (Fin n) R := fun i =>
    if h : i < N then fun r s => ⟨A i r s, Algebra.subset_adjoin ⟨(⟨i, h⟩, r, s), rfl⟩⟩ else 1
  let φ : R →+* K := R.val.toRingHom
  have hφ : Function.Injective φ := Subtype.val_injective
  have hA : ∀ i, i < N → φ.mapMatrix (A' i) = A i := by
    intro i hi
    have hi' : A' i = fun r s => ⟨A i r s, Algebra.subset_adjoin ⟨(⟨i, hi⟩, r, s), rfl⟩⟩ := dif_pos hi
    rw [hi']
    rfl
  have hw : ∀ w : List ℕ, (∀ i ∈ w, i < N) → φ.mapMatrix (w.map A').prod = (w.map A).prod := by
    intro w hw
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun i hi => hA i (hw i hi)
  let δ : R := (q.2.1.map A').prod r s - (q.2.2.map A').prod r s
  have hδ : δ ≠ 0 := by
    intro h0
    apply hrs
    rw [← hw _ hN2, ← hw _ hN3]
    show φ _ = φ _
    rw [sub_eq_zero.1 h0]
  obtain ⟨k, _, _, ψ, hψ⟩ := field_point R δ hδ
  have key := hq (Matrix (Fin n) (Fin n) k) (fun i => ψ.mapMatrix (A' i)) (by
    intro e he
    have e1 : (e.1.map A').prod = (e.2.map A').prod := by
      have h1 := h e he
      rw [← hw _ (hN1 e he).1, ← hw _ (hN1 e he).2] at h1
      ext r s
      have := congrFun (congrFun h1 r) s
      exact congrArg Subtype.val (hφ this)
    have h2 := congrArg ψ.mapMatrix e1
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map] at h2
    exact h2)
  have key2 : ψ.mapMatrix (q.2.1.map A').prod = ψ.mapMatrix (q.2.2.map A').prod := by
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    exact key
  apply hψ
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun key2 r) s

lemma rf_end (q : Instance ℕ) (hq : HoldsInFiniteMonoids q) (W : Type) [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (A : ℕ → Module.End K W)
    (h : ∀ e ∈ q.1, (e.1.map A).prod = (e.2.map A).prod) : (q.2.1.map A).prod = (q.2.2.map A).prod := by
  let Φ : Module.End K W ≃ₐ[K] Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K W)) K :=
    LinearMap.toMatrixAlgEquiv (Module.finBasis K W)
  have hw : ∀ w : List ℕ, Φ (w.map A).prod = (w.map fun i => Φ (A i)).prod := by
    intro w
    rw [map_list_prod, List.map_map]
    rfl
  apply Φ.injective
  rw [hw, hw]
  refine rf_matrix q hq _ _ fun e he => ?_
  rw [← hw, ← hw, h e he]

/-! ### The translation of words -/

/-- The letter i becomes the word y x^(i+1), and a word is closed by y.  Here y is false and x is true. -/
def trWord (w : List ℕ) : List Bool :=
  (w.flatMap fun i => false :: (List.range (i + 1)).map fun _ => true) ++ [false]

def tr (q : Instance ℕ) : Instance Bool :=
  (q.1.map fun e => (trWord e.1, trWord e.2), (trWord q.2.1, trWord q.2.2))

lemma trWord_primrec : Primrec trWord := by
  refine Primrec.list_append.comp (Primrec.list_flatMap Primrec.id ?_) (Primrec.const _)
  refine Primrec.list_cons.comp (Primrec.const _) ?_
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) (Primrec.const true).to₂

lemma tr_primrec : Primrec tr := by
  refine Primrec.pair (Primrec.list_map Primrec.fst ?_) ?_
  · exact Primrec.pair (trWord_primrec.comp (Primrec.fst.comp Primrec.snd))
      (trWord_primrec.comp (Primrec.snd.comp Primrec.snd))
  · exact Primrec.pair (trWord_primrec.comp (Primrec.fst.comp Primrec.snd))
      (trWord_primrec.comp (Primrec.snd.comp Primrec.snd))

lemma trWord_prod {M : Type} [Monoid M] (b : Bool → M) (w : List ℕ) :
    ((trWord w).map b).prod = (w.map fun i => b false * b true ^ (i + 1)).prod * b false := by
  have h1 : ((w.flatMap fun i => false :: (List.range (i + 1)).map fun _ => true).map b).prod =
      (w.map fun i => b false * b true ^ (i + 1)).prod := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons (l := w), List.prod_cons]
      congr 1
      rw [List.map_cons, List.prod_cons, List.map_map]
      congr 1
      have : (b ∘ fun _ : ℕ => true) = fun _ => b true := rfl
      rw [this, List.map_const', List.prod_replicate, List.length_range]
  rw [trWord, List.map_append, List.prod_append, h1]
  simp

/-! ### The meaning of the sentences -/

/-- The statement about two operators which the sentence expresses. -/
def OpHolds (V : Type) [AddCommGroup V] [Module K V] (b : Bool → Module.End K V) (q : Instance Bool) : Prop :=
  (∀ e ∈ q.1, (e.1.map b).prod = (e.2.map b).prod) → (q.2.1.map b).prod = (q.2.2.map b).prod

section
variable (V : Type) [AddCommGroup V] [Module (FreeAlgebra K Bool) V]

lemma realize_word (w : List Bool) (xs : Empty ⊕ Fin 1 → V) :
    @Language.Term.realize opLang V (moduleStructure K V) _ xs (wordTerm w) =
      (w.map (FreeAlgebra.ι K)).prod • xs (Sum.inr 0) := by
  letI := moduleStructure K V
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, one_smul]; rfl
  | cons b w ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, ← ih]
    rfl

lemma realize_identity (e : List Bool × List Bool) (v : Empty → V) (xs : Fin 0 → V) :
    @Language.BoundedFormula.Realize opLang V (moduleStructure K V) _ _ (identity e) v xs ↔
      ∀ m : V, (e.1.map (FreeAlgebra.ι K)).prod • m = (e.2.map (FreeAlgebra.ι K)).prod • m := by
  letI := moduleStructure K V
  refine forall_congr' fun m => ?_
  show Language.Term.realize _ (wordTerm e.1) = Language.Term.realize _ (wordTerm e.2) ↔ _
  rw [realize_word, realize_word]
  have : (Sum.elim v (Fin.snoc xs m : Fin 1 → V)) (Sum.inr 0) = m := by
    show (Fin.snoc xs m : Fin (0 + 1) → V) (Fin.last 0) = m
    rw [Fin.snoc_last]
  rw [this]

lemma realize_horn (q : Instance Bool) :
    @Language.Sentence.Realize opLang V (moduleStructure K V) (horn q) ↔
      ((∀ e ∈ q.1, ∀ m : V, (e.1.map (FreeAlgebra.ι K)).prod • m = (e.2.map (FreeAlgebra.ι K)).prod • m) →
        ∀ m : V, (q.2.1.map (FreeAlgebra.ι K)).prod • m = (q.2.2.map (FreeAlgebra.ι K)).prod • m) := by
  letI := moduleStructure K V
  show Language.BoundedFormula.Realize (((q.1.map identity).foldr (· ⊓ ·) ⊤).imp (identity q.2)) _ _ ↔ _
  rw [Language.BoundedFormula.realize_imp, realize_identity, Language.BoundedFormula.realize_foldr_inf]
  refine imp_congr ?_ Iff.rfl
  rw [List.forall_mem_map]
  exact forall₂_congr fun e _ => realize_identity V e _ _

end

lemma true_iff (q : Instance Bool) : TrueInFdModules K (horn q) ↔
    ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (b : Bool → Module.End K V), OpHolds V b q := by
  constructor
  · intro h V _ _ _ b
    letI : Module (FreeAlgebra K Bool) V := Module.compHom V (FreeAlgebra.lift K b).toRingHom
    have hs : ∀ (z : FreeAlgebra K Bool) (m : V), z • m = FreeAlgebra.lift K b z m := fun _ _ => rfl
    haveI : IsScalarTower K (FreeAlgebra K Bool) V := by
      refine ⟨fun c z m => ?_⟩
      rw [hs, hs, map_smul]
      rfl
    have hw : ∀ (w : List Bool) (m : V), (w.map (FreeAlgebra.ι K)).prod • m = (w.map b).prod m := by
      intro w m
      rw [hs, map_list_prod, List.map_map]
      have : (⇑(FreeAlgebra.lift K b) ∘ FreeAlgebra.ι K) = b := FreeAlgebra.ι_comp_lift b
      rw [this]
    have h1 := (realize_horn V q).1 (h V)
    intro h2
    ext m
    rw [← hw, ← hw]
    refine h1 (fun e he m => ?_) m
    rw [hw, hw, h2 e he]
  · intro h V _ _ _ _ _
    rw [realize_horn]
    let ρ : FreeAlgebra K Bool →ₐ[K] Module.End K V := Algebra.lsmul K K V
    have hw : ∀ (w : List Bool) (m : V),
        (w.map (FreeAlgebra.ι K)).prod • m = (w.map fun i => ρ (FreeAlgebra.ι K i)).prod m := by
      intro w m
      show ρ _ m = _
      rw [map_list_prod, List.map_map]
      rfl
    intro h1 m
    rw [hw, hw]
    refine LinearMap.congr_fun (h V (fun i => ρ (FreeAlgebra.ι K i)) fun e he => ?_) m
    ext m
    rw [← hw, ← hw]
    exact h1 e he m

/-! ### From finite monoids to modules -/

lemma forward (q : Instance ℕ) (hq : HoldsInFiniteMonoids q) (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (b : Bool → Module.End K V) : OpHolds V b (tr q) := by
  let B : ℕ → Module.End K V := fun i => b false * b true ^ (i + 1)
  let W : Submodule K V := LinearMap.range (b false)
  let A : ℕ → Module.End K W := fun i => (B i).restrict (p := W) (q := W) fun v _ => ⟨(b true ^ (i + 1)) v, rfl⟩
  have hAB : ∀ (w : List ℕ) (z : W), (((w.map A).prod z : W) : V) = (w.map B).prod (z : V) := by
    intro w
    induction w with
    | nil => intro z; rfl
    | cons i w ih =>
      intro z
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      show B i (((w.map A).prod z : W) : V) = B i ((w.map B).prod (z : V))
      rw [ih]
  have hiff : ∀ w w' : List ℕ, ((trWord w).map b).prod = ((trWord w').map b).prod ↔ (w.map A).prod = (w'.map A).prod := by
    intro w w'
    rw [trWord_prod, trWord_prod]
    constructor
    · intro h
      refine LinearMap.ext fun z => Subtype.ext ?_
      obtain ⟨z, v, rfl⟩ := z
      rw [hAB, hAB]
      exact LinearMap.congr_fun h v
    · intro h
      refine LinearMap.ext fun v => ?_
      have := congrArg Subtype.val (LinearMap.congr_fun h ⟨b false v, v, rfl⟩)
      rw [hAB, hAB] at this
      exact this
  intro h
  refine (hiff _ _).2 (rf_end q hq W A fun e he => (hiff _ _).1 ?_)
  exact h _ (List.mem_map.2 ⟨e, he, rfl⟩)

/-! ### From modules to finite monoids -/

section
variable {W : Type} [AddCommGroup W] [Module K W] {N : ℕ}

/-- The shift. -/
def shift : Module.End K (Fin (N + 1) → W) :=
  LinearMap.pi (Fin.cases 0 fun i => LinearMap.proj i.castSucc)

lemma shift_zero (v : Fin (N + 1) → W) : (shift (K := K) v) 0 = 0 := rfl
lemma shift_succ (v : Fin (N + 1) → W) (i : Fin N) : (shift (K := K) v) i.succ = v i.castSucc := rfl

/-- The projection to the first coordinate, twisted by the operators. -/
def pro (A : ℕ → Module.End K W) : (Fin (N + 1) → W) →ₗ[K] W :=
  (LinearMap.proj 0 : (Fin (N + 1) → W) →ₗ[K] W) + ∑ i : Fin N, A i ∘ₗ (LinearMap.proj i.succ : (Fin (N + 1) → W) →ₗ[K] W)

lemma pro_apply (A : ℕ → Module.End K W) (v : Fin (N + 1) → W) : pro A v = v 0 + ∑ i : Fin N, A i (v i.succ) := by
  simp [pro]

lemma shift_pow (w : W) (k : ℕ) (j : Fin (N + 1)) :
    ((shift (K := K) ^ k) (Pi.single 0 w)) j = if j.val = k then w else 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero]
    show (Pi.single 0 w : Fin (N + 1) → W) j = _
    by_cases h : j = 0
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, if_neg fun h' : j.val = 0 => h (Fin.ext h')]
  | succ k ih =>
    rw [pow_succ']
    show (shift (K := K) ((shift (K := K) ^ k) (Pi.single 0 w))) j = _
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [shift_zero, if_neg (by simp)]
    · rw [shift_succ, ih]
      simp

/-- The two operators. -/
def ops (A : ℕ → Module.End K W) : Bool → Module.End K (Fin (N + 1) → W)
  | false => LinearMap.single K (fun _ => W) 0 ∘ₗ pro A
  | true => shift

lemma ops_letter (A : ℕ → Module.End K W) (i : ℕ) (hi : i < N) (w : W) :
    pro A ((ops (N := N) A true ^ (i + 1)) (Pi.single 0 w)) = A i w := by
  rw [pro_apply]
  show ((shift (K := K) ^ (i + 1)) (Pi.single 0 w)) 0 + ∑ j : Fin N, A j (((shift (K := K) ^ (i + 1)) (Pi.single 0 w)) j.succ) = _
  rw [shift_pow, if_neg (by simp), zero_add, Finset.sum_eq_single ⟨i, hi⟩]
  · rw [shift_pow, if_pos (by simp)]
  · intro j _ hj
    rw [shift_pow, if_neg, map_zero]
    intro h
    apply hj
    ext
    simpa using h
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma ops_word (A : ℕ → Module.End K W) (w : List ℕ) (hw : ∀ i ∈ w, i < N) (v : Fin (N + 1) → W) :
    ((trWord w).map (ops (N := N) A)).prod v = Pi.single 0 ((w.map A).prod (pro A v)) := by
  rw [trWord_prod]
  induction w with
  | nil => rfl
  | cons i w ih =>
    have ih' := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons, List.prod_cons, mul_assoc]
    show (ops (N := N) A false) ((ops (N := N) A true ^ (i + 1)) (((w.map _).prod * ops (N := N) A false) v)) = _
    rw [ih']
    show (Pi.single 0 (pro A ((ops (N := N) A true ^ (i + 1)) _)) : Fin (N + 1) → W) = _
    rw [ops_letter A i (hw i List.mem_cons_self), List.map_cons, List.prod_cons]
    rfl

end

/-- The regular representation of a monoid on functions. -/
def reg (S : Type) [Monoid S] : S →* Module.End K (S → K) where
  toFun s := LinearMap.funLeft K K fun t => t * s
  map_one' := by
    ext f t
    simp [LinearMap.funLeft_apply]
  map_mul' s s' := by
    refine LinearMap.ext fun f => funext fun t => ?_
    show f (t * (s * s')) = f (t * s * s')
    rw [mul_assoc]

lemma reg_inj (S : Type) [Monoid S] : Function.Injective (reg (K := K) S) := by
  classical
  intro s s' h
  by_contra hne
  have h1 := congrFun (LinearMap.congr_fun h (Pi.single s 1)) 1
  change (Pi.single s 1 : S → K) (1 * s) = (Pi.single s 1 : S → K) (1 * s') at h1
  rw [one_mul, one_mul, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h1
  exact one_ne_zero h1

lemma backward (q : Instance ℕ)
    (h : ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (b : Bool → Module.End K V), OpHolds V b (tr q)) :
    HoldsInFiniteMonoids q := by
  intro S _ _ a h1
  obtain ⟨N, hN1, hN2, hN3⟩ := bound_inst q
  let A : ℕ → Module.End K (S → K) := fun i => reg S (a i)
  have hA : ∀ w : List ℕ, (w.map A).prod = reg S (w.map a).prod := by
    intro w
    rw [map_list_prod, List.map_map]
    rfl
  have h2 := h (Fin (N + 1) → S → K) (ops (N := N) A) (by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    refine LinearMap.ext fun v => ?_
    show ((trWord e.1).map (ops (N := N) A)).prod v = ((trWord e.2).map (ops (N := N) A)).prod v
    rw [ops_word A _ (hN1 e he).1, ops_word A _ (hN1 e he).2, hA, hA, h1 e he])
  have h3 : reg (K := K) S (q.2.1.map a).prod = reg S (q.2.2.map a).prod := by
    refine LinearMap.ext fun w => ?_
    have h4 := LinearMap.congr_fun h2 (Pi.single 0 w)
    change ((trWord q.2.1).map (ops (N := N) A)).prod _ = ((trWord q.2.2).map (ops (N := N) A)).prod _ at h4
    rw [ops_word A _ hN2, ops_word A _ hN3, hA, hA] at h4
    have h5 : pro (N := N) A (Pi.single 0 w) = w := by
      rw [pro_apply, Pi.single_eq_same, Finset.sum_eq_zero, add_zero]
      intro i _
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), map_zero]
    rw [h5] at h4
    exact Pi.single_injective _ h4
  exact reg_inj S h3

lemma red (K : Type) [Field K] (q : Instance ℕ) : HoldsInFiniteMonoids q ↔ TrueInFdModules K (horn (tr q)) := by
  rw [true_iff]
  exact ⟨fun hq V _ _ _ b => forward q hq V b, backward q⟩

end OMA.P_mo_104151

open OMA.S_mo_104151 OMA.P_mo_104151 in
theorem OMA.solution : type_of% @OMA.S_mo_104151.main := by
  intro K _
  refine ⟨⟨tr, tr_primrec.to_comp, red K⟩, fun h h' => h ?_⟩
  exact ComputablePred.computable_of_manyOneReducible ⟨tr, tr_primrec.to_comp, red K⟩ h'
