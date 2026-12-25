import OMAStatements.S_mo_442607

namespace OMA.P_mo_442607

open CategoryTheory Polynomial

section Triangulated

variable {T : Type 1} [Category.{0} T] [Preadditive T] [Limits.HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

lemma split {X Y : T} (f : X ⟶ Y) (hf : Mono f) : ∃ r : Y ⟶ X, f ≫ r = 𝟙 X := by
  have : IsSplitMono f := isSplitMono_of_mono f
  exact ⟨retraction f, IsSplitMono.id f⟩

lemma split_of_equiv {𝒜 : Type 1} [Category.{0} 𝒜] (e : 𝒜 ≌ T) {X Y : 𝒜} (f : X ⟶ Y) (hf : Mono f) :
    ∃ r : Y ⟶ X, f ≫ r = 𝟙 X := by
  obtain ⟨r, hr⟩ := split (e.functor.map f) inferInstance
  refine ⟨e.functor.preimage r, e.functor.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage, hr, CategoryTheory.Functor.map_id]

lemma no_equiv (e : ModuleCat.{0} ℤ ≌ T) : False := by
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  have hf : Mono f := by
    rw [ModuleCat.mono_iff_injective]
    intro x y h
    have h' : (2 : ℤ) * x = 2 * y := h
    exact mul_left_cancel₀ (two_ne_zero (α := ℤ)) h'
  obtain ⟨r, hr⟩ := split_of_equiv e f hf
  have h1 : r.hom ((2 : ℤ) • (1 : ℤ)) = (1 : ℤ) := congrArg (fun g => g.hom (1 : ℤ)) hr
  rw [map_smul] at h1
  have h2 : ∀ z : ℤ, 2 * z ≠ 1 := by intro z; omega
  exact h2 _ h1

end Triangulated

section Trace

variable {L : Type} [Field L]

lemma vanish (τ : L[X] →ₗ[L] L) (Q : L[X]) (hq : Q.coeff 0 ≠ 0) (h1 : ∀ j, 1 ≤ j → τ (X ^ j * Q) = 0) (n : ℕ)
    (h2 : ∀ m, n ≤ m → τ (X ^ m) = 0) : ∀ d j, 1 ≤ j → n ≤ j + d → τ (X ^ j) = 0 := by
  intro d
  induction d with
  | zero => intro j _ h; exact h2 j h
  | succ d ih =>
    intro j hj h
    have h3 : ∀ R : L[X], τ (X ^ (j + 1) * R) = 0 := by
      intro R
      induction R using Polynomial.induction_on' with
      | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
      | monomial i a =>
        have : (X ^ (j + 1) * monomial i a : L[X]) = a • X ^ (j + 1 + i) := by
          rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul, pow_add]; ring
        rw [this, map_smul, ih _ (by omega) (by omega), smul_zero]
    have h4 : (X ^ j * Q : L[X]) = Q.coeff 0 • X ^ j + X ^ (j + 1) * Q.divX := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add Q]
      rw [smul_eq_C_mul]; ring
    have h5 := h1 j hj
    rw [h4, map_add, h3, add_zero, map_smul, smul_eq_mul] at h5
    exact (mul_eq_zero.1 h5).resolve_left hq

lemma trace_nil {V : Type} [AddCommGroup V] [Module L V] (f : Module.End L V) {k : ℕ}
    {Q : L[X]} (h : aeval f (X ^ k * Q) = 0) {j : ℕ} (hj : 1 ≤ j) :
    LinearMap.trace L V (aeval f (X ^ j * Q)) = 0 := by
  have hn : IsNilpotent (aeval f (X ^ j * Q)) := by
    refine ⟨k + 1, ?_⟩
    have hd : (X ^ k * Q : L[X]) ∣ (X ^ j * Q) ^ (k + 1) := by
      rw [mul_pow, ← pow_mul]
      exact mul_dvd_mul (pow_dvd_pow _ (by nlinarith)) (dvd_pow_self _ (by omega))
    obtain ⟨R, hR⟩ := hd
    rw [← map_pow, hR, map_mul, h, zero_mul]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero

variable {H₀ H₁ : Type} [AddCommGroup H₀] [Module L H₀] [FiniteDimensional L H₀] [AddCommGroup H₁] [Module L H₁]
  [FiniteDimensional L H₁]

lemma trace_eq (f₀ : Module.End L H₀) (f₁ : Module.End L H₁) (n : ℕ)
    (h : ∀ m, n ≤ m → LinearMap.trace L H₀ (f₀ ^ m) - LinearMap.trace L H₁ (f₁ ^ m) = 0) :
    LinearMap.trace L H₀ f₀ - LinearMap.trace L H₁ f₁ = 0 := by
  let P : L[X] := f₀.charpoly * f₁.charpoly
  have hP : P ≠ 0 := mul_ne_zero f₀.charpoly_monic.ne_zero f₁.charpoly_monic.ne_zero
  obtain ⟨Q, hQ, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  rw [C_0, sub_zero] at hQ hd
  set k := P.rootMultiplicity 0
  have hq : Q.coeff 0 ≠ 0 := fun h0 => hd (X_dvd_iff.2 h0)
  have h0 : aeval f₀ (X ^ k * Q) = 0 := by
    rw [← hQ, map_mul, LinearMap.aeval_self_charpoly, zero_mul]
  have h1 : aeval f₁ (X ^ k * Q) = 0 := by
    rw [← hQ, map_mul, LinearMap.aeval_self_charpoly, mul_zero]
  let τ : L[X] →ₗ[L] L := (LinearMap.trace L H₀) ∘ₗ (aeval f₀).toLinearMap -
    (LinearMap.trace L H₁) ∘ₗ (aeval f₁).toLinearMap
  have hτ : ∀ R, τ R = LinearMap.trace L H₀ (aeval f₀ R) - LinearMap.trace L H₁ (aeval f₁ R) := fun R => rfl
  have := vanish τ Q hq (fun j hj => by rw [hτ, trace_nil f₀ h0 hj, trace_nil f₁ h1 hj, sub_zero]) n
    (fun m hm => by rw [hτ, map_pow (aeval f₀), map_pow (aeval f₁), aeval_X, aeval_X]; exact h m hm) n 1 le_rfl (by omega)
  rwa [hτ, pow_one, aeval_X, aeval_X] at this

end Trace

section Jannsen

variable {k L A H₀ H₁ : Type} [Field k] [Field L] [Algebra k L] [Ring A] [Algebra k A]
  [AddCommGroup H₀] [Module L H₀] [FiniteDimensional L H₀] [AddCommGroup H₁] [Module L H₁] [FiniteDimensional L H₁]

lemma t_comm (ρ₀ : A →+* Module.End L H₀) (ρ₁ : A →+* Module.End L H₁) (t : A →ₗ[k] k)
    (ht : ∀ a, algebraMap k L (t a) = LinearMap.trace L H₀ (ρ₀ a) - LinearMap.trace L H₁ (ρ₁ a)) (a b : A) :
    t (a * b) = t (b * a) := by
  apply (algebraMap k L).injective
  rw [ht, ht, map_mul ρ₀, map_mul ρ₁, map_mul ρ₀, map_mul ρ₁, LinearMap.trace_mul_comm L (ρ₀ a),
    LinearMap.trace_mul_comm L (ρ₁ a)]

/-- The ideal of elements numerically equivalent to zero. -/
def numIdeal (t : A →ₗ[k] k) (hc : ∀ a b, t (a * b) = t (b * a)) : Ideal A where
  carrier := {a | ∀ b, t (a * b) = 0}
  add_mem' := by
    intro a b ha hb c
    rw [add_mul, map_add, ha c, hb c, add_zero]
  zero_mem' := by intro b; rw [zero_mul, map_zero]
  smul_mem' := by
    intro c a ha b
    rw [smul_eq_mul, mul_assoc, hc, mul_assoc]
    exact ha _

lemma mem_num (t : A →ₗ[k] k) (hc : ∀ a b, t (a * b) = t (b * a)) (a : A) :
    a ∈ numIdeal t hc ↔ ∀ b, t (a * b) = 0 := Iff.rfl

lemma num_two (t : A →ₗ[k] k) (hc : ∀ a b, t (a * b) = t (b * a)) : (numIdeal t hc).IsTwoSided :=
  ⟨fun {a} b ha c => by rw [mul_assoc]; exact ha _⟩

lemma num_finite (ρ₀ : A →+* Module.End L H₀) (ρ₁ : A →+* Module.End L H₁) (t : A →ₗ[k] k)
    (ht : ∀ a, algebraMap k L (t a) = LinearMap.trace L H₀ (ρ₀ a) - LinearMap.trace L H₁ (ρ₁ a)) :
    ∃ (ι : Type) (_ : Finite ι) (φ : A →ₗ[k] (ι → k)), ∀ a, φ a = 0 → ∀ b, t (a * b) = 0 := by
  let g : A → Module.End L H₀ × Module.End L H₁ := fun a => (ρ₀ a, ρ₁ a)
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent L (Set.range g)
  have hfin : Finite s := hli.finite
  choose c hc using fun x : s => hs x.2
  refine ⟨s, hfin, LinearMap.pi fun x => t ∘ₗ LinearMap.mulRight k (c x), fun a ha b => ?_⟩
  have ha' : ∀ x : s, t (a * c x) = 0 := fun x => congrFun ha x
  let τ : (Module.End L H₀ × Module.End L H₁) →ₗ[L] L :=
    LinearMap.trace L H₀ ∘ₗ LinearMap.mulLeft L (ρ₀ a) ∘ₗ LinearMap.fst L _ _ -
      LinearMap.trace L H₁ ∘ₗ LinearMap.mulLeft L (ρ₁ a) ∘ₗ LinearMap.snd L _ _
  have hτ : ∀ b, τ (g b) = algebraMap k L (t (a * b)) := by
    intro b
    rw [ht, map_mul ρ₀, map_mul ρ₁]; rfl
  have hle : Submodule.span L (Set.range g) ≤ LinearMap.ker τ := by
    rw [← hspan, Submodule.span_le]
    intro x hx
    have := hτ (c ⟨x, hx⟩)
    rw [ha', map_zero, hc] at this
    exact this
  have h0 : τ (g b) = 0 := hle (Submodule.subset_span ⟨b, rfl⟩)
  rw [hτ] at h0
  exact (map_eq_zero (algebraMap k L)).1 h0

theorem jannsen (ρ₀ : A →+* Module.End L H₀) (ρ₁ : A →+* Module.End L H₁) (t : A →ₗ[k] k)
    (ht : ∀ a, algebraMap k L (t a) = LinearMap.trace L H₀ (ρ₀ a) - LinearMap.trace L H₁ (ρ₁ a)) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (π : A →ₐ[k] B), Function.Surjective π ∧
      (∀ a, π a = 0 ↔ ∀ b, t (a * b) = 0) ∧ Module.Finite k B ∧ IsSemisimpleRing B := by
  have hc := t_comm ρ₀ ρ₁ t ht
  have := num_two t hc
  have hmk : ∀ a, Ideal.Quotient.mk (numIdeal t hc) a = 0 ↔ ∀ b, t (a * b) = 0 := fun a =>
    Ideal.Quotient.eq_zero_iff_mem
  have hfin : Module.Finite k (A ⧸ numIdeal t hc) := by
    obtain ⟨ι, _, φ, hφ⟩ := num_finite ρ₀ ρ₁ t ht
    let q : A →ₗ[k] (A ⧸ numIdeal t hc) := (Ideal.Quotient.mkₐ k (numIdeal t hc)).toLinearMap
    have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
    have hker : LinearMap.ker φ ≤ LinearMap.ker q := fun a ha => (hmk a).2 (hφ a ha)
    have h1 : Module.Finite k (A ⧸ LinearMap.ker φ) :=
      Module.Finite.of_injective ((LinearMap.ker φ).liftQ φ le_rfl)
        (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    refine Module.Finite.of_surjective ((LinearMap.ker φ).liftQ q hker) ?_
    intro y
    obtain ⟨a, rfl⟩ := hq y
    exact ⟨Submodule.Quotient.mk a, rfl⟩
  refine ⟨A ⧸ numIdeal t hc, inferInstance, inferInstance, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mk_surjective,
    hmk, hfin, ?_⟩
  have hart : IsArtinianRing (A ⧸ numIdeal t hc) := IsArtinianRing.of_finite k _
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.mem_bot, hmk]
  intro b
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A ⧸ numIdeal t hc)
  have h1 : Ideal.Quotient.mk (numIdeal t hc) (a * b) ∈ Ring.jacobson (A ⧸ numIdeal t hc) := by
    rw [map_mul]; exact Ideal.mul_mem_right _ _ hx
  have h2 := Ideal.pow_mem_pow h1 n
  rw [hn, ← map_pow] at h2
  have h3 := (hmk _).1 ((Submodule.mem_bot _).1 h2)
  apply (algebraMap k L).injective
  rw [ht, map_zero]
  refine trace_eq _ _ n fun m hm => ?_
  rw [← map_pow ρ₀, ← map_pow ρ₁, ← ht]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, h3, map_zero]

end Jannsen

end OMA.P_mo_442607

open OMA.P_mo_442607 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_442607.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T _ _ _ _ _ _ X Y f hf
    exact split f hf
  · intro T _ _ _ _ _ _ 𝒜 _ _ ⟨e⟩ S hS
    obtain ⟨r, hr⟩ := split_of_equiv e S.f hS.mono_f
    exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g⟩
  · intro T _ _ _ _ _ _
    exact ⟨no_equiv⟩
  · intro k L A H₀ H₁ _ _ _ _ _ _ _ _ _ _ _ ρ₀ ρ₁ t ht
    exact jannsen ρ₀ ρ₁ t ht
