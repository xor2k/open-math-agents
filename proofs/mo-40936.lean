import OMAStatements.S_mo_40936

open CategoryTheory OMA.S_mo_40936

namespace OMA_Helpers

variable {ι : Type}

lemma join_invariant [Fintype ι] {B : Type} (r s : Setoid ι) (F : (ι → ι) → B)
    (h : ∀ t : Setoid ι, t = r ∨ t = s → ∀ f g : ι → ι,
      (∀ i, t.r (f i) (g i)) → F f = F g)
    (f g : ι → ι) (hg : ∀ i, (r ⊔ s).r (f i) (g i)) : F f = F g := by
  classical
  have step (k : ι) (u : ι → ι) :
      r ⊔ s ≤ Setoid.ker (fun i => F (Function.update u k i)) := by
    have aux (t : Setoid ι) (ht : t = r ∨ t = s) :
        t ≤ Setoid.ker (fun i => F (Function.update u k i)) := by
      intro i j hij
      apply h t ht
      intro l
      by_cases hl : l = k
      · subst l
        simpa only [Function.update_self] using hij
      · rw [Function.update_of_ne hl, Function.update_of_ne hl]
    exact sup_le (aux r (.inl rfl)) (aux s (.inr rfl))
  have patch (A : Finset ι) : F f = F (fun i => if i ∈ A then g i else f i) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert k A hk ih =>
      let u := fun i => if i ∈ A then g i else f i
      have e : F (Function.update u k (f k)) = F (Function.update u k (g k)) :=
        step k u (hg k)
      have e₁ : Function.update u k (f k) = u := by
        funext i
        by_cases hi : i = k
        · subst i
          simp [u, hk]
        · exact Function.update_of_ne hi _ _
      have e₂ : Function.update u k (g k) = (fun i => if i ∈ insert k A then g i else f i) := by
        funext i
        by_cases hi : i = k
        · subst i
          simp
        · simp [u, hi]
      rw [e₁, e₂] at e
      exact ih.trans e
  simpa using patch Finset.univ

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

noncomputable def pull (n : ℕ) (f : C(X, Y)) : H Y n →ₗ[ℤ] H X n :=
  ((cohom n).map (TopCat.ofHom f)).unop.hom

lemma pull_comp (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) (a : H Z n) :
    pull n (g.comp f) a = pull n f (pull n g a) := by
  unfold pull
  rw [show TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g from rfl,
    Functor.map_comp, unop_comp]
  rfl

lemma pull_id (n : ℕ) (a : H X n) : pull n (ContinuousMap.id X) a = a := by
  unfold pull
  rw [show TopCat.ofHom (ContinuousMap.id X) = 𝟙 (TopCat.of X) from rfl,
    (cohom n).map_id]
  rfl

def inc (P : Set Y) : C(↥P, Y) := ⟨Subtype.val, continuous_subtype_val⟩

lemma ker_mono (n : ℕ) {P Q : Set Y} (h : P ⊆ Q) :
    LinearMap.ker (pull n (inc Q)) ≤ LinearMap.ker (pull n (inc P)) := by
  intro a ha
  let f : C(↥P, ↥Q) := ⟨fun x => ⟨x.val, h x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  change pull n (inc Q) a = 0 at ha
  change pull n ((inc Q).comp f) a = 0
  rw [pull_comp, ha, map_zero]

def coord (X : Type) [TopologicalSpace X] (f : ι → ι) : C(ι → X, ι → X) :=
  ⟨fun x i => x (f i), continuous_pi fun i => continuous_apply (f i)⟩

lemma coord_sub (n : ℕ) (a : H (ι → X) n) (t : Setoid ι) (f g : ι → ι)
    (h : ∀ i, t.r (f i) (g i)) :
    pull n (coord X f) a - pull n (coord X g) a ∈
      LinearMap.ker (pull n (inc (diagonal X t))) := by
  have he : (coord X f).comp (inc (diagonal X t)) =
      (coord X g).comp (inc (diagonal X t)) := by
    apply ContinuousMap.ext
    intro x
    funext i
    exact x.property _ _ (h i)
  rw [LinearMap.mem_ker, map_sub, ← pull_comp, ← pull_comp, he, sub_self]

lemma retract (X : Type) [TopologicalSpace X] (r s : Setoid ι) :
    let T := diagonal X r ∩ diagonal X s
    ∃ d : ι → ι, (∀ i, (r ⊔ s).r i (d i)) ∧ ∃ p : C(ι → X, ↥T),
      (inc T).comp p = coord X d ∧ p.comp (inc T) = ContinuousMap.id ↥T := by
  intro T
  let d := fun i => (Quotient.mk (r ⊔ s) i).out
  have hd (i : ι) : (r ⊔ s).r i (d i) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (r ⊔ s) i)).symm
  have hc {i j : ι} (h : (r ⊔ s).r i j) : d i = d j :=
    congrArg Quotient.out (Quotient.sound h)
  have ht (x : ι → X) : coord X d x ∈ T := by
    constructor
    · intro i j hij
      exact congrArg x (hc ((show r ≤ r ⊔ s from le_sup_left) hij))
    · intro i j hij
      exact congrArg x (hc ((show s ≤ r ⊔ s from le_sup_right) hij))
  let p : C(ι → X, ↥T) := ⟨fun x => ⟨coord X d x, ht x⟩,
    (coord X d).continuous.subtype_mk _⟩
  refine ⟨d, hd, p, rfl, ?_⟩
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext i
  have hx : r ⊔ s ≤ Setoid.ker x.val :=
    sup_le (fun _ _ h => x.property.1 _ _ h) (fun _ _ h => x.property.2 _ _ h)
  exact (show x.val i = x.val (d i) from hx (hd i)).symm

lemma quotient_add {R M N : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (K : Submodule R M)
    (hs : Function.Surjective f) (he : K = LinearMap.ker f) :
    ∃ e : (M ⧸ K) ≃+ N, ∀ a : M, e (Submodule.Quotient.mk a) = f a := by
  subst K
  exact ⟨(f.quotKerEquivOfSurjective hs).toAddEquiv, fun a =>
    LinearMap.quotKerEquivOfSurjective_apply_mk f hs a⟩

lemma quotient_result {M N : Type} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (f : M →ₗ[ℤ] N) (K : Submodule ℤ M)
    (hs : Function.Surjective f) (he : K = LinearMap.ker f) :
    ∃ e : (M ⧸ K) ≃ₗ[ℤ] N, ∀ a : M, e (Submodule.Quotient.mk a) = f a := by
  obtain ⟨e, h⟩ := quotient_add f K hs he
  exact ⟨e.toIntLinearEquiv, h⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_40936.main := by
  intro X _ _ m r s n P Q K
  let T := P ∩ Q
  obtain ⟨d, hd, p, hp, hp'⟩ := retract X r s
  apply quotient_result (pull n (inc T)) K
  · intro b
    refine ⟨pull n p b, ?_⟩
    rw [← pull_comp, hp', pull_id]
  apply le_antisymm
  · exact sup_le (ker_mono n (show T ⊆ P from Set.inter_subset_left))
      (ker_mono n (show T ⊆ Q from Set.inter_subset_right))
  intro a ha
  change pull n (inc T) a = 0 at ha
  let F : (Fin m → Fin m) → (H (Fin m → X) n ⧸ K) :=
    fun f => Submodule.Quotient.mk (pull n (coord X f) a)
  have e : F id = F d := by
    refine join_invariant r s F ?_ id d hd
    intro t ht f g h
    apply (Submodule.Quotient.eq K).mpr
    rcases ht with rfl | rfl
    · exact Submodule.mem_sup_left (coord_sub n a _ f g h)
    · exact Submodule.mem_sup_right (coord_sub n a _ f g h)
  have hzero : pull n (coord X d) a = 0 := by
    rw [← hp, pull_comp, ha, map_zero]
  change (Submodule.Quotient.mk (pull n (ContinuousMap.id (Fin m → X)) a) :
    H (Fin m → X) n ⧸ K) = Submodule.Quotient.mk (pull n (coord X d) a) at e
  rw [pull_id, hzero] at e
  exact (Submodule.Quotient.mk_eq_zero K).mp e
