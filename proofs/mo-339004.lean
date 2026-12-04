import OMAStatements.S_mo_339004

open OMA.S_mo_339004
open scoped TensorProduct

lemma mo339004_liftRange {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) :
    ∃ s : LinearMap.range f →ₗ[K] V, ∀ y, f (s y) = (y : W) := by
  classical
  let b := Module.Free.chooseBasis K (LinearMap.range f)
  have he (i : Module.Free.ChooseBasisIndex K (LinearMap.range f)) :
      ∃ v, f v = (b i : W) := (b i).property
  choose v hv using he
  let s : LinearMap.range f →ₗ[K] V := b.constr K v
  have hs : f ∘ₗ s = (LinearMap.range f).subtype := by
    apply b.ext
    intro i
    simpa [s] using hv i
  exact ⟨s, fun y => LinearMap.congr_fun hs y⟩

lemma mo339004_contract {K : Type*} [Field K] (C : ℕ → Type*)
    [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (d : ∀ n, C (n+1) →ₗ[K] C n)
    (hsurj : Function.Surjective (d 0))
    (hex : ∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) :
    ∃ δ : ∀ n, C n →ₗ[K] C (n+1),
      d 0 ∘ₗ δ 0 = LinearMap.id ∧
      ∀ n, d (n+1) ∘ₗ δ (n+1) + δ n ∘ₗ d n = LinearMap.id := by
  classical
  have hl (n : ℕ) : ∃ s : LinearMap.range (d n) →ₗ[K] C (n+1),
      ∀ y, d n (s y) = (y : C n) :=
    mo339004_liftRange (K := K) (V := C (n+1)) (W := C n) (d n)
  let s (n : ℕ) : LinearMap.range (d n) →ₗ[K] C (n+1) :=
    Classical.choose (hl n)
  have hs (n : ℕ) (y : LinearMap.range (d n)) : d n (s n y) = (y : C n) :=
    Classical.choose_spec (hl n) y
  let r (n : ℕ) : C (n+1) →ₗ[K] C (n+1) :=
    (LinearMap.id : C (n+1) →ₗ[K] C (n+1)) -
      (s n).comp (d n).rangeRestrict
  have hr (n : ℕ) (x : C (n+1)) : r n x ∈ LinearMap.range (d (n+1)) := by
    rw [hex, LinearMap.mem_ker]
    change d n (x - s n ((d n).rangeRestrict x)) = 0
    rw [map_sub, hs]
    exact sub_self _
  let p : ∀ n, C n →ₗ[K] LinearMap.range (d n)
    | 0 => (LinearMap.id : C 0 →ₗ[K] C 0).codRestrict _ (fun x => hsurj x)
    | n+1 => (r n).codRestrict _ (hr n)
  have hp (n : ℕ) (x : LinearMap.range (d n)) :
      p n (x : C n) = x := by
    cases n with
    | zero =>
      apply Subtype.ext
      rfl
    | succ n =>
      apply Subtype.ext
      change (x : C (n+1)) - s n ((d n).rangeRestrict x) = x
      have hx : d n (x : C (n+1)) = 0 := by
        apply LinearMap.mem_ker.mp
        rw [← hex]
        exact x.property
      have hz : (d n).rangeRestrict (x : C (n+1)) = 0 :=
        Subtype.ext hx
      rw [hz, map_zero, sub_zero]
  let δ (n : ℕ) : C n →ₗ[K] C (n+1) := s n ∘ₗ p n
  refine ⟨δ, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    change d 0 (s 0 (p 0 x)) = x
    rw [hs]
    rfl
  · intro n
    apply LinearMap.ext
    intro x
    change d (n+1) (s (n+1) (p (n+1) x)) + s n (p n (d n x)) = x
    rw [hs]
    have h := hp n ((d n).rangeRestrict x)
    change p n (d n x) = (d n).rangeRestrict x at h
    rw [h]
    change x - s n ((d n).rangeRestrict x) + s n ((d n).rangeRestrict x) = x
    exact sub_add_cancel _ _

theorem OMA.solution : type_of% @OMA.S_mo_339004.main := by
  classical
  intro K G _ _ _ _ d ε _ hε _ _ hex
  have hsurj : Function.Surjective (d 0) := by
    intro a
    refine ⟨exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K]
      (algebraMap K (UniversalEnvelopingAlgebra K G) a), ?_⟩
    rw [hε, AlgHom.commutes]
    rfl
  exact mo339004_contract (CE K G) d hsurj hex
