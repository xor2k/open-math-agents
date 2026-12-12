import OMAStatements.S_mo_256726

namespace OMA.TraceProof

open OMA.S_mo_256726
open scoped BigOperators

variable {A M Y Z : Type} [Ring A]
  [AddCommGroup M] [Module A M] [AddCommGroup Y] [Module A Y]
  [AddCommGroup Z] [Module A Z]

private def point (M : Type) [AddCommGroup M] [Module A M] (y : Y) :
    A × M →ₗ[A] Y :=
  (LinearMap.fst A A M).smulRight y

@[simp] private lemma point_apply (y : Y) (x : A × M) :
    point M y x = x.1 • y := rfl

private lemma comp_point (g : Y →ₗ[A] Z) (y : Y) :
    g.comp (point M y) = point M (g y) := by
  apply LinearMap.ext
  intro x
  simp

private def post (X : Type) [AddCommGroup X] [Module A X] (g : Y →ₗ[A] Z) :
    (X →ₗ[A] Y) →+ (X →ₗ[A] Z) where
  toFun p := g.comp p
  map_zero' := by ext x; simp
  map_add' p q := by ext x; simp

private lemma post_equivariant (X : Type) [AddCommGroup X] [Module A X]
    (g : Y →ₗ[A] Z) : Equivariant (post X g) :=
  fun _ _ => rfl

private lemma realize (F : (A × M →ₗ[A] Y) →+ (A × M →ₗ[A] Z))
    (hF : Equivariant F) :
    ∃ f : Y →ₗ[A] Z, ∀ p, F p = f.comp p := by
  let e : A × M := (1, 0)
  have he (y : Z) : point M y e = y := by simp [e]
  have h (p : A × M →ₗ[A] Y) (x : A × M) :
      F (point M (p x)) e = F p x := by
    have hh := congrArg (fun q : A × M →ₗ[A] Z => q e) (hF p (point M x))
    simpa only [comp_point, LinearMap.comp_apply, he] using hh
  let f : Y →ₗ[A] Z :=
    { toFun := fun y => F (point M y) e
      map_add' := by
        intro y z
        have ha : point (A := A) M (y + z) = point M y + point M z := by
          apply LinearMap.ext
          intro x
          simp [smul_add]
        simp [ha]
      map_smul' := by
        intro a y
        have hae : a • e = (a, 0) := by simp [e, Prod.smul_mk, smul_eq_mul]
        have hh := h (point M y) (a • e)
        rw [hae] at hh
        simp only [point_apply] at hh
        rw [← hae, map_smul] at hh
        exact hh }
  exact ⟨f, fun p => LinearMap.ext fun x => (h p x).symm⟩

private lemma ordered_iff :
    Ordered A (A × M) Y Z ↔ Covers A Y Z := by
  classical
  constructor
  · rintro ⟨ι, hι, F, hF, hi, hr⟩
    obtain ⟨f, hf⟩ := realize F hF
    refine ⟨ι, hι, f, ?_, ?_⟩
    · intro u v huv
      have hh : F (point M u) = F (point M v) := by
        rw [hf, hf, comp_point, comp_point, huv]
      simpa using congrArg (fun p : A × M →ₗ[A] (ι → Y) => p (1, 0)) (hi hh)
    · intro g z hz
      obtain ⟨y, rfl⟩ := hz
      have ht : InTrace A (A × M) Y (g.comp (point M y)) :=
        AddSubgroup.subset_closure ⟨post (A × M) g, post_equivariant _ _, point M y, rfl⟩
      obtain ⟨p, hp⟩ := (hr _).mp ht
      rw [hf] at hp
      refine ⟨p (1, 0), ?_⟩
      simpa using congrArg (fun q : A × M →ₗ[A] Z => q (1, 0)) hp
  · rintro ⟨ι, hι, f, hf, hc⟩
    let : Fintype ι := Fintype.ofFinite ι
    refine ⟨ι, hι, post (A × M) f, post_equivariant _ _, ?_, ?_⟩
    · intro p q hpq
      exact LinearMap.ext fun x =>
        hf (congrArg (fun r : A × M →ₗ[A] Z => r x) hpq)
    · intro q
      constructor
      · intro hq
        let K : AddSubgroup (A × M →ₗ[A] Z) :=
          { carrier := {r | ∀ x, r x ∈ LinearMap.range f}
            zero_mem' := fun _ => (LinearMap.range f).zero_mem
            add_mem' := fun hp hr x => (LinearMap.range f).add_mem (hp x) (hr x)
            neg_mem' := fun hp x => (LinearMap.range f).neg_mem (hp x) }
        have hK : q ∈ K := by
          refine (AddSubgroup.closure_le K).mpr ?_ hq
          rintro r ⟨F, hF, p, rfl⟩
          obtain ⟨g, hg⟩ := realize F hF
          rw [hg]
          exact fun x => hc g ⟨p x, rfl⟩
        let p := (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
          (q.codRestrict (LinearMap.range f) hK)
        refine ⟨p, LinearMap.ext fun x => ?_⟩
        change f (p x) = q x
        rw [← LinearEquiv.ofInjective_apply (h := hf)]
        exact congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply _)
      · rintro ⟨p, rfl⟩
        let s (i : ι) : Y →ₗ[A] (ι → Y) := LinearMap.single A (fun _ : ι => Y) i
        let t (i : ι) : A × M →ₗ[A] Y := (LinearMap.proj i).comp p
        have hsum : (∑ i, (f.comp (s i)).comp (t i)) = f.comp p := by
          apply LinearMap.ext
          intro x
          simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum]
          congr 1
          simpa only [s, t, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
            using (LinearMap.sum_single_apply (fun _ : ι => Y) (p x))
        change InTrace A (A × M) Y (f.comp p)
        rw [← hsum]
        apply AddSubgroup.sum_mem
        intro i _
        exact AddSubgroup.subset_closure
          ⟨post (A × M) (f.comp (s i)), post_equivariant _ _, t i, rfl⟩

private lemma covers_regular :
    Covers A A M ↔ ∃ (ι : Type) (_ : Finite ι), Nonempty ((ι → A) ≃ₗ[A] M) := by
  constructor
  · rintro ⟨ι, hι, f, hf, hc⟩
    refine ⟨ι, hι, ⟨LinearEquiv.ofBijective f ⟨hf, ?_⟩⟩⟩
    intro m
    let g : A →ₗ[A] M := (LinearMap.id : A →ₗ[A] A).smulRight m
    exact hc g (show m ∈ LinearMap.range g from ⟨1, by simp [g]⟩)
  · rintro ⟨ι, hι, ⟨e⟩⟩
    exact ⟨ι, hι, e.toLinearMap, e.injective, fun g z _ => ⟨e.symm z, e.apply_symm_apply z⟩⟩

private lemma covers_simple [IsNoetherian A A] [IsSimpleModule A M] :
    Covers A M A := by
  classical
  let S := isotypicComponent A A M
  let : Module.Finite A S := ⟨IsNoetherian.noetherian ⊤⟩
  have hs : IsIsotypicOfType A S M := IsIsotypicOfType.isotypicComponent A A M
  obtain ⟨n, ⟨e⟩⟩ := hs.linearEquiv_fun
  let f : (Fin n → M) →ₗ[A] A := S.subtype.comp e.symm.toLinearMap
  refine ⟨Fin n, inferInstance, f, S.subtype_injective.comp e.symm.injective, ?_⟩
  intro g z hz
  have hS : z ∈ S := by
    rcases g.injective_or_eq_zero with hg | rfl
    · exact (le_sSup (show LinearMap.range g ∈ {N : Submodule A A | Nonempty (N ≃ₗ[A] M)}
          from ⟨(LinearEquiv.ofInjective g hg).symm⟩)) hz
    · obtain ⟨m, rfl⟩ := hz
      exact S.zero_mem
  exact ⟨e ⟨z, hS⟩, congrArg Subtype.val (e.symm_apply_apply ⟨z, hS⟩)⟩

end OMA.TraceProof

open OMA.S_mo_256726 OMA.TraceProof in
theorem OMA.solution : type_of% @OMA.S_mo_256726.main := by
  intro A M _ _ _
  have h : Stratified A M ↔ Covers A M A ∨
      ∃ (ι : Type) (_ : Finite ι), Nonempty ((ι → A) ≃ₗ[A] M) :=
    or_congr ordered_iff (ordered_iff.trans covers_regular)
  exact ⟨h, fun _ _ => h.mpr (Or.inl covers_simple)⟩
