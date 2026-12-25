import OMAStatements.S_mo_457552
import Mathlib

open OMA.S_mo_457552

theorem OMA.solution : type_of% @OMA.S_mo_457552.main := by
  have hmem_col : ∀ {R : Type _} [CommRing R] (I : Ideal R) (a r : R),
      r ∈ Submodule.colon I (Ideal.span {a}) ↔ r * a ∈ I := by
    intro R _ I a r
    rw [Submodule.mem_colon]
    constructor
    · intro h
      have := h a (Ideal.subset_span (Set.mem_singleton a))
      simpa [smul_eq_mul] using this
    · intro h x hx
      rw [SetLike.mem_coe, Ideal.mem_span_singleton'] at hx
      obtain ⟨s, rfl⟩ := hx
      change r • (s * a) ∈ I
      rw [smul_eq_mul, show r * (s * a) = s * (r * a) by ring]
      exact I.mul_mem_left s h
  have hdev : ∀ (R : Type _) [CommRing R] [IsNoetherianRing R] (C : Ideal R → Prop),
      C ⊤ →
      (∀ (I : Ideal R) (a : R), C (Submodule.colon I (Ideal.span {a})) → C (I ⊔ Ideal.span {a}) → C I) →
      (∀ P : Ideal R, P.IsPrime → C P) →
      ∀ I : Ideal R, C I := by
    intro R _ _ C htop hext hprime I
    refine WellFoundedGT.induction (α := Ideal R) I fun J ih => ?_
    by_cases hJt : J = ⊤
    · exact hJt ▸ htop
    · by_cases hJp : J.IsPrime
      · exact hprime J hJp
      · have hnot : ¬ ∀ x y : R, x * y ∈ J → x ∈ J ∨ y ∈ J := fun h => hJp ⟨hJt, fun hxy => h _ _ hxy⟩
        push Not at hnot
        obtain ⟨a, b, hab, ha, hb⟩ := hnot
        have hlt1 : J < J ⊔ Ideal.span {a} := by
          refine lt_of_le_of_ne le_sup_left fun heq => ha ?_
          rw [heq]
          exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton a))
        have hle2 : J ≤ Submodule.colon J (Ideal.span {a}) := fun x hx =>
          (hmem_col J a x).mpr (J.mul_mem_right a hx)
        have hb2 : b ∈ Submodule.colon J (Ideal.span {a}) :=
          (hmem_col J a b).mpr (by rwa [mul_comm])
        have hlt2 : J < Submodule.colon J (Ideal.span {a}) :=
          lt_of_le_of_ne hle2 fun heq => hb (heq ▸ hb2)
        exact hext J a (ih _ hlt2) (ih _ hlt1)
  refine ⟨?_, hdev, ?_⟩
  · intro R _ I a
    let mulA : R →ₗ[R] (R ⧸ I) :=
      (Submodule.mkQ I).comp (LinearMap.mulRight R a)
    have hle_col : Submodule.colon I (Ideal.span {a}) ≤ LinearMap.ker mulA := by
      intro r hr
      change Submodule.Quotient.mk (r * a) = (0 : R ⧸ I)
      exact (Submodule.Quotient.mk_eq_zero I).mpr ((hmem_col I a r).mp hr)
    let f : (R ⧸ Submodule.colon I (Ideal.span {a})) →ₗ[R] (R ⧸ I) :=
      Submodule.liftQ _ mulA hle_col
    let g : (R ⧸ I) →ₗ[R] (R ⧸ (I ⊔ Ideal.span {a})) :=
      Submodule.liftQ I (Submodule.mkQ (I ⊔ Ideal.span {a})) fun r hr => by
        change Submodule.Quotient.mk r = (0 : R ⧸ (I ⊔ Ideal.span {a}))
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_sup_left hr)
    refine ⟨f, g, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hr : r * a ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hq
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((hmem_col I a r).mpr hr)
    · ext q
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
      constructor
      · rintro ⟨q', hq'⟩
        obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
        have hdiff : s * a - r ∈ I :=
          (Submodule.Quotient.eq I).mp hq'
        have hr_mem : r ∈ I ⊔ Ideal.span {a} := by
          have hsa : s * a ∈ I ⊔ Ideal.span {a} :=
            Ideal.mem_sup_right (Ideal.mul_mem_left _ s (Ideal.subset_span (Set.mem_singleton a)))
          have := (I ⊔ Ideal.span {a}).sub_mem hsa (Ideal.mem_sup_left hdiff)
          simpa using this
        exact (Submodule.Quotient.mk_eq_zero _).mpr hr_mem
      · intro hker
        have hr_mem : r ∈ I ⊔ Ideal.span {a} := (Submodule.Quotient.mk_eq_zero _).mp hker
        rw [Submodule.mem_sup] at hr_mem
        obtain ⟨x, hxI, y, hyA, hxy⟩ := hr_mem
        rw [Ideal.mem_span_singleton'] at hyA
        obtain ⟨s, rfl⟩ := hyA
        refine ⟨Submodule.Quotient.mk s, ?_⟩
        change Submodule.Quotient.mk (s * a) = Submodule.Quotient.mk r
        refine (Submodule.Quotient.eq I).mpr ?_
        have : s * a - r = -x := by rw [← hxy]; ring
        rw [this]
        exact I.neg_mem hxI
    · intro q
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨Submodule.Quotient.mk r, rfl⟩
  · intro R _ _ _ C htop hext hmax I
    refine hdev R C htop hext (fun P hP => ?_) I
    have : P.IsPrime := hP
    exact hmax P inferInstance
