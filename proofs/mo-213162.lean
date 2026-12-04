import OMAStatements.S_mo_213162

open OMA.S_mo_213162

private lemma prime_not_dvd_finset_prod {R : Type} [CommRing R] [IsDomain R]
    {ι : Type} (x : ι → R) (s : Finset ι) {q : R} (hq : Prime q)
    (hs : ∀ i ∈ s, ¬ q ∣ x i) : ¬ q ∣ ∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using hq.not_dvd_one
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      intro hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact hs i (Finset.mem_insert_self i s) hd
      · exact ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)) hd

private lemma finset_prod_dvd_of_primes {R : Type} [CommRing R] [IsDomain R]
    {ι : Type} (x : ι → R) (s : Finset ι) (y : R)
    (hp : ∀ i ∈ s, Prime (x i))
    (hn : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ x i ∣ x j)
    (hd : ∀ i ∈ s, x i ∣ y) : (∏ i ∈ s, x i) ∣ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hpi := hp i (Finset.mem_insert_self i s)
      have hd' := ih
        (fun j hj => hp j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk hjk =>
          hn j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
        (fun j hj => hd j (Finset.mem_insert_of_mem hj))
      obtain ⟨z, hz⟩ := hd'
      have hi' : ¬ x i ∣ ∏ j ∈ s, x j :=
        prime_not_dvd_finset_prod x s hpi fun j hj =>
          hn i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
            (fun he => hi (he.symm ▸ hj))
      have hmul := hd i (Finset.mem_insert_self i s)
      rw [hz] at hmul
      obtain ⟨t, ht⟩ := (hpi.dvd_mul.mp hmul).resolve_left hi'
      refine ⟨t, ?_⟩
      rw [Finset.prod_insert hi, hz, ht, mul_left_comm, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_213162.main := by
  classical
  intro R _ _ n p h x hp hn W e Q T
  let I : W → Ideal R := fun w => Ideal.span {e w}
  let J : Fin n → Ideal R := fun i => Ideal.span {x i}
  have leIJ (i : {i // i ∈ h}) (w : {w : W // i.val ∉ w.val}) :
      I w.val ≤ J i.val := by
    apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    change e w.val ∈ Ideal.span {x i.val}
    rw [Ideal.mem_span_singleton]
    exact Finset.dvd_prod_of_mem x (Finset.mem_sdiff.mpr ⟨i.property, w.property⟩)
  let a : (W → R) →ₗ[R] (W → R) :=
    LinearMap.pi fun w => e w • LinearMap.proj w
  let b : (W → R) →ₗ[R] Q :=
    LinearMap.pi fun w => (Submodule.mkQ (I w)).comp (LinearMap.proj w)
  let c : Q →ₗ[R] T :=
    LinearMap.pi fun i => LinearMap.pi fun w =>
      (Submodule.liftQ (I w.val) (Submodule.mkQ (J i.val)) (by
        intro z hz
        change Ideal.Quotient.mk (J i.val) z = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (leIJ i w hz))).comp (LinearMap.proj w.val)
  have ha (u : W → R) (w : W) : a u w = e w * u w := rfl
  have hb (u : W → R) (w : W) :
      b u w = Ideal.Quotient.mk (I w) (u w) := rfl
  have hc (u : W → R) (i : {i // i ∈ h}) (w : {w : W // i.val ∉ w.val}) :
      c (b u) i w = Ideal.Quotient.mk (J i.val) (u w.val) := rfl
  have hbzero (u : W → R) (w : W) : b u w = 0 ↔ e w ∣ u w := by
    rw [hb, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hbs : Function.Surjective b := by
    intro v
    have hv (w : W) : ∃ r : R, Ideal.Quotient.mk (I w) r = v w :=
      Ideal.Quotient.mk_surjective (v w)
    choose u hu using hv
    exact ⟨u, funext hu⟩
  refine ⟨a, b, c, ha, hb, hc, ?_, ?_, hbs, ?_⟩
  · intro u v huv
    funext w
    have he : e w ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => (hp i (Finset.mem_sdiff.mp hi).1).ne_zero
    exact mul_left_cancel₀ he (congrFun huv w)
  · intro u
    constructor
    · intro hu
      have hd (w : W) : e w ∣ u w := (hbzero u w).mp (congrFun hu w)
      choose v hv using hd
      exact ⟨v, funext fun w => (ha v w).trans (hv w).symm⟩
    · rintro ⟨v, rfl⟩
      funext w
      exact (hbzero (a v) w).mpr ⟨v w, ha v w⟩
  · have hc0 (v : Q) (hv : c v = 0) : v = 0 := by
      obtain ⟨u, rfl⟩ := hbs v
      funext w
      apply (hbzero u w).mpr
      apply finset_prod_dvd_of_primes x (h \ w.val)
      · intro i hi
        exact hp i (Finset.mem_sdiff.mp hi).1
      · intro i hi j hj hij
        exact hn i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1 hij
      · intro i hi
        have hi' := Finset.mem_sdiff.mp hi
        have hz := congrFun (congrFun hv ⟨i, hi'.1⟩) ⟨w, hi'.2⟩
        rw [hc] at hz
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
        exact hz
    intro v v' hv
    apply sub_eq_zero.mp
    apply hc0
    rw [map_sub, hv, sub_self]
