import OMAStatements.S_mo_184908

/-!
The complement of the line-intersection graph of the split Hermitian quadrangle gives the
packing in Hao Chen's *Ball packings with high chromatic numbers from strongly regular graphs*
(https://arxiv.org/abs/1502.02070).
-/

open scoped BigOperators Polynomial
open Function Module

namespace OMA.Mo184908
noncomputable section

open OMA.S_mo_184908
open scoped BigOperators

/-- At each step, the contacts of a vertex minimizing one coordinate lie in a closed hemisphere. -/
private theorem colorUpper (d m : ℕ) (hd : 0 < d) (hm : BoundsHemisphere d m)
    (n : ℕ) (x : Fin n → Point d) (hx : Separated x) :
    (contactGraph x).Colorable (m + 1) := by
  classical
  let k : Fin d := ⟨0, hd⟩
  have aux (s : Finset (Fin n)) :
      ∃ c : Fin n → Fin (m + 1), ∀ i ∈ s, ∀ j ∈ s,
        (contactGraph x).Adj i j → c i ≠ c j := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨v, hvs, hv⟩ := s.exists_min_image (fun i => x i k) hs
        let t := (s.erase v).filter fun i => (contactGraph x).Adj v i
        let e := (Fintype.equivFin ↥t).symm
        have hmem (i : ↥t) : (i : Fin n) ∈ s :=
          Finset.mem_of_mem_erase (Finset.mem_filter.mp i.property).1
        have hadj (i : ↥t) : (contactGraph x).Adj v i :=
          (Finset.mem_filter.mp i.property).2
        let y : Fin (Fintype.card ↥t) → Point d := fun i => x (e i) - x v
        have hcard : t.card ≤ m := by
          rw [← Fintype.card_coe]
          refine hm _ y (EuclideanSpace.single k 1) (by simp) ?_ ?_
          · intro i j hij
            have he : (e i : Fin n) ≠ e j :=
              fun h => hij (e.injective (Subtype.ext h))
            exact (dist_sub_right _ _ _).trans_ge (hx _ _ he)
          · intro i
            refine ⟨?_, ?_⟩
            · change ‖x (e i) - x v‖ = 1
              rw [← dist_eq_norm, dist_comm]
              exact (hadj (e i)).2
            · simpa [PiLp.single_apply, y, PiLp.sub_apply, mul_comm] using
                sub_nonneg.mpr (hv _ (hmem (e i)))
        obtain ⟨c, hc⟩ := ih (s.erase v) (Finset.erase_ssubset hvs)
        have hnot : ∃ a : Fin (m + 1), a ∉ t.image c := by
          by_contra! h
          have heq : t.image c = Finset.univ := Finset.eq_univ_of_forall h
          have hle := Finset.card_image_le (s := t) (f := c)
          rw [heq, Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨a, ha⟩ := hnot
        refine ⟨Function.update c v a, ?_⟩
        have hv' (j : Fin n) (hj : j ∈ s) (h : (contactGraph x).Adj v j) :
            a ≠ c j := by
          intro heq
          apply ha
          rw [heq]
          exact Finset.mem_image_of_mem c <|
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h.ne.symm, hj⟩, h⟩
        intro i hi j hj h
        by_cases hiv : i = v
        · subst i
          simpa [Function.update, h.ne, h.ne.symm] using hv' j hj h
        by_cases hjv : j = v
        · subst j
          simpa [Function.update, hiv] using (hv' i hi h.symm).symm
        simpa [Function.update, hiv, hjv] using
          hc i (Finset.mem_erase.mpr ⟨hiv, hi⟩) j (Finset.mem_erase.mpr ⟨hjv, hj⟩) h
      · refine ⟨fun _ => 0, ?_⟩
        simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨c, hc⟩ := aux Finset.univ
  exact ⟨SimpleGraph.Coloring.mk c (fun h => hc _ (Finset.mem_univ _) _ (Finset.mem_univ _) h)⟩

/-- The trace of a quadratic finite-field extension attains one in every characteristic. -/
private theorem traceOne {K : Type*} [Field K] (σ : K ≃+* K)
    (hσ : ∀ a, σ (σ a) = a) (hne : ∃ a, σ a ≠ a) :
    ∃ r : K, r + σ r = 1 := by
  obtain ⟨a, ha⟩ := hne
  have htrace : ∃ w : K, w + σ w ≠ 0 := by
    by_contra! h
    have h2 := h 1
    rw [map_one] at h2
    have hσa := eq_neg_of_add_eq_zero_right (h a)
    apply ha
    rw [hσa, neg_eq_iff_add_eq_zero]
    have he : (1 + 1 : K) * a = 0 * a := congrArg (· * a) h2
    rwa [add_mul, one_mul, zero_mul] at he
  obtain ⟨w, hw⟩ := htrace
  let c := w + σ w
  have hσc : σ c = c := by simp [c, hσ, add_comm]
  refine ⟨w / c, ?_⟩
  rw [map_div₀, hσc, ← add_div, div_self hw]

private theorem cardTraceZero {K : Type*} [Field K] [Fintype K] (σ : K ≃+* K)
    (hσ : ∀ a, σ (σ a) = a) (hne : ∃ a, σ a ≠ a) (q : ℕ)
    (hK : Fintype.card K = q ^ 2) :
    Nat.card {a : K // a + σ a = 0} = q := by
  classical
  let Z := {a : K // a + σ a = 0}
  let F := {a : K // σ a = a}
  obtain ⟨a, ha⟩ := hne
  let t := a - σ a
  have ht : t ≠ 0 := sub_ne_zero.mpr ha.symm
  have hσt : σ t = -t := by simp [t, hσ]
  obtain ⟨r, hr⟩ := traceOne σ hσ ⟨a, ha⟩
  let e : F ≃ Z :=
    { toFun := fun x => ⟨t * x, by
        rw [map_mul, hσt, x.property, neg_mul, add_neg_cancel]⟩
      invFun := fun x => ⟨x / t, by
        have hx := eq_neg_of_add_eq_zero_right x.property
        change σ (x.val / t) = x.val / t
        rw [map_div₀, hx, hσt, neg_div_neg_eq]⟩
      left_inv := fun x => Subtype.ext (mul_div_cancel_left₀ _ ht)
      right_inv := fun x => Subtype.ext (mul_comm t _ |>.trans (div_mul_cancel₀ _ ht)) }
  let tr := fun x : K => x + σ x
  have htr (x : K) : σ (tr x) = tr x := by simp [tr, hσ, add_comm]
  have htrr (x : F) : tr (r * x) = x := by
    change r * x.val + σ (r * x.val) = x.val
    rw [map_mul, x.property, ← add_mul, hr, one_mul]
  let e' : K ≃ Z × F :=
    { toFun := fun x => ⟨⟨x - r * tr x, by
          change tr (x - r * tr x) = 0
          have hh := htrr ⟨tr x, htr x⟩
          dsimp at hh
          unfold tr at hh ⊢
          rw [map_sub]
          linear_combination -hh⟩, ⟨tr x, htr x⟩⟩
      invFun := fun y => y.1 + r * y.2
      left_inv := fun x => sub_add_cancel _ _
      right_inv := fun ⟨z, x⟩ => by
        have hh : tr (z.val + r * x.val) = x.val := by
          change z.val + r * x.val + σ (z.val + r * x.val) = x.val
          rw [map_add]
          have hz := z.property
          have he := htrr x
          unfold tr at he
          linear_combination hz + he
        apply Prod.ext <;> apply Subtype.ext
        · change z.val + r * x.val - r * tr (z.val + r * x.val) = z.val
          rw [hh, add_sub_cancel_right]
        · exact hh }
  have hc := Nat.card_congr e'
  rw [Nat.card_eq_fintype_card (α := K), hK, Nat.card_prod, Nat.card_congr e, ← pow_two] at hc
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0) hc).symm

private theorem fieldExtension (q : ℕ) (hq : IsPrimePow q) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (σ : K ≃+* K),
      Fintype.card K = q ^ 2 ∧ (∀ a, σ (σ a) = a) ∧ (∃ a, σ a ≠ a) := by
  classical
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p (n * 2)
  let : Fintype K := Fintype.ofFinite K
  let σ : K ≃+* K := RingEquiv.ofBijective (iterateFrobenius K p n)
    (Finite.injective_iff_bijective.mp (iterateFrobenius_inj K p n))
  have hcard : Fintype.card K = (p ^ n) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (n * 2) (by omega : n * 2 ≠ 0), pow_mul]
  have happ (a : K) : σ a = a ^ (p ^ n) := rfl
  refine ⟨K, inferInstance, inferInstance, σ, hcard, fun a => ?_, ?_⟩
  · rw [happ, happ, ← pow_mul, ← pow_two, ← hcard, FiniteField.pow_card]
  · by_contra! h
    have hle : Fintype.card K ≤ p ^ n := by
      have hh := Polynomial.card_roots' (p := (Polynomial.X ^ (p ^ n) - Polynomial.X : K[X]))
      have hq1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.one_lt
      have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq K hq1
      have hne := FiniteField.X_pow_card_sub_X_ne_zero K hq1
      have hall : (Polynomial.X ^ (p ^ n) - Polynomial.X : K[X]).roots.toFinset = Finset.univ := by
        ext x
        simp [Polynomial.mem_roots hne, ← happ, h]
      rw [← hdeg, ← Finset.card_univ, ← hall]
      exact (Multiset.toFinset_card_le _).trans hh
    rw [hcard] at hle
    nlinarith [Nat.one_lt_pow hn.ne' hp.one_lt]

section Geometry

open Submodule
open LinearMap

variable {K : Type*} [Field K] [Fintype K] (σ : K ≃+* K)

private abbrev V (K : Type*) := Fin 4 → K

/-- The split form on two hyperbolic pairs. Conjugation of the first argument makes it Hermitian. -/
private def B : LinearMap.BilinForm K (V K) :=
  LinearMap.mk₂ K (fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

omit [Fintype K] in
private theorem B_apply (x y : V K) :
    B x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 := rfl

omit [Fintype K] in
omit [Fintype K] in
private theorem B_nondegenerate : (B (K := K)).Nondegenerate := by
  have hs (x y : V K) : B x y = B y x := by simp only [B_apply]; ring
  have hn (x : V K) (h : ∀ y, B x y = 0) : x = 0 := by
    funext j
    fin_cases j
    · simpa [B_apply, Pi.single_apply] using h (Pi.single 1 1)
    · simpa [B_apply, Pi.single_apply] using h (Pi.single 0 1)
    · simpa [B_apply, Pi.single_apply] using h (Pi.single 3 1)
    · simpa [B_apply, Pi.single_apply] using h (Pi.single 2 1)
  exact ⟨hn, fun x h => hn x (fun y => (hs _ _).trans (h y))⟩

private def conjV : V K →ₛₗ[σ.toRingHom] V K where
  toFun x j := σ (x j)
  map_add' x y := funext fun j => map_add σ (x j) (y j)
  map_smul' a x := funext fun j => map_mul σ a (x j)

private def H : V K →ₛₗ[σ.toRingHom] V K →ₗ[K] K :=
  LinearMap.comp B (conjV σ)

omit [Fintype K] in
private theorem H_apply (x y : V K) :
    H σ x y = σ (x 0) * y 1 + σ (x 1) * y 0 + σ (x 2) * y 3 + σ (x 3) * y 2 := rfl

omit [Fintype K] in
private theorem H_symm (hσ : ∀ a, σ (σ a) = a) (x y : V K) :
    σ (H σ x y) = H σ y x := by
  simp only [H_apply, map_add, map_mul, hσ]
  ring

omit [Fintype K] in
private theorem H_zero_comm (hσ : ∀ a, σ (σ a) = a) (x y : V K) :
    H σ x y = 0 ↔ H σ y x = 0 := by
  constructor <;> intro hx
  · rw [← H_symm σ hσ, hx, map_zero]
  · rw [← H_symm σ hσ, hx, map_zero]

private def orth (W : Submodule K (V K)) : Submodule K (V K) :=
  W.orthogonalBilin (H σ)

omit [Fintype K] in
omit [Fintype K] in
private theorem finrank_V : finrank K (V K) = 4 := by
  simp [V]

private theorem finrank_orth (W : Submodule K (V K)) :
    finrank K (orth σ W) = 4 - finrank K W := by
  let f := conjV σ
  have hf : Injective f := by
    intro x y he
    funext j
    exact σ.injective (congrFun he j)
  let : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
    ⟨RingHom.ext σ.symm_apply_apply, RingHom.ext σ.apply_symm_apply⟩
  let : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
    ⟨RingHom.ext σ.apply_symm_apply, RingHom.ext σ.symm_apply_apply⟩
  have hcard := Nat.card_congr (Submodule.equivMapOfInjective f hf W).toEquiv
  rw [Module.natCard_eq_pow_finrank (K := K) (V := W),
    Module.natCard_eq_pow_finrank (K := K) (V := W.map f)] at hcard
  have hr : finrank K W = finrank K (W.map f) :=
    (Nat.pow_right_injective (Finite.one_lt_card (α := K))) hcard
  have ho : orth σ W = B.orthogonal (W.map f) := by
    ext y
    change (∀ x ∈ W, B (f x) y = 0) ↔ _
    change _ ↔ ∀ z ∈ W.map f, B z y = 0
    constructor
    · intro h z hz
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
      exact h x hx
    · intro h x hx
      exact h (f x) (Submodule.mem_map_of_mem hx)
  rw [ho, LinearMap.BilinForm.finrank_orthogonal B_nondegenerate, finrank_V, ← hr]

omit [Fintype K] in
private theorem H_span_zero (x y : V K) (h : H σ x y = 0) :
    ∀ z ∈ K ∙ x, ∀ w ∈ K ∙ y, H σ z w = 0 := by
  intro z hz w hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [show H σ (a • x) = σ a • H σ x from (H σ).map_smulₛₗ a x]
  rw [LinearMap.smul_apply, (H σ x).map_smul, h, smul_zero, smul_zero]

omit [Fintype K] in
private theorem span_le_orth (x y : V K) (h : H σ x y = 0) :
    K ∙ y ≤ orth σ (K ∙ x) :=
  fun _ hw _ hz => H_span_zero σ x y h _ hz _ hw

omit [Fintype K] in
private theorem orth_span_eq_ker (x : V K) : orth σ (K ∙ x) = LinearMap.ker (H σ x) := by
  ext y
  refine ⟨fun hy => hy _ (Submodule.mem_span_singleton_self x), fun hy z hz => ?_⟩
  exact H_span_zero σ x y hy _ hz _ (Submodule.mem_span_singleton_self y)

private theorem orth_orth (hσ : ∀ a, σ (σ a) = a) (W : Submodule K (V K)) :
    orth σ (orth σ W) = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx y hy
    exact (H_zero_comm σ hσ _ _).mp (hy _ hx)
  · rw [finrank_orth, finrank_orth]
    have := W.finrank_le
    rw [finrank_V] at this
    omega

private def totallyIso (W : Submodule K (V K)) : Prop := W ≤ orth σ W

private def HP := {W : Submodule K (V K) // finrank K W = 1 ∧ totallyIso σ W}
private def HL := {W : Submodule K (V K) // finrank K W = 2 ∧ totallyIso σ W}

private theorem selfOrth (l : HL σ) : orth σ l.val = l.val :=
  (Submodule.eq_of_le_of_finrank_le l.property.2 (by rw [finrank_orth, l.property.1])).symm

omit [Fintype K] in
private theorem dimSpan (x y : V K) (hx : x ≠ 0) (hy : y ∉ K ∙ x) :
    finrank K ((K ∙ x) ⊔ (K ∙ y) : Submodule K (V K)) = 2 := by
  have hy0 : y ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
  have he : (K ∙ x) ⊓ (K ∙ y) = (⊥ : Submodule K (V K)) := by
    by_contra ht
    have hlt : (K ∙ x) ⊓ (K ∙ y) < (K ∙ y) :=
      lt_of_le_of_ne inf_le_right (fun he => hy ((inf_eq_right.mp he) (Submodule.mem_span_singleton_self y)))
    have hh := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_span_singleton hy0, Nat.lt_one_iff, Submodule.finrank_eq_zero] at hh
    exact ht hh
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ x) (K ∙ y)
  rwa [he, finrank_bot, add_zero, finrank_span_singleton hx, finrank_span_singleton hy0] at hh

omit [Fintype K] in
private theorem isoSpan (hσ : ∀ a, σ (σ a) = a) (x y : V K)
    (hx : H σ x x = 0) (hy : H σ y y = 0) (hxy : H σ x y = 0) :
    totallyIso σ ((K ∙ x) ⊔ (K ∙ y)) := by
  intro z hz w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
  simp only [map_add, LinearMap.add_apply,
    H_span_zero σ x x hx _ ha _ hu, H_span_zero σ x y hxy _ ha _ hv,
    H_span_zero σ y x ((H_zero_comm σ hσ _ _).mp hxy) _ hb _ hu,
    H_span_zero σ y y hy _ hb _ hv, add_zero]

omit [Fintype K] in
private theorem nonemptyHL (hσ : ∀ a, σ (σ a) = a) : Nonempty (HL σ) := by
  let x : V K := Pi.single 0 1
  let y : V K := Pi.single 2 1
  have hx : x ≠ 0 := by intro h; simpa [x] using congrFun h 0
  have hy : y ∉ K ∙ x := by
    intro h
    obtain ⟨a, h⟩ := Submodule.mem_span_singleton.mp h
    simpa [x, y, Pi.smul_apply, Pi.single_apply] using congrFun h 2
  exact ⟨⟨_, dimSpan x y hx hy, isoSpan σ hσ x y
    (by rw [H_apply]; simp [x])
    (by rw [H_apply]; simp [y])
    (by rw [H_apply]; simp [x, y])⟩⟩

omit [Fintype K] in
private theorem rankInfLine (l m : HL σ) (hne : l ≠ m) :
    finrank K (l.val ⊓ m.val : Submodule K (V K)) ≤ 1 := by
  have hh : l.val ⊓ m.val < l.val := by
    refine lt_of_le_of_ne inf_le_left (fun he => hne (Subtype.ext ?_))
    apply Submodule.eq_of_le_of_finrank_le (inf_eq_left.mp he)
    rw [l.property.1, m.property.1]
  have h := Submodule.finrank_lt_finrank_of_lt hh
  rw [l.property.1] at h
  omega

private theorem rankLineInterKer (hσ : ∀ a, σ (σ a) = a) (x : V K) (l : HL σ) (hx : x ∉ l.val) :
    finrank K (l.val ⊓ LinearMap.ker (H σ x) : Submodule K (V K)) = 1 := by
  have hne : ¬ l.val ≤ LinearMap.ker (H σ x) := by
    intro h
    apply hx
    rw [← selfOrth σ l]
    exact fun y hy => (H_zero_comm σ hσ _ _).mp (h hy)
  let f := (H σ x).domRestrict l.val
  obtain ⟨y, hyl, hy⟩ := SetLike.not_le_iff_exists.mp hne
  have hn : f ⟨y, hyl⟩ ≠ 0 := hy
  have hsurj : Surjective f := fun a => ⟨(a / f ⟨y, hyl⟩) • ⟨y, hyl⟩, by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]⟩
  have hr := f.finrank_range_add_finrank_ker
  have he : f.ker = (l.val ⊓ LinearMap.ker (H σ x)).comap l.val.subtype := by
    ext z
    exact ⟨fun h => ⟨z.property, h⟩, fun h => h.2⟩
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    he, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq, l.property.1] at hr
  omega

omit [Fintype K] in
private theorem pointGenerator (p : HP σ) :
    ∃ x : V K, x ≠ 0 ∧ p.val = K ∙ x ∧ H σ x x = 0 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := p.val) (fun h => by have hp := p.property.1; rw [h, finrank_bot] at hp; omega)
  exact ⟨x, hx0, eq_span_singleton_of_mem_of_finrank_eq_one p.property.1 hx hx0,
    p.property.2 hx _ hx⟩

private theorem perpPair (hσ : ∀ a, σ (σ a) = a) (r : K) (hr : r + σ r = 1)
    (x : V K) (hx : x ≠ 0) :
    ∃ y z : V K, y ∈ orth σ (K ∙ x) ∧ z ∈ orth σ (K ∙ x) ∧
      H σ y y = 0 ∧ H σ z z = 0 ∧ H σ y z = 1 := by
  obtain ⟨l⟩ := nonemptyHL σ hσ
  have hy : ∃ y ∈ l.val ⊓ LinearMap.ker (H σ x), y ∉ K ∙ x := by
    by_cases h : x ∈ l.val
    · have hker : l.val ≤ LinearMap.ker (H σ x) := fun _ hz => l.property.2 hz _ h
      rw [inf_eq_left.mpr hker, ← SetLike.not_le_iff_exists]
      intro hle
      have hh := Submodule.finrank_mono hle
      rw [l.property.1, finrank_span_singleton hx] at hh
      omega
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := l.val ⊓ LinearMap.ker (H σ x))
        (fun hh => by have hd := rankLineInterKer σ hσ x l h; rw [hh, finrank_bot] at hd; omega)
      refine ⟨y, hy, fun hys => h ?_⟩
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hys
      have ha0 : a ≠ 0 := fun he => hy0 (by simpa [he] using ha.symm)
      have hm := l.val.smul_mem a⁻¹ hy.1
      rwa [← ha, inv_smul_smul₀ ha0] at hm
  obtain ⟨y, hy, hyx⟩ := hy
  have hyy := l.property.2 hy.1 _ hy.1
  have hyperp : y ∈ orth σ (K ∙ x) := (orth_span_eq_ker σ x).symm ▸ hy.2
  have hnot : y ∉ orth σ (orth σ (K ∙ x)) := by rwa [orth_orth σ hσ]
  change ¬∀ z ∈ orth σ (K ∙ x), H σ z y = 0 at hnot
  push Not at hnot
  obtain ⟨w, hw, hwy⟩ := hnot
  have hyw : H σ y w ≠ 0 := fun h => hwy ((H_zero_comm σ hσ _ _).mp h)
  let v := (H σ y w)⁻¹ • w
  have hv : v ∈ orth σ (K ∙ x) := (orth σ (K ∙ x)).smul_mem _ hw
  have hyv : H σ y v = 1 := by
    change H σ y ((H σ y w)⁻¹ • w) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hyw]
  have hvy : H σ v y = 1 := by rw [← H_symm σ hσ, hyv, map_one]
  let a := -(H σ v v) * r
  let z := v + a • y
  have hsa : a + σ a = - H σ v v := by
    simp only [a, map_mul, map_neg, H_symm σ hσ]
    rw [← mul_add, hr, mul_one]
  have hz : z ∈ orth σ (K ∙ x) := (orth σ _).add_mem hv ((orth σ _).smul_mem a hyperp)
  refine ⟨y, z, hyperp, hz, hyy, ?_, ?_⟩
  · change H σ (v + a • y) (v + a • y) = 0
    simp only [map_add, LinearMap.add_apply,
      show H σ (a • y) = σ a • H σ y from (H σ).map_smulₛₗ a y,
      LinearMap.smul_apply, (H σ v).map_smul, (H σ y).map_smul,
      hyy, hvy, hyv, smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [add_assoc, add_comm (σ a) a, hsa, add_neg_cancel]
  · change H σ y (v + a • y) = 1
    rw [(H σ y).map_add, (H σ y).map_smul a y, hyy, smul_zero, add_zero, hyv]

/-- The unique point on a line collinear with an external point is its intersection with the
external point's polar hyperplane. -/
private theorem orthIsoRankOne (hσ : ∀ a, σ (σ a) = a) (p : HP σ) (l : HL σ)
    (hp : ¬p.val ≤ l.val) :
    ∃! a : HP σ, a.val ≤ l.val ∧ ∃ m : HL σ, p.val ≤ m.val ∧ a.val ≤ m.val := by
  obtain ⟨x, hx0, hx, hxx⟩ := pointGenerator σ p
  have hxl : x ∉ l.val := fun h => hp (hx ▸ (Submodule.span_singleton_le_iff_mem x _).mpr h)
  let W := l.val ⊓ LinearMap.ker (H σ x)
  have hW : finrank K W = 1 := rankLineInterKer σ hσ x l hxl
  let a : HP σ := ⟨W, hW, fun _ hy _ hz => l.property.2 hy.1 _ hz.1⟩
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := W) (fun h => by rw [h, finrank_bot] at hW; omega)
  have hys : W = K ∙ y := eq_span_singleton_of_mem_of_finrank_eq_one hW hy hy0
  have hyx : y ∉ K ∙ x := by
    intro ht
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ht
    have hb0 : b ≠ 0 := fun he => hy0 (by simpa [he] using hb.symm)
    have hm := l.val.smul_mem b⁻¹ hy.1
    rw [← hb, inv_smul_smul₀ hb0] at hm
    exact hxl hm
  let m : HL σ := ⟨_, dimSpan x y hx0 hyx, isoSpan σ hσ x y hxx
    (l.property.2 hy.1 _ hy.1) hy.2⟩
  refine ⟨a, ⟨inf_le_left, m, ?_, ?_⟩, ?_⟩
  · exact hx ▸ le_sup_left
  · change W ≤ (K ∙ x) ⊔ (K ∙ y)
    rw [hys]
    exact le_sup_right
  · rintro b ⟨hbl, n, hpn, hbn⟩
    apply Subtype.ext
    apply Submodule.eq_of_le_of_finrank_le
    · intro w hw
      refine ⟨hbl hw, ?_⟩
      exact n.property.2 (hbn hw) x (hpn (hx ▸ Submodule.mem_span_singleton_self x))
    · exact hW.le.trans_eq b.property.1.symm

private theorem cardPointsOnLine (q : ℕ) (hK : Fintype.card K = q ^ 2)
    (hq : 1 < q) (l : HL σ) :
    Nat.card {p : HP σ // p.val ≤ l.val} = q ^ 2 + 1 := by
  let e : {p : HP σ // p.val ≤ l.val} ≃ {W : Submodule K l.val // finrank K W = 1} :=
    { toFun := fun p => ⟨p.val.val.comap l.val.subtype,
        (Submodule.comapSubtypeEquivOfLe p.property).finrank_eq.trans p.val.property.1⟩
      invFun := fun W => ⟨⟨W.val.map l.val.subtype,
        (Submodule.equivMapOfInjective _ l.val.subtype_injective W.val).finrank_eq.symm.trans W.property,
        fun y hy z hz => by
          obtain ⟨a, _, rfl⟩ := Submodule.mem_map.mp hy
          obtain ⟨b, _, rfl⟩ := Submodule.mem_map.mp hz
          exact l.property.2 a.property _ b.property⟩,
        by intro x hx; rcases Submodule.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.property⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        exact Submodule.map_comap_eq_of_le (by simpa using p.property)
      right_inv := fun W => by
        apply Subtype.ext
        exact Submodule.comap_map_eq_of_injective l.val.subtype_injective _ }
  rw [Nat.card_congr (e.trans (Projectivization.equivSubmodule K l.val).symm)]
  have he := Projectivization.card K l.val
  rw [Module.natCard_eq_pow_finrank (K := K) (V := l.val), l.property.1,
    Nat.card_eq_fintype_card (α := K), hK] at he
  have hq' : 1 < q ^ 2 := by nlinarith
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q ^ 2 - 1 by omega)
  rw [← he]
  have h4 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring]
  zify [show 1 ≤ q ^ 2 by omega, h4]
  ring
/-- Lines through a point correspond to the isotropic directions in the two-dimensional quotient
of its polar hyperplane by the point. In a hyperbolic basis these are the trace-zero slopes
together with the direction at infinity. -/
private theorem cardLinesOnPoint (hσ : ∀ a, σ (σ a) = a) (r : K) (hr : r + σ r = 1)
    (q : ℕ) (hK : Fintype.card K = q ^ 2) (hne : ∃ a, σ a ≠ a) (p : HP σ) :
    Nat.card {l : HL σ // p.val ≤ l.val} = q + 1 := by
  classical
  obtain ⟨x, hx0, hx, hxx⟩ := pointGenerator σ p
  let X := K ∙ x
  let W := orth σ X
  obtain ⟨y, z, hy, hz, hyy, hzz, hyz⟩ := perpPair σ hσ r hr x hx0
  have hzy : H σ z y = 1 := by rw [← H_symm σ hσ, hyz, map_one]
  have hxy : H σ x y = 0 := hy _ (Submodule.mem_span_singleton_self x)
  have hxz : H σ x z = 0 := hz _ (Submodule.mem_span_singleton_self x)
  have hyx : H σ y x = 0 := (H_zero_comm σ hσ _ _).mp hxy
  have hzx : H σ z x = 0 := (H_zero_comm σ hσ _ _).mp hxz
  let f := ((H σ z).prod (H σ y)).domRestrict W
  have f_apply (w : W) : f w = (H σ z w.val, H σ y w.val) := rfl
  have hf : Surjective f := by
    rintro ⟨a,b⟩
    refine ⟨⟨a • y + b • z, W.add_mem (W.smul_mem a hy) (W.smul_mem b hz)⟩, ?_⟩
    rw [f_apply]
    simp only [map_add, (H σ z).map_smul, (H σ y).map_smul, hzy, hzz, hyy, hyz,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hXW : X ≤ W := span_le_orth σ x x hxx
  have hker : f.ker = X.comap W.subtype := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · intro w hw
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (show w.val ∈ X from hw)
      rw [LinearMap.mem_ker, f_apply, ← ha, (H σ z).map_smul a x, (H σ y).map_smul a x,
        hzx, hyx, smul_zero]
      rfl
    · have hdim := f.finrank_range_add_finrank_ker
      change finrank K f.range + finrank K f.ker = finrank K W at hdim
      rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_prod,
        Module.finrank_self, show finrank K W = 3 by
          change finrank K (orth σ X) = 3
          rw [finrank_orth, finrank_span_singleton hx0]] at hdim
      rw [(Submodule.comapSubtypeEquivOfLe hXW).finrank_eq, finrank_span_singleton hx0]
      omega
  have hres (w : V K) (hw : w ∈ W) :
      w - (H σ z w • y + H σ y w • z) ∈ X := by
    let a := H σ z w
    let b := H σ y w
    let u : W := ⟨w - (a • y + b • z),
      W.sub_mem hw (W.add_mem (W.smul_mem _ hy) (W.smul_mem _ hz))⟩
    have hu : u ∈ f.ker := by
      rw [LinearMap.mem_ker, f_apply]
      change (_, _) = (0, 0)
      dsimp only [u]
      simp only [map_sub, map_add, (H σ z).map_smul, (H σ y).map_smul, hzy, hzz, hyy, hyz,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, a, b, sub_self]
    rw [hker] at hu
    exact hu
  let Z := {a : K // a + σ a = 0}
  let v : Option Z → V K := fun a => a.elim y (fun b => b.val • y + z)
  have hvY (a : Option Z) : H σ y (v a) = a.elim 0 (fun _ => 1) := by
    cases a with
    | none => exact hyy
    | some a => change H σ y (a.val • y + z) = 1
                rw [map_add, (H σ y).map_smul, hyy, smul_zero, zero_add, hyz]
  have hvZ (a : Option Z) : H σ z (v a) = a.elim 1 Subtype.val := by
    cases a with
    | none => exact hzy
    | some a => change H σ z (a.val • y + z) = a.val
                rw [map_add, (H σ z).map_smul, hzy, hzz, add_zero, smul_eq_mul, mul_one]
  have hvW (a : Option Z) : v a ∈ W := by
    cases a with
    | none => exact hy
    | some a => exact W.add_mem (W.smul_mem _ hy) hz
  have hvNorm (a : Option Z) : H σ (v a) (v a) = 0 := by
    cases a with
    | none => exact hyy
    | some a =>
      change H σ (a.val • y + z) (v (some a)) = 0
      rw [map_add, LinearMap.add_apply,
        show H σ (a.val • y) = σ a.val • H σ y from (H σ).map_smulₛₗ _ _,
        LinearMap.smul_apply, hvY, hvZ]
      change σ a.val * 1 + a.val = 0
      rw [mul_one, add_comm]
      exact a.property
  have hXY (u : V K) (hu : u ∈ X) : H σ y u = 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [(H σ y).map_smul, hyx, smul_zero]
  have hXZ (u : V K) (hu : u ∈ X) : H σ z u = 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [(H σ z).map_smul, hzx, smul_zero]
  have hvX (a : Option Z) : v a ∉ X := by
    intro h
    cases a with
    | none => exact one_ne_zero ((hvZ none).symm.trans (hXZ _ h))
    | some a => exact one_ne_zero ((hvY (some a)).symm.trans (hXY _ h))
  let g : Option Z → {l : HL σ // p.val ≤ l.val} := fun a =>
    ⟨⟨X ⊔ K ∙ v a, dimSpan x (v a) hx0 (hvX a),
        isoSpan σ hσ x (v a) hxx (hvNorm a)
          (hvW a _ (Submodule.mem_span_singleton_self x))⟩, hx ▸ le_sup_left⟩
  have hg : Bijective g := by
    constructor
    · intro a b hab
      have h := congrArg (fun l : {l : HL σ // p.val ≤ l.val} => l.val.val) hab
      change X ⊔ K ∙ v a = X ⊔ K ∙ v b at h
      have hv : v a ∈ X ⊔ K ∙ v b := by
        rw [← h]
        exact (show K ∙ v a ≤ X ⊔ K ∙ v a from le_sup_right)
          (Submodule.mem_span_singleton_self (v a))
      obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have eqY := congrArg (H σ y) he
      have eqZ := congrArg (H σ z) he
      simp only [map_add, (H σ y).map_smul, (H σ z).map_smul, hXY _ hu, hXZ _ hu,
        hvY, hvZ, zero_add, smul_eq_mul] at eqY eqZ
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b =>
          simp at eqY eqZ
          simp [eqY] at eqZ
      | some a =>
        cases b with
        | none => simp at eqY
        | some b =>
          simp at eqY eqZ
          simpa [eqY] using (Subtype.ext (show a.val = b.val by simpa [eqY] using eqZ.symm))
    · intro l
      have hlX : X ≤ l.val.val := by rw [← show p.val = X from hx]; exact l.property
      have hneq : ¬ l.val.val ≤ X := by
        intro hle
        have hdim := Submodule.finrank_mono hle
        rw [l.val.property.1, finrank_span_singleton hx0] at hdim
        omega
      obtain ⟨w, hw, hwx⟩ := SetLike.not_le_iff_exists.mp hneq
      have hwW : w ∈ W := fun u hu => l.val.property.2 hw _ (hlX hu)
      let a := H σ z w
      let b := H σ y w
      have haux : a • y + b • z ∈ l.val.val := by
        have hh := l.val.val.sub_mem hw (hlX (hres w hwW))
        change w - (w - (a • y + b • z)) ∈ l.val.val at hh
        simpa only [sub_sub_cancel] using hh
      suffices he : ∃ c : Option Z, v c ∈ l.val.val by
        obtain ⟨c, hc⟩ := he
        refine ⟨c, Subtype.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_le ?_ ?_))⟩
        · exact sup_le hlX ((Submodule.span_singleton_le_iff_mem _ _).mpr hc)
        · rw [l.val.property.1]
          exact (g c).val.property.1.ge
      by_cases hb : b = 0
      · have ha : a ≠ 0 := by
          intro ha
          apply hwx
          simpa only [← show a = H σ z w from rfl, ← show b = H σ y w from rfl,
            ha, hb, zero_smul, add_zero, sub_zero] using hres w hwW
        refine ⟨none, ?_⟩
        change y ∈ l.val.val
        have hh := l.val.val.smul_mem a⁻¹ haux
        rwa [hb, zero_smul, add_zero, inv_smul_smul₀ ha] at hh
      · let c := b⁻¹ * a
        have hc : c • y + z ∈ l.val.val := by
          have hh := l.val.val.smul_mem b⁻¹ haux
          rwa [smul_add, smul_smul, inv_smul_smul₀ hb] at hh
        have hcZ : c + σ c = 0 := by
          have hn := l.val.property.2 hc _ hc
          simp only [map_add, (H σ y).map_smul, (H σ z).map_smul,
            show H σ (c • y) = σ c • H σ y from (H σ).map_smulₛₗ _ _,
            LinearMap.add_apply, LinearMap.smul_apply, hyy, hzz, hyz, hzy,
            smul_eq_mul, mul_one, mul_zero, zero_add, add_zero] at hn
          exact hn
        exact ⟨some ⟨c,hcZ⟩, hc⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg)]
  let : Fintype Z := Fintype.ofFinite Z
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
    cardTraceZero σ hσ hne q hK]

omit [Fintype K] in
private theorem meetUnique (l m : HL σ) (hne : l ≠ m) (p p' : HP σ)
    (hpl : p.val ≤ l.val) (hpm : p.val ≤ m.val)
    (hpl' : p'.val ≤ l.val) (hpm' : p'.val ≤ m.val) : p = p' := by
  have hdim := rankInfLine σ l m hne
  have h1 := Submodule.eq_of_le_of_finrank_le (le_inf hpl hpm) (hdim.trans_eq p.property.1.symm)
  have h2 := Submodule.eq_of_le_of_finrank_le (le_inf hpl' hpm') (hdim.trans_eq p'.property.1.symm)
  exact Subtype.ext (h1.trans h2.symm)

/-- A hyperplane with anisotropic normal meets each totally isotropic plane in one point. -/
private theorem hyperplaneColor (hσ : ∀ a, σ (σ a) = a) (r : K) (hr : r + σ r = 1) :
    ∃ c : HL σ → HP σ, (∀ l, (c l).val ≤ l.val) ∧
      ∀ l m, c l = c m ↔ (c l).val ≤ m.val := by
  let v : V K := Pi.single 0 1 + Pi.single 1 r
  have hv : H σ v v = 1 := by
    rw [H_apply]
    simpa [v] using hr
  have hvl (l : HL σ) : v ∉ l.val := by
    intro hm
    have he := l.property.2 hm _ hm
    rw [hv] at he
    exact one_ne_zero he
  let c : HL σ → HP σ := fun l =>
    ⟨l.val ⊓ LinearMap.ker (H σ v), rankLineInterKer σ hσ v l (hvl l),
      fun _ hy _ hz => l.property.2 hy.1 _ hz.1⟩
  refine ⟨c, fun _ => inf_le_left, fun l m => ⟨fun h => h ▸ inf_le_left, fun h => ?_⟩⟩
  apply Subtype.ext
  exact Submodule.eq_of_le_of_finrank_le (le_inf h inf_le_right)
    ((c m).property.1.le.trans_eq (c l).property.1.symm)
end Geometry
section Graph

open SimpleGraph
open scoped Classical

variable {P L : Type*} [Fintype P] [Fintype L] (I : P → L → Prop)

private def meet (l m : L) : Prop := ∃ p, I p l ∧ I p m

private def lineGraph : SimpleGraph L where
  Adj l m := l ≠ m ∧ meet I l m
  symm.symm _ _ h := ⟨h.1.symm, by obtain ⟨p, hp, hq⟩ := h.2; exact ⟨p, hq, hp⟩⟩
  loopless.irrefl _ h := h.1 rfl

private structure Quadrangle (q : ℕ) : Prop where
  points : ∀ l, Fintype.card {p // I p l} = q ^ 2 + 1
  lines : ∀ p, Fintype.card {l // I p l} = q + 1
  uniquePoint : ∀ {l m}, l ≠ m → ∀ {p p'}, I p l → I p m → I p' l → I p' m → p = p'
  uniqueLine : ∀ {p p'}, p ≠ p' → ∀ {l m}, I p l → I p m → I p' l → I p' m → l = m
  projection : ∀ {p l}, ¬ I p l → ∃! a, I a l ∧ ∃ m, I p m ∧ I a m

variable {I} {q : ℕ}

private theorem uniqueJoiningLine (g : Quadrangle I q) {p : P} {l : L} (hp : ¬ I p l) :
    ∃! m, I p m ∧ meet I m l := by
  obtain ⟨a, ⟨ha, m, hp', ha'⟩, hu⟩ := g.projection hp
  refine ⟨m, ⟨hp', a, ha', ha⟩, ?_⟩
  rintro n ⟨hn, b, hb, hbl⟩
  have he := hu b ⟨hbl, n, hn, hb⟩
  subst b
  exact g.uniqueLine (fun he : p = a => hp (he.symm ▸ ha)) hn hp' hb ha'

/-- A line meeting two intersecting lines contains their intersection point. -/
private theorem triangleThrough (g : Quadrangle I q) {l m n : L} {p : P}
    (hlm : l ≠ m) (hp : I p l) (hp' : I p m)
    (hn : meet I l n) (hn' : meet I m n) : I p n := by
  obtain ⟨a, hal, han⟩ := hn
  obtain ⟨b, hbm, hbn⟩ := hn'
  by_cases ha : I a m
  · have he := g.uniquePoint hlm hal ha hp hp'
    exact he ▸ han
  · obtain ⟨k, _, hu⟩ := uniqueJoiningLine g ha
    have e₁ := hu l ⟨hal, p, hp, hp'⟩
    have e₂ := hu n ⟨han, b, hbn, hbm⟩
    have he : l = n := e₁.trans e₂.symm
    exact he ▸ hp

private theorem cardExcept {J : L → Prop} [DecidablePred J] (x : L) (hx : J x) :
    Fintype.card {l : L // J l ∧ l ≠ x} = Fintype.card {l : L // J l} - 1 := by
  let e : {l : L // J l ∧ l ≠ x} ≃ {l : {l : L // J l} // l ≠ ⟨x,hx⟩} :=
    { toFun := fun l => ⟨⟨l.val, l.property.1⟩, fun h => l.property.2 (congrArg Subtype.val h)⟩
      invFun := fun l => ⟨l.val.val, l.val.property, fun h => l.property (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl]
  simp

private theorem lineGraphRegular (g : Quadrangle I q) :
    (lineGraph I).IsRegularOfDegree ((q ^ 2 + 1) * q) := by
  intro l
  let f : (Σ p : {p // I p l}, {m : L // I p.val m ∧ m ≠ l}) →
      (lineGraph I).neighborSet l :=
    fun a => ⟨a.2.val, a.2.property.2.symm, a.1.val, a.1.property, a.2.property.1⟩
  have hf : Bijective f := by
    constructor
    · rintro ⟨a,m⟩ ⟨b,n⟩ h
      have hmn : m.val = n.val := congrArg Subtype.val h
      have he : a = b := Subtype.ext (g.uniquePoint m.property.2.symm
        a.property m.property.1 b.property (hmn.symm ▸ n.property.1))
      subst b
      have he : m = n := Subtype.ext hmn
      subst n
      rfl
    · rintro ⟨m, hml, p, hp, hpm⟩
      exact ⟨⟨⟨p,hp⟩, ⟨m,hpm,hml.symm⟩⟩, rfl⟩
  rw [← card_neighborSet_eq_degree, ← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_sigma]
  have hcnt (a : {p // I p l}) : Fintype.card {m : L // I a.val m ∧ m ≠ l} = q := by
    rw [cardExcept l a.property, g.lines, Nat.add_sub_cancel]
  simp [hcnt, g.points]

private theorem cardCommonAdj (g : Quadrangle I q) (l m : L)
    (h : (lineGraph I).Adj l m) :
    Fintype.card ((lineGraph I).commonNeighbors l m) = q - 1 := by
  obtain ⟨hne, p, hpl, hpm⟩ := h
  let e : ((lineGraph I).commonNeighbors l m) ≃ {n : L // (I p n ∧ n ≠ l) ∧ n ≠ m} :=
    { toFun := fun n => ⟨n.val, ⟨triangleThrough g hne hpl hpm
        n.property.1.2 n.property.2.2, n.property.1.1.symm⟩, n.property.2.1.symm⟩
      invFun := fun n => ⟨n.val, ⟨n.property.1.2.symm, p, hpl, n.property.1.1⟩,
        n.property.2.symm, p, hpm, n.property.1.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  calc
    _ = Fintype.card {n // I p n ∧ n ≠ l} - 1 :=
      cardExcept (J := fun n => I p n ∧ n ≠ l) m ⟨hpm,hne.symm⟩
    _ = q - 1 := by rw [cardExcept l hpl, g.lines, Nat.add_sub_cancel]

private theorem cardCommonNonadj (g : Quadrangle I q) (l m : L)
    (hne : l ≠ m) (h : ¬ (lineGraph I).Adj l m) :
    Fintype.card ((lineGraph I).commonNeighbors l m) = q ^ 2 + 1 := by
  have hd : ¬ meet I l m := fun hm => h ⟨hne, hm⟩
  have hp (p : {p // I p l}) : ¬ I p.val m := fun hm => hd ⟨p.val, p.property, hm⟩
  let f (p : {p // I p l}) := Classical.choose (uniqueJoiningLine g (hp p))
  have hf (p : {p // I p l}) : (I p.val (f p) ∧ meet I (f p) m) ∧
      ∀ n, (I p.val n ∧ meet I n m) → n = f p :=
    Classical.choose_spec (uniqueJoiningLine g (hp p))
  let F (p : {p // I p l}) : (lineGraph I).commonNeighbors l m :=
    ⟨f p, ⟨fun h => hd (h ▸ (hf p).1.2), p.val, p.property, (hf p).1.1⟩,
     ⟨fun h => hp p (h.symm ▸ (hf p).1.1), by
       obtain ⟨a, ha, ha'⟩ := (hf p).1.2; exact ⟨a, ha', ha⟩⟩⟩
  have hF : Bijective F := by
    constructor
    · intro a b hab
      have he : f a = f b := congrArg Subtype.val hab
      apply Subtype.ext
      exact g.uniquePoint (F a).property.1.1 a.property (hf a).1.1
        b.property (show I b.val (f a) from he.symm ▸ (hf b).1.1)
    · intro n
      obtain ⟨a, ha, han⟩ := n.property.1.2
      refine ⟨⟨a,ha⟩, Subtype.ext ((hf ⟨a,ha⟩).2 n.val ⟨han, ?_⟩).symm⟩
      obtain ⟨b, hbm, hbn⟩ := n.property.2.2
      exact ⟨b, hbn, hbm⟩
  rw [← Fintype.card_congr (Equiv.ofBijective F hF), g.points]

private theorem lineGraphSRG [Nonempty L] (g : Quadrangle I q) (hq : 1 < q) :
    (lineGraph I).IsSRGWith ((q ^ 3 + 1) * (q + 1)) ((q ^ 2 + 1) * q) (q - 1) (q ^ 2 + 1) := by
  let n := Fintype.card L
  let k := (q ^ 2 + 1) * q
  have hg : (lineGraph I).IsSRGWith n k (q - 1) (q ^ 2 + 1) :=
    ⟨rfl, lineGraphRegular g, cardCommonAdj g, fun _ _ h => cardCommonNonadj g _ _ h⟩
  have he := hg.param_eq (lineGraph I) (show 0 < n from Fintype.card_pos)
  have hk : k - (q - 1) - 1 = q ^ 3 := by
    have h : q ^ 3 + q = k := by dsimp [k]; ring
    omega
  rw [hk] at he
  have hmul : k * q ^ 3 = q ^ 4 * (q ^ 2 + 1) := by dsimp [k]; ring
  rw [hmul] at he
  have hne := Nat.eq_of_mul_eq_mul_right (show 0 < q ^ 2 + 1 by omega) he
  have hl := Classical.choice (inferInstance : Nonempty L)
  have hlt : k < n := by
    rw [← hg.regular hl]
    exact (lineGraph I).degree_lt_card_verts hl
  have hn : n = (q ^ 3 + 1) * (q + 1) := by
    have hs : (q ^ 3 + 1) * (q + 1) = q ^ 4 + k + 1 := by dsimp [k]; ring
    omega
  exact hn ▸ hg

private theorem colorLineGraph [Nonempty L] (g : Quadrangle I q) (hq : 1 < q)
    (c : L → P) (hc : ∀ l, I (c l) l) (hc' : ∀ l m, c l = c m ↔ I (c l) m) :
    (lineGraph I)ᶜ.chromaticNumber = ((q ^ 3 + 1 : ℕ) : ℕ∞) := by
  have hn := (lineGraphSRG g hq).card
  let C := Set.range c
  let cd (l : L) : C := ⟨c l, ⟨l,rfl⟩⟩
  let e : (lineGraph I)ᶜ.Coloring C := Coloring.mk cd (by
    intro l m h he
    exact h.2 ⟨h.1, c l, hc l, (hc' l m).mp (congrArg Subtype.val he)⟩)
  have hcard : Fintype.card C = q ^ 3 + 1 := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv cd)
    rw [Fintype.card_sigma, hn] at h
    have hf (a : C) : Fintype.card {l // cd l = a} = q + 1 := by
      obtain ⟨l, hl⟩ := a.property
      rw [← g.lines a.val]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun m => by
        rw [Subtype.ext_iff]
        change c m = a.val ↔ I a.val m
        rw [← hl, eq_comm]
        exact hc' l m))
    simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h
  apply le_antisymm
  · simpa [hcard] using e.colorable.chromaticNumber_le
  let k := (lineGraph I)ᶜ.chromaticNumber.toNat
  have hk : (k : ℕ∞) = (lineGraph I)ᶜ.chromaticNumber :=
    ENat.natCast_toNat ((lineGraph I)ᶜ.chromaticNumber_ne_top_iff_exists.mpr ⟨_, e.colorable⟩)
  rw [← hk]
  norm_cast
  obtain ⟨col⟩ := (lineGraph I)ᶜ.colorable_chromaticNumber_of_fintype
  change (lineGraph I)ᶜ.Coloring (Fin k) at col
  have hclass (i : Fin k) : Fintype.card {l // col l = i} ≤ q + 1 := by
    let S := {l // col l = i}
    by_cases h : Subsingleton S
    · exact Fintype.card_le_one_iff_subsingleton.mpr h |>.trans (by omega)
    obtain ⟨⟨l,hl⟩, ⟨m,hm⟩, hne⟩ := (not_subsingleton_iff_nontrivial.mp h).exists_pair_ne
    have hlm : l ≠ m := fun he => hne (Subtype.ext he)
    have hmeet (a b : L) (ha : col a = i) (hb : col b = i) (hne : a ≠ b) : meet I a b := by
      by_contra ht
      exact (col.valid (show (lineGraph I)ᶜ.Adj a b from ⟨hne, fun h => ht h.2⟩)) (ha.trans hb.symm)
    obtain ⟨p, hpl, hpm⟩ := hmeet l m hl hm hlm
    have hp (a : S) : I p a.val := by
      by_cases hal : a.val = l
      · exact hal.symm ▸ hpl
      by_cases ham : a.val = m
      · exact ham.symm ▸ hpm
      exact triangleThrough g hlm hpl hpm
        (hmeet l a.val hl a.property (Ne.symm hal)) (hmeet m a.val hm a.property (Ne.symm ham))
    rw [← g.lines p]
    exact Fintype.card_le_of_injective (fun a : S => (⟨a.val,hp a⟩ : {l // I p l}))
      (fun a b he => Subtype.ext (congrArg (fun z : {l // I p l} => z.val) he))
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun l => col l))
  rw [Fintype.card_sigma, hn] at hsum
  have hle : (q ^ 3 + 1) * (q + 1) ≤ k * (q + 1) := by
    rw [← hsum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => q + 1) (fun i _ => hclass i)
  exact Nat.le_of_mul_le_mul_right hle (by omega)

end Graph
section EuclideanRealization

open Matrix SimpleGraph
open scoped Classical RealInnerProductSpace
open OMA.S_mo_184908

private theorem projectorVectors {L : Type*} [Fintype L] (E : Matrix L L ℝ)
    (hE : E * E = E) (hs : E.transpose = E) (d : ℕ) (ht : E.trace = d) :
    ∃ x : L → Point d, ∀ i j, ⟪x i, x j⟫ = E i j := by
  let T := E.toLin'
  have hT : IsIdempotentElem T := by
    change T * T = T
    exact (map_mul Matrix.toLinAlgEquiv' E E).symm.trans (congrArg Matrix.toLinAlgEquiv' hE)
  have hdim : finrank ℝ T.range = d := by
    have hh := (LinearMap.IsIdempotentElem.isProj_range T hT).trace
    rw [show LinearMap.trace ℝ (L → ℝ) T = E.trace from Matrix.trace_toLin'_eq E, ht] at hh
    exact_mod_cast hh.symm
  let e := (WithLp.linearEquiv 2 ℝ (L → ℝ)).symm
  let W := T.range.map e.toLinearMap
  have hw : finrank ℝ W = d := (LinearEquiv.finrank_map_eq e _).trans hdim
  let y (i : L) : W := ⟨e (T (Pi.single i 1)), Submodule.mem_map_of_mem ⟨_,rfl⟩⟩
  let b := (stdOrthonormalBasis ℝ W).repr
  let f := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hw)
  refine ⟨fun i => f (b (y i)), fun i j => ?_⟩
  rw [f.inner_map_map, b.inner_map_map]
  change ⟪(y i).val, (y j).val⟫ = E i j
  rw [PiLp.inner_apply]
  have hcol (i k : L) : (y i).val k = E k i := by
    change (E *ᵥ Pi.single i 1) k = E k i
    rw [Matrix.mulVec_single_one]
    rfl
  simp only [hcol, RCLike.inner_apply, conj_trivial]
  have hsym (i k : L) : E k i = E i k := congrFun (congrFun hs i) k
  rw [show (∑ k, E k j * E k i) = (E * E) i j by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hsym i k, mul_comm], hE]

/-- The columns of the projection onto the negative nonconstant eigenspace give the
two-distance realization used in Chen's construction. -/
private theorem euclideanLineGraph {L : Type*} [Fintype L] (G : SimpleGraph L)
    (q : ℕ) (hq : 1 < q)
    (hg : G.IsSRGWith ((q ^ 3 + 1) * (q + 1)) ((q ^ 2 + 1) * q) (q - 1) (q ^ 2 + 1)) :
    ∃ x : L → Point (q ^ 3 - q ^ 2 + q), ∀ i j, i ≠ j →
      1 ≤ dist (x i) (x j) ∧ (dist (x i) (x j) = 1 ↔ ¬G.Adj i j) := by
  let r : ℝ := q
  have hr : 1 < r := by dsimp [r]; exact_mod_cast hq
  let A := G.adjMatrix ℝ
  let J : Matrix L L ℝ := Matrix.of 1
  let k : ℝ := (r ^ 2 + 1) * r
  let n : ℝ := (r ^ 3 + 1) * (r + 1)
  have hAs : A.transpose = A := G.transpose_adjMatrix
  have hJs : J.transpose = J := by ext; rfl
  have hcomp : Gᶜ.adjMatrix ℝ = J - 1 - A := by
    have h := G.one_add_adjMatrix_add_compl_adjMatrix_eq_of_one (α := ℝ)
    rw [G.compl_adjMatrix_eq_adjMatrix_compl (α := ℝ)] at h
    change 1 + A + Gᶜ.adjMatrix ℝ = J at h
    rw [← h]
    abel
  have hA2 : A * A = (k - (r ^ 2 + 1)) • (1 : Matrix L L ℝ) +
      ((r - 1) - (r ^ 2 + 1)) • A + (r ^ 2 + 1) • J := by
    have ha := SimpleGraph.IsSRGWith.matrix_eq (α := ℝ) hg
    rw [pow_two, hcomp, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub hq.le] at ha
    rw [show A * A = k • (1 : Matrix L L ℝ) + (r - 1) • A +
        (r ^ 2 + 1) • (J - 1 - A) by
      simpa only [k, r, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using ha]
    module
  have hAJ : A * J = k • J := by
    ext i j
    have hh := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ))
      (v := i) hg.regular
    simpa [k, r, Matrix.mul_apply, A, J, Matrix.mulVec, dotProduct] using hh
  have hJA : J * A = k • J := by
    have hh := congrArg Matrix.transpose hAJ
    rwa [Matrix.transpose_mul, Matrix.transpose_smul, hAs, hJs] at hh
  have hJJ : J * J = n • J := by
    ext i j
    simp [J, Matrix.mul_apply, hg.card, n, r]
  let M := (r ^ 2 - 1) • (1 : Matrix L L ℝ) - (r + 1) • A + J
  let D := r * (r + 1) ^ 2
  have hD : 0 < D := by positivity
  have hM : M * M = D • M := by
    simp only [M, add_mul, sub_mul, mul_add, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hA2, hAJ, hJA, hJJ, smul_add, smul_sub, smul_smul, k, n, D]
    module
  let E := D⁻¹ • M
  have hE : E * E = E := by
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul]
    rw [inv_mul_cancel₀ hD.ne', mul_one]
  have hEs : E.transpose = E := by
    simp [E, M, hAs, hJs]
  have hMdiag (i : L) : M i i = r ^ 2 := by
    simp [M, A, J, SimpleGraph.adjMatrix_apply]
  have hMoff (i j : L) (hne : i ≠ j) :
      M i j = if G.Adj i j then -r else 1 := by
    by_cases h : G.Adj i j <;> simp [M, A, J, SimpleGraph.adjMatrix_apply, hne, h]
  let d := q ^ 3 - q ^ 2 + q
  have hd : (d : ℝ) = r ^ 3 - r ^ 2 + r := by
    have hq23 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    simp [d, r, Nat.cast_sub hq23]
  have ht : E.trace = (d : ℝ) := by
    have hn : (Fintype.card L : ℝ) = n := by simp [hg.card, n, r]
    simp only [Matrix.trace, Matrix.diag, E, Matrix.smul_apply, smul_eq_mul, hMdiag,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, hd, n, D]
    have h0 : r ≠ 0 := by linarith
    have h1 : r + 1 ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨v,hv⟩ := projectorVectors E hE hEs d ht
  let s := 2 * (r ^ 2 - 1) / D
  have hpos : 0 < s := by
    have hp : 1 < r ^ 2 := by nlinarith
    exact div_pos (by linarith) hD
  let x (i : L) := (Real.sqrt s)⁻¹ • v i
  refine ⟨x, fun i j hne => ?_⟩
  have hsqrt : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hpos.le
  have hdist : dist (x i) (x j) ^ 2 =
      (2 * (r ^ 2 - (if G.Adj i j then -r else 1)) / D) / s := by
    rw [dist_eq_norm]
    change ‖(Real.sqrt s)⁻¹ • v i - (Real.sqrt s)⁻¹ • v j‖ ^ 2 = _
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hsqrt,
      norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hv, hv, hv]
    simp only [E, Matrix.smul_apply, smul_eq_mul, hMdiag, hMoff i j hne, div_eq_mul_inv]
    ring
  have hnon := dist_nonneg (x := x i) (y := x j)
  by_cases hadj : G.Adj i j
  · rw [if_pos hadj] at hdist
    have hbig : 1 < (2 * (r ^ 2 - -r) / D) / s := by
      apply (lt_div_iff₀ hpos).mpr
      simp only [one_mul, s]
      apply (div_lt_div_iff_of_pos_right hD).mpr
      linarith
    have hgt : 1 < dist (x i) (x j) := by nlinarith
    exact ⟨hgt.le, by simp [hadj, hgt.ne']⟩
  · rw [if_neg hadj, show 2 * (r ^ 2 - 1) / D = s from rfl, div_self hpos.ne'] at hdist
    have he : dist (x i) (x j) = 1 := by nlinarith
    simp [he, hadj]

end EuclideanRealization
open OMA.S_mo_184908
open scoped Classical

private theorem packing (q : ℕ) (hq : IsPrimePow q) :
    ∃ x : Fin ((q ^ 3 + 1) * (q + 1)) → Point (q ^ 3 - q ^ 2 + q),
      Separated x ∧ (contactGraph x).chromaticNumber = ((q ^ 3 + 1 : ℕ) : ℕ∞) := by
  obtain ⟨K, hfield, hfinite, σ, hK, hσ, hne⟩ := fieldExtension q hq
  let : Field K := hfield
  let : Fintype K := hfinite
  obtain ⟨r, hr⟩ := traceOne σ hσ hne
  let : Finite (Submodule K (V K)) := Finite.of_injective
    (fun W : Submodule K (V K) => (W : Set (V K))) SetLike.coe_injective
  let : Fintype (HP σ) := by unfold HP; exact Fintype.ofFinite _
  let : Fintype (HL σ) := by unfold HL; exact Fintype.ofFinite _
  let : Nonempty (HL σ) := nonemptyHL σ hσ
  let I (p : HP σ) (l : HL σ) := p.val ≤ l.val
  have g : Quadrangle I q := by
    constructor
    · intro l
      rw [← Nat.card_eq_fintype_card]
      exact cardPointsOnLine σ q hK hq.one_lt l
    · intro p
      rw [← Nat.card_eq_fintype_card]
      exact cardLinesOnPoint σ hσ r hr q hK hne p
    · intro l m h p p'
      exact meetUnique σ l m h p p'
    · intro p p' h l m hpl hpm hql hqm
      by_contra hn
      exact h (meetUnique σ l m hn p p' hpl hpm hql hqm)
    · intro p l h
      exact orthIsoRankOne σ hσ p l h
  obtain ⟨c, hc, hc'⟩ := hyperplaneColor σ hσ r hr
  have hχ := colorLineGraph g hq.one_lt c hc hc'
  have hg := lineGraphSRG g hq.one_lt
  obtain ⟨y, hy⟩ := euclideanLineGraph (lineGraph I) q hq.one_lt hg
  let e := (Fintype.equivFin (HL σ)).trans (finCongr hg.card)
  let x := fun i => y (e.symm i)
  have hd (i j : Fin ((q ^ 3 + 1) * (q + 1))) (h : i ≠ j) :=
    hy (e.symm i) (e.symm j) (fun he => h (e.symm.injective he))
  refine ⟨x, fun i j h => (hd i j h).1, ?_⟩
  let iso : (contactGraph x) ≃g (lineGraph I)ᶜ := by
    refine ⟨e.symm, ?_⟩
    intro i j
    change (e.symm i ≠ e.symm j ∧ ¬(lineGraph I).Adj (e.symm i) (e.symm j)) ↔
      (i ≠ j ∧ dist (x i) (x j) = 1)
    constructor
    · intro h
      have hn : i ≠ j := fun he => h.1 (congrArg e.symm he)
      exact ⟨hn, (hd i j hn).2.mpr h.2⟩
    · intro h
      exact ⟨fun he => h.1 (e.symm.injective he), (hd i j h.1).2.mp h.2⟩
  exact (le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom iso.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom iso.symm.toHom)).trans hχ

end
end OMA.Mo184908

theorem OMA.solution : type_of% @OMA.S_mo_184908.main :=
  ⟨OMA.Mo184908.colorUpper, OMA.Mo184908.packing⟩
