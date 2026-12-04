import OMAStatements.S_mo_143611

/-!
# Proof: Expected sizes of layers in a random order of dimension d

We prove all four parts of the theorem on random `d`-dimensional orders formed by
intersecting `d` independent uniformly random linear orders on `Fin n`:

1. For `0 < d`, `0 < k`, `layerMean d (n + 1) k` equals `(n + 1)` times the integral over the
   unit cube `[0, 1]^d` of the binomial mixture `∑ m, C(n, m) q^m (1 - q)^(n - m) heightMass d m (k - 1)`,
   where `q = ∏ a, x a`. We prove this by symmetry of the tagged point `0`, fiber uniformity of
   the relative order on the set `S` of elements below `0`, exact product probability for a fixed
   subset `T` to lie below `0`, inclusion-exclusion over `S`, and monomial integration on `[0, 1]^d`.
2. In dimension `d = 2`, a beta-integral and binomial telescoping identity evaluate the cube
   integrals explicitly to harmonic sums, giving the recurrence
   `layerMean 2 n k = ∑ j < n, (∑ m ≤ j, heightMass 2 m (k - 1)) / (j + 1)`.
3. A patience-sorting coloring argument gives `heightMass 2 m h ≤ (h^2)^m / m!`, yielding
   summability of `heightMass 2 m (k - 1)` and, by weighted Cesàro summation against
   `H_n / log n → 1`, the asymptotic `layerMean 2 n k / log n → layerConstant k`.
4. Evaluating `heightMass 2 m 0` and `heightMass 2 m 1` (where height-`1` pairs are precisely
   `(π₀, Fin.revPerm * π₀)`) gives `layerConstant 1 = 1` and `layerConstant 2 = exp 1 - 1`.
-/

namespace Mo143611Proof

open Filter MeasureTheory OMA.S_mo_143611 Classical
open scoped BigOperators Topology

/-! ### Section 1: Chains, depths, and basic combinatorics -/

private lemma card_orders (d n : ℕ) :
    Fintype.card (Orders d n) = (n.factorial) ^ d := by
  simp [Orders, Fintype.card_perm, Fintype.card_fin]

private lemma card_orders_pos (d n : ℕ) : 0 < Fintype.card (Orders d n) := by
  rw [card_orders]
  exact pow_pos (Nat.factorial_pos n) d

private lemma precedes_irrefl {d n : ℕ} (p : Orders d n) (i : Fin n) :
    ¬ Precedes p i i :=
  fun h => h.1 rfl

private lemma precedes_trans {d n : ℕ} (hd : 0 < d) {p : Orders d n} {i j k : Fin n}
    (hij : Precedes p i j) (hjk : Precedes p j k) : Precedes p i k := by
  refine ⟨fun hik => ?_, fun a => lt_trans (hij.2 a) (hjk.2 a)⟩
  subst hik
  have ha := hij.2 ⟨0, hd⟩
  have hb := hjk.2 ⟨0, hd⟩
  exact lt_asymm ha hb

private lemma isChain_empty {d n : ℕ} (p : Orders d n) :
    ∀ i ∈ (∅ : Finset (Fin n)), ∀ j ∈ (∅ : Finset (Fin n)),
      i ≠ j → Precedes p i j ∨ Precedes p j i := by
  intro i hi
  simp at hi

private lemma chainLength_empty {d n : ℕ} (p : Orders d n) :
    chainLength p ∅ = 0 := by
  unfold chainLength
  simp

private lemma le_chainLength_of_isChain {d n : ℕ} (p : Orders d n) {S T : Finset (Fin n)}
    (hTS : T ⊆ S) (hT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Precedes p i j ∨ Precedes p j i) :
    T.card ≤ chainLength p S := by
  classical
  unfold chainLength
  refine Finset.le_sup (f := Finset.card) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTS, hT⟩

private lemma exists_max_chain {d n : ℕ} (p : Orders d n) (S : Finset (Fin n)) :
    ∃ T ∈ S.powerset.filter (fun T =>
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Precedes p i j ∨ Precedes p j i),
      T.card = chainLength p S := by
  classical
  let F := S.powerset.filter fun T =>
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Precedes p i j ∨ Precedes p j i
  have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    isChain_empty p⟩⟩
  obtain ⟨T, hTF, hTsup⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  exact ⟨T, hTF, by simpa [chainLength, F] using hTsup.symm⟩

private lemma one_le_chainLength_of_nonempty {d n : ℕ} (p : Orders d n) {S : Finset (Fin n)}
    (hS : S.Nonempty) : 1 ≤ chainLength p S := by
  rcases hS with ⟨i, hi⟩
  have h1 : ({i} : Finset (Fin n)).card ≤ chainLength p S := by
    refine le_chainLength_of_isChain p (Finset.singleton_subset_iff.mpr hi) ?_
    intro x hx y hy hne
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  simpa using h1

private lemma depth_pos {d n : ℕ} (p : Orders d n) (i : Fin n) : 1 ≤ depth p i := by
  unfold depth
  omega

private lemma depth_lt_of_precedes {d n : ℕ} (hd : 0 < d) {p : Orders d n} {i j : Fin n}
    (h : Precedes p i j) : depth p i < depth p j := by
  classical
  let Si := Finset.univ.filter fun x => Precedes p x i
  let Sj := Finset.univ.filter fun x => Precedes p x j
  obtain ⟨T, hTF, hTcard⟩ := exists_max_chain p Si
  rw [Finset.mem_filter, Finset.mem_powerset] at hTF
  have hiT : i ∉ T := fun hi => precedes_irrefl p i (Finset.mem_filter.mp (hTF.1 hi)).2
  have hsub : insert i T ⊆ Sj := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxT
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        precedes_trans hd (Finset.mem_filter.mp (hTF.1 hxT)).2 h⟩
  have hchain : ∀ a ∈ insert i T, ∀ b ∈ insert i T, a ≠ b → Precedes p a b ∨ Precedes p b a := by
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | haT <;> rcases hb with rfl | hbT
    · exact absurd rfl hab
    · exact Or.inr (Finset.mem_filter.mp (hTF.1 hbT)).2
    · exact Or.inl (Finset.mem_filter.mp (hTF.1 haT)).2
    · exact hTF.2 a haT b hbT hab
  have hle := le_chainLength_of_isChain p hsub hchain
  rw [Finset.card_insert_of_notMem hiT, hTcard] at hle
  unfold depth
  change chainLength p Si + 1 < chainLength p Sj + 1
  omega

private lemma depth_le_chainLength_univ {d n : ℕ} (p : Orders d n) (i : Fin n) :
    depth p i ≤ chainLength p Finset.univ := by
  classical
  let Si := Finset.univ.filter fun x => Precedes p x i
  obtain ⟨T, hTF, hTcard⟩ := exists_max_chain p Si
  rw [Finset.mem_filter, Finset.mem_powerset] at hTF
  have hiT : i ∉ T := fun hi => precedes_irrefl p i (Finset.mem_filter.mp (hTF.1 hi)).2
  have hchain : ∀ a ∈ insert i T, ∀ b ∈ insert i T, a ≠ b → Precedes p a b ∨ Precedes p b a := by
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | haT <;> rcases hb with rfl | hbT
    · exact absurd rfl hab
    · exact Or.inr (Finset.mem_filter.mp (hTF.1 hbT)).2
    · exact Or.inl (Finset.mem_filter.mp (hTF.1 haT)).2
    · exact hTF.2 a haT b hbT hab
  have hle := le_chainLength_of_isChain p (Finset.subset_univ _) hchain
  rw [Finset.card_insert_of_notMem hiT, hTcard] at hle
  unfold depth
  change chainLength p Si + 1 ≤ chainLength p Finset.univ
  omega

private lemma perm_eq_of_lt_iff {m : ℕ} {α β : Equiv.Perm (Fin m)}
    (h : ∀ i j : Fin m, α i < α j ↔ β i < β j) : α = β := by
  ext i
  have h1 : (Finset.univ.filter fun j : Fin m => α j < α i).card = (α i).val := by
    have hbij : (Finset.univ.filter fun j : Fin m => α j < α i).card =
        (Finset.univ.filter fun y : Fin m => y < α i).card := by
      refine Finset.card_bij (fun j _ => α j) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ heq
        exact α.injective heq
      · intro y hy
        refine ⟨α.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, α.apply_symm_apply y⟩
        rw [α.apply_symm_apply]
        exact (Finset.mem_filter.mp hy).2
    rw [hbij]
    have hlt : Finset.univ.filter (fun y : Fin m => y < α i) = Finset.Iio (α i) := by
      ext y; simp
    rw [hlt, Fin.card_Iio]
  have h2 : (Finset.univ.filter fun j : Fin m => β j < β i).card = (β i).val := by
    have hbij : (Finset.univ.filter fun j : Fin m => β j < β i).card =
        (Finset.univ.filter fun y : Fin m => y < β i).card := by
      refine Finset.card_bij (fun j _ => β j) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ heq
        exact β.injective heq
      · intro y hy
        refine ⟨β.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, β.apply_symm_apply y⟩
        rw [β.apply_symm_apply]
        exact (Finset.mem_filter.mp hy).2
    rw [hbij]
    have hlt : Finset.univ.filter (fun y : Fin m => y < β i) = Finset.Iio (β i) := by
      ext y; simp
    rw [hlt, Fin.card_Iio]
  have heq_f : (Finset.univ.filter fun j : Fin m => α j < α i) =
      Finset.univ.filter fun j : Fin m => β j < β i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h j i
  rw [heq_f, h2] at h1
  exact h1.symm

/-! ### Section 2: Part 1 — Exact cube-integral formula for `layerMean` -/

private lemma chainLength_equiv {d n m : ℕ} {p : Orders d n} {q : Orders d m}
    (e : Fin m ≃ Fin n) (hpq : ∀ i j : Fin m, Precedes q i j ↔ Precedes p (e i) (e j))
    (S : Finset (Fin m)) :
    chainLength q S = chainLength p (S.image e) := by
  classical
  have hle1 : chainLength q S ≤ chainLength p (S.image e) := by
    obtain ⟨T, hTF, hTcard⟩ := exists_max_chain q S
    rw [Finset.mem_filter, Finset.mem_powerset] at hTF
    have himg : T.image e ⊆ S.image e := Finset.image_subset_image hTF.1
    have hch : ∀ a ∈ T.image e, ∀ b ∈ T.image e, a ≠ b → Precedes p a b ∨ Precedes p b a := by
      intro a ha b hb hab
      rw [Finset.mem_image] at ha hb
      rcases ha with ⟨i, hiT, rfl⟩
      rcases hb with ⟨j, hjT, rfl⟩
      have hij : i ≠ j := fun heq => hab (congrArg e heq)
      rcases hTF.2 i hiT j hjT hij with h1 | h2
      · exact Or.inl ((hpq i j).mp h1)
      · exact Or.inr ((hpq j i).mp h2)
    have hle := le_chainLength_of_isChain p himg hch
    rw [Finset.card_image_of_injective _ e.injective, hTcard] at hle
    exact hle
  have hle2 : chainLength p (S.image e) ≤ chainLength q S := by
    obtain ⟨T, hTF, hTcard⟩ := exists_max_chain p (S.image e)
    rw [Finset.mem_filter, Finset.mem_powerset] at hTF
    have himg : T.image e.symm ⊆ S := by
      intro i hi
      rw [Finset.mem_image] at hi
      rcases hi with ⟨a, haT, rfl⟩
      rcases Finset.mem_image.mp (hTF.1 haT) with ⟨j, hjS, hja⟩
      rw [← hja, e.symm_apply_apply]
      exact hjS
    have hch : ∀ i ∈ T.image e.symm, ∀ j ∈ T.image e.symm,
        i ≠ j → Precedes q i j ∨ Precedes q j i := by
      intro i hi j hj hij
      rw [Finset.mem_image] at hi hj
      rcases hi with ⟨a, haT, rfl⟩
      rcases hj with ⟨b, hbT, rfl⟩
      have hab : a ≠ b := fun heq => hij (congrArg e.symm heq)
      rcases hTF.2 a haT b hbT hab with h1 | h2
      · refine Or.inl ((hpq (e.symm a) (e.symm b)).mpr ?_)
        simpa using h1
      · refine Or.inr ((hpq (e.symm b) (e.symm a)).mpr ?_)
        simpa using h2
    have hle := le_chainLength_of_isChain q himg hch
    rw [Finset.card_image_of_injective _ e.symm.injective, hTcard] at hle
    exact hle
  exact le_antisymm hle1 hle2

private lemma layerMean_eq_mul_zero (d n k : ℕ) :
    layerMean d (n + 1) k =
      ((n + 1 : ℕ) : ℝ) *
        ((Finset.univ.filter fun p : Orders d (n + 1) => depth p 0 = k).card : ℝ) /
        (Fintype.card (Orders d (n + 1)) : ℝ) := by
  classical
  unfold layerMean
  have hsum_swap : ∑ p : Orders d (n + 1),
      ((Finset.univ.filter fun i : Fin (n + 1) => depth p i = k).card : ℝ) =
      ∑ i : Fin (n + 1),
        ((Finset.univ.filter fun p : Orders d (n + 1) => depth p i = k).card : ℝ) := by
    have h1 : ∀ p : Orders d (n + 1),
        ((Finset.univ.filter fun i : Fin (n + 1) => depth p i = k).card : ℝ) =
          ∑ i : Fin (n + 1), if depth p i = k then (1 : ℝ) else 0 := fun p => by
      rw [Finset.card_filter]; simp
    have h2 : ∀ i : Fin (n + 1),
        ((Finset.univ.filter fun p : Orders d (n + 1) => depth p i = k).card : ℝ) =
          ∑ p : Orders d (n + 1), if depth p i = k then (1 : ℝ) else 0 := fun i => by
      rw [Finset.card_filter]; simp
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hconst : ∀ i : Fin (n + 1),
      (Finset.univ.filter fun p : Orders d (n + 1) => depth p i = k).card =
        (Finset.univ.filter fun p : Orders d (n + 1) => depth p 0 = k).card := by
    intro i
    let sw := Equiv.swap (0 : Fin (n + 1)) i
    refine Finset.card_bij (fun p _ a => p a * sw) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      let p' : Orders d (n + 1) := fun a => p a * sw
      have hpq : ∀ x y : Fin (n + 1), Precedes p' x y ↔ Precedes p (sw x) (sw y) := by
        intro x y
        constructor
        · intro ⟨hne, hlt⟩
          exact ⟨fun h => hne (sw.injective h), fun a => by simpa [p'] using hlt a⟩
        · intro ⟨hne, hlt⟩
          exact ⟨fun h => hne (congrArg sw h), fun a => by simpa [p'] using hlt a⟩
      have himg : (Finset.univ.filter fun j => Precedes p' j 0).image sw =
          Finset.univ.filter fun j => Precedes p j i := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [hpq] at hx
          simpa [sw] using hx
        · intro hy
          refine ⟨sw y, ?_, sw.symm_apply_apply y⟩
          rw [hpq]
          simpa [sw] using hy
      have hdepth : depth p' 0 = depth p i := by
        unfold depth
        rw [chainLength_equiv sw hpq, himg]
      rw [hdepth]
      exact hp
    · intro p₁ _ p₂ _ heq
      funext a
      have ha : p₁ a * sw = p₂ a * sw := congrFun heq a
      exact mul_right_cancel ha
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨fun a => q a * sw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · let q' : Orders d (n + 1) := fun a => q a * sw
        have hpq : ∀ x y : Fin (n + 1), Precedes q x y ↔ Precedes q' (sw x) (sw y) := by
          intro x y
          constructor
          · intro ⟨hne, hlt⟩
            refine ⟨fun h => hne (sw.injective h), fun a => ?_⟩
            simpa [q', sw] using hlt a
          · intro ⟨hne, hlt⟩
            refine ⟨fun h => hne (congrArg sw h), fun a => ?_⟩
            simpa [q', sw] using hlt a
        have himg : (Finset.univ.filter fun j => Precedes q j 0).image sw =
            Finset.univ.filter fun j => Precedes q' j i := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [hpq] at hx
            simpa [sw] using hx
          · intro hy
            refine ⟨sw y, ?_, sw.symm_apply_apply y⟩
            rw [hpq]
            simpa [sw] using hy
        have hdepth : depth q 0 = depth q' i := by
          unfold depth
          rw [chainLength_equiv sw hpq, himg]
        rw [← hdepth]
        exact hq
      · funext a
        simp [mul_assoc, sw]
  rw [hsum_swap]
  simp_rw [hconst]
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

private noncomputable def below0 {d n : ℕ} (p : Orders d (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j => Precedes p j 0

private lemma below0_subset_erase {d n : ℕ} (p : Orders d (n + 1)) :
    below0 p ⊆ Finset.univ.erase 0 := by
  intro j hj
  rw [below0, Finset.mem_filter] at hj
  exact Finset.mem_erase.mpr ⟨hj.2.1, Finset.mem_univ j⟩

private noncomputable def extendPerm {n m : ℕ} (S : Finset (Fin (n + 1))) (e : Fin m ≃ S)
    (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (n + 1)) where
  toFun x := if hx : x ∈ S then (e (τ (e.symm ⟨x, hx⟩))).1 else x
  invFun x := if hx : x ∈ S then (e (τ.symm (e.symm ⟨x, hx⟩))).1 else x
  left_inv x := by
    by_cases hx : x ∈ S
    · simp only [dif_pos hx, (e _).2, dif_pos, Subtype.coe_eta, e.symm_apply_apply,
        τ.symm_apply_apply, e.apply_symm_apply]
    · simp only [dif_neg hx]
  right_inv x := by
    by_cases hx : x ∈ S
    · simp only [dif_pos hx, (e _).2, dif_pos, Subtype.coe_eta, e.symm_apply_apply,
        τ.apply_symm_apply, e.apply_symm_apply]
    · simp only [dif_neg hx]

private lemma extendPerm_mem {n m : ℕ} {S : Finset (Fin (n + 1))} (e : Fin m ≃ S)
    (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    extendPerm S e τ (e i).1 = (e (τ i)).1 := by
  classical
  simp only [extendPerm, Equiv.coe_fn_mk, dif_pos (e i).2, Subtype.coe_eta, e.symm_apply_apply]

private lemma extendPerm_notMem {n m : ℕ} {S : Finset (Fin (n + 1))} (e : Fin m ≃ S)
    (τ : Equiv.Perm (Fin m)) {x : Fin (n + 1)} (hx : x ∉ S) :
    extendPerm S e τ x = x := by
  classical
  simp only [extendPerm, Equiv.coe_fn_mk, dif_neg hx]

private noncomputable def restrictPerm1 {n m : ℕ} (S : Finset (Fin (n + 1))) (e : Fin m ≃ S)
    (π : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin m) := by
  classical
  let f : Fin m → Fin (n + 1) := fun i => π (e i).1
  have hf_inj : Function.Injective f := π.injective.comp (Subtype.val_injective.comp e.injective)
  let V : Finset (Fin (n + 1)) := Finset.univ.image f
  have hV : V.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  let ord : Fin m ≃o V := V.orderIsoOfFin hV
  let mapToV : Fin m → V := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hmap_bij : Function.Bijective mapToV := by
    refine (Fintype.bijective_iff_injective_and_card mapToV).mpr ⟨?_, ?_⟩
    · intro i j hij
      exact hf_inj (congrArg Subtype.val hij)
    · rw [Fintype.card_fin, Fintype.card_coe, hV]
  exact (Equiv.ofBijective mapToV hmap_bij).trans ord.symm.toEquiv

private lemma restrictPerm1_lt_iff {n m : ℕ} (S : Finset (Fin (n + 1))) (e : Fin m ≃ S)
    (π : Equiv.Perm (Fin (n + 1))) (i j : Fin m) :
    restrictPerm1 S e π i < restrictPerm1 S e π j ↔ π (e i).1 < π (e j).1 := by
  classical
  dsimp only [restrictPerm1]
  set f : Fin m → Fin (n + 1) := fun i => π (e i).1
  have hf_inj : Function.Injective f := π.injective.comp (Subtype.val_injective.comp e.injective)
  set V : Finset (Fin (n + 1)) := Finset.univ.image f
  have hV : V.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  set ord : Fin m ≃o V := V.orderIsoOfFin hV
  set mapToV : Fin m → V := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hmap_bij : Function.Bijective mapToV := by
    refine (Fintype.bijective_iff_injective_and_card mapToV).mpr ⟨?_, ?_⟩
    · intro a b hab; exact hf_inj (congrArg Subtype.val hab)
    · rw [Fintype.card_fin, Fintype.card_coe, hV]
  change ord.symm (mapToV i) < ord.symm (mapToV j) ↔ f i < f j
  rw [ord.symm.lt_iff_lt]
  exact Iff.rfl

private noncomputable def restrictOrders {d n m : ℕ} (S : Finset (Fin (n + 1))) (e : Fin m ≃ S)
    (p : Orders d (n + 1)) : Orders d m :=
  fun a => restrictPerm1 S e (p a)

private lemma precedes_restrictOrders_iff {d n m : ℕ} {S : Finset (Fin (n + 1))} (e : Fin m ≃ S)
    (p : Orders d (n + 1)) (i j : Fin m) :
    Precedes (restrictOrders S e p) i j ↔ Precedes p (e i).1 (e j).1 := by
  constructor
  · intro ⟨hij, hlt⟩
    refine ⟨fun h => hij (e.injective (Subtype.ext h)), fun a => ?_⟩
    exact (restrictPerm1_lt_iff S e (p a) i j).mp (hlt a)
  · intro ⟨hij, hlt⟩
    refine ⟨fun h => hij (congrArg (fun k => (e k).1) h), fun a => ?_⟩
    exact (restrictPerm1_lt_iff S e (p a) i j).mpr (hlt a)

private lemma chainLength_restrictOrders {d n m : ℕ} {S : Finset (Fin (n + 1))} (e : Fin m ≃ S)
    (p : Orders d (n + 1)) :
    chainLength p S = chainLength (restrictOrders S e p) Finset.univ := by
  classical
  have hle1 : chainLength p S ≤ chainLength (restrictOrders S e p) Finset.univ := by
    obtain ⟨T, hTF, hTcard⟩ := exists_max_chain p S
    rw [Finset.mem_filter, Finset.mem_powerset] at hTF
    let T' : Finset (Fin m) := Finset.univ.filter fun i => (e i).1 ∈ T
    have hT'card : T'.card = T.card := by
      refine Finset.card_bij (fun i _ => (e i).1) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact e.injective (Subtype.ext h)
      · intro x hx
        refine ⟨e.symm ⟨x, hTF.1 hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
          simp [e.apply_symm_apply, hx]
    have hch : ∀ i ∈ T', ∀ j ∈ T', i ≠ j →
        Precedes (restrictOrders S e p) i j ∨ Precedes (restrictOrders S e p) j i := by
      intro i hi j hj hij
      rw [Finset.mem_filter] at hi hj
      have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
      rcases hTF.2 (e i).1 hi.2 (e j).1 hj.2 hne with h1 | h2
      · exact Or.inl ((precedes_restrictOrders_iff e p i j).mpr h1)
      · exact Or.inr ((precedes_restrictOrders_iff e p j i).mpr h2)
    have hle := le_chainLength_of_isChain (restrictOrders S e p) (Finset.subset_univ _) hch
    rw [hT'card, hTcard] at hle
    exact hle
  have hle2 : chainLength (restrictOrders S e p) Finset.univ ≤ chainLength p S := by
    obtain ⟨T', hTF, hTcard⟩ := exists_max_chain (restrictOrders S e p) Finset.univ
    rw [Finset.mem_filter, Finset.mem_powerset] at hTF
    let T : Finset (Fin (n + 1)) := T'.image fun i => (e i).1
    have hTsub : T ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (e i).2
    have hTcard' : T.card = T'.card :=
      Finset.card_image_of_injective _ (Subtype.val_injective.comp e.injective)
    have hch : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Precedes p a b ∨ Precedes p b a := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨i, hiT', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, hjT', rfl⟩
      have hij : i ≠ j := fun h => hab (congrArg (fun k => (e k).1) h)
      rcases hTF.2 i hiT' j hjT' hij with h1 | h2
      · exact Or.inl ((precedes_restrictOrders_iff e p i j).mp h1)
      · exact Or.inr ((precedes_restrictOrders_iff e p j i).mp h2)
    have hle := le_chainLength_of_isChain p hTsub hch
    rw [hTcard', hTcard] at hle
    exact hle
  exact le_antisymm hle1 hle2

private lemma restrictPerm1_mul_extendPerm {n m : ℕ} (S : Finset (Fin (n + 1))) (e : Fin m ≃ S)
    (π : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin m)) :
    restrictPerm1 S e (π * extendPerm S e τ) = restrictPerm1 S e π * τ := by
  refine perm_eq_of_lt_iff fun i j => ?_
  rw [restrictPerm1_lt_iff, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    extendPerm_mem, extendPerm_mem, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    restrictPerm1_lt_iff]

private lemma fiber_card_below0_eq {d n m : ℕ} (S : Finset (Fin (n + 1)))
    (hSU : S ⊆ Finset.univ.erase 0) (e : Fin m ≃ S) (q₁ q₂ : Orders d m) :
    (Finset.univ.filter fun p : Orders d (n + 1) =>
      below0 p = S ∧ restrictOrders S e p = q₁).card =
    (Finset.univ.filter fun p : Orders d (n + 1) =>
      below0 p = S ∧ restrictOrders S e p = q₂).card := by
  classical
  let τ : Orders d m := fun a => (q₁ a)⁻¹ * q₂ a
  let τinv : Orders d m := fun a => (q₂ a)⁻¹ * q₁ a
  have h0_not : (0 : Fin (n + 1)) ∉ S := fun h => (Finset.mem_erase.mp (hSU h)).1 rfl
  have hbelow_act : ∀ (σ : Orders d m) (p : Orders d (n + 1)),
      below0 p = S → below0 (fun a => p a * extendPerm S e (σ a)) = S := by
    intro σ p hp
    ext x
    rw [below0, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases hx : x ∈ S
    · have hx_ne : x ≠ 0 := fun h => h0_not (h ▸ hx)
      have hy_mem : ∀ a, extendPerm S e (σ a) x ∈ S := by
        intro a
        let i := e.symm ⟨x, hx⟩
        have hxi : x = (e i).1 := by simp [i, e.apply_symm_apply]
        rw [hxi, extendPerm_mem]
        exact (e _).2
      have hlt : ∀ a, p a (extendPerm S e (σ a) x) < p a (extendPerm S e (σ a) 0) := by
        intro a
        rw [extendPerm_notMem e (σ a) h0_not]
        have hyS : extendPerm S e (σ a) x ∈ below0 p := hp.symm ▸ hy_mem a
        rw [below0, Finset.mem_filter] at hyS
        exact hyS.2.2 a
      exact iff_of_true ⟨hx_ne, hlt⟩ hx
    · have hiff : Precedes (fun a => p a * extendPerm S e (σ a)) x 0 ↔ Precedes p x 0 := by
        constructor
        · intro ⟨hne, hlt⟩
          refine ⟨hne, fun a => ?_⟩
          have ha := hlt a
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            extendPerm_notMem e (σ a) hx, extendPerm_notMem e (σ a) h0_not] at ha
          exact ha
        · intro ⟨hne, hlt⟩
          refine ⟨hne, fun a => ?_⟩
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            extendPerm_notMem e (σ a) hx, extendPerm_notMem e (σ a) h0_not]
          exact hlt a
      rw [hiff]
      have hmem : Precedes p x 0 ↔ x ∈ below0 p := by
        rw [below0, Finset.mem_filter]
        simp
      rw [hmem, hp]
  refine Finset.card_bij (fun p _ a => p a * extendPerm S e (τ a)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp.2 with ⟨hpS, hpq⟩
    refine ⟨Finset.mem_univ _, hbelow_act τ p hpS, ?_⟩
    funext a
    change restrictPerm1 S e (p a * extendPerm S e (τ a)) = q₂ a
    rw [restrictPerm1_mul_extendPerm, show restrictPerm1 S e (p a) = restrictOrders S e p a from rfl,
      hpq]
    simp [τ]
  · intro p₁ _ p₂ _ heq
    funext a
    exact mul_right_cancel (congrFun heq a)
  · intro p' hp'
    rw [Finset.mem_filter] at hp'
    rcases hp'.2 with ⟨hp'S, hp'q⟩
    refine ⟨fun a => p' a * extendPerm S e (τinv a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hbelow_act τinv p' hp'S, ?_⟩, ?_⟩
    · funext a
      change restrictPerm1 S e (p' a * extendPerm S e (τinv a)) = q₁ a
      rw [restrictPerm1_mul_extendPerm, show restrictPerm1 S e (p' a) = restrictOrders S e p' a from rfl,
        hp'q]
      simp [τinv]
    · funext a
      ext x
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      by_cases hx : x ∈ S
      · let i := e.symm ⟨x, hx⟩
        have hxi : x = (e i).1 := by simp [i, e.apply_symm_apply]
        rw [hxi, extendPerm_mem, extendPerm_mem]
        simp [τ, τinv]
      · rw [extendPerm_notMem e (τ a) hx, extendPerm_notMem e (τinv a) hx]

private lemma card_below0_and_chainLength {d n k : ℕ} (S : Finset (Fin (n + 1)))
    (hSU : S ⊆ Finset.univ.erase 0) :
    ((Finset.univ.filter fun p : Orders d (n + 1) =>
      below0 p = S ∧ chainLength p S = k).card : ℝ) /
      (Fintype.card (Orders d (n + 1)) : ℝ) =
    (((Finset.univ.filter fun p : Orders d (n + 1) => below0 p = S).card : ℝ) /
      (Fintype.card (Orders d (n + 1)) : ℝ)) * heightMass d S.card k := by
  classical
  let m := S.card
  let e : Fin m ≃ S := S.equivFin.symm
  let F_S := Finset.univ.filter fun p : Orders d (n + 1) => below0 p = S
  let G_k := Finset.univ.filter fun q : Orders d m => chainLength q Finset.univ = k
  let base := (Finset.univ.filter fun p : Orders d (n + 1) =>
    below0 p = S ∧ restrictOrders S e p = (fun _ => 1)).card
  have hfib : ∀ q : Orders d m,
      (Finset.univ.filter fun p : Orders d (n + 1) =>
        below0 p = S ∧ restrictOrders S e p = q).card = base :=
    fun q => fiber_card_below0_eq S hSU e q (fun _ => 1)
  have hF_S_card : F_S.card = Fintype.card (Orders d m) * base := by
    have hsum : F_S.card = ∑ q : Orders d m,
        (Finset.univ.filter fun p : Orders d (n + 1) =>
          below0 p = S ∧ restrictOrders S e p = q).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := restrictOrders S e) (s := F_S) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      ext p
      simp [F_S]
    rw [hsum]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hnum_card : (Finset.univ.filter fun p : Orders d (n + 1) =>
      below0 p = S ∧ chainLength p S = k).card = G_k.card * base := by
    have hrew : (Finset.univ.filter fun p : Orders d (n + 1) =>
        below0 p = S ∧ chainLength p S = k) =
        F_S.filter fun p => restrictOrders S e p ∈ G_k := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_S, G_k]
      rw [chainLength_restrictOrders e p]
    rw [hrew, Finset.card_eq_sum_card_fiberwise (f := restrictOrders S e)
      (s := F_S.filter fun p => restrictOrders S e p ∈ G_k)
      (t := G_k) (fun _ hp => (Finset.mem_filter.mp hp).2)]
    have hterm : ∀ q ∈ G_k,
        ((F_S.filter fun p => restrictOrders S e p ∈ G_k).filter
          fun p => restrictOrders S e p = q).card = base := by
      intro q hq
      rw [← hfib q]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_S]
      constructor
      · rintro ⟨⟨hpS, _⟩, hpq⟩; exact ⟨hpS, hpq⟩
      · rintro ⟨hpS, hpq⟩; exact ⟨⟨hpS, hpq ▸ hq⟩, hpq⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [hnum_card, hF_S_card]
  unfold heightMass
  change ((G_k.card * base : ℕ) : ℝ) / (Fintype.card (Orders d (n + 1)) : ℝ) =
    (((Fintype.card (Orders d m) * base : ℕ) : ℝ) / (Fintype.card (Orders d (n + 1)) : ℝ)) *
      ((G_k.card : ℝ) / (Fintype.card (Orders d m) : ℝ))
  have hm_pos : (Fintype.card (Orders d m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_orders_pos d m).ne'
  push_cast
  field_simp [hm_pos]

private lemma card_perm_below0_superset {n : ℕ} {T : Finset (Fin (n + 1))}
    (hT : T ⊆ Finset.univ.erase 0) :
    (T.card + 1) * (Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) =>
      ∀ j ∈ T, π j < π 0).card = (n + 1).factorial := by
  classical
  let T' : Finset (Fin (n + 1)) := insert 0 T
  have h0T : (0 : Fin (n + 1)) ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
  have hT'_card : T'.card = T.card + 1 := Finset.card_insert_of_notMem h0T
  let B (u : Fin (n + 1)) : Finset (Equiv.Perm (Fin (n + 1))) :=
    Finset.univ.filter fun π => ∀ j ∈ T', π j ≤ π u
  have hB0 : B 0 = Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) =>
      ∀ j ∈ T, π j < π 0 := by
    ext π
    simp only [B, T', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp (hT hj)).1
      have hle := h j (Or.inr hj)
      exact lt_of_le_of_ne hle (fun heq => hj0 (π.injective heq))
    · intro h j hj
      rcases hj with rfl | hjT
      · exact le_rfl
      · exact (h j hjT).le
  have hBu : ∀ u ∈ T', (B u).card = (B 0).card := by
    intro u huT
    let sw := Equiv.swap (0 : Fin (n + 1)) u
    have hsw_mem : ∀ j ∈ T', sw j ∈ T' := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simpa [sw] using huT
      · by_cases hju : j = u
        · subst hju
          rw [Equiv.swap_apply_right]
          exact Finset.mem_insert_self 0 T
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hju]
          exact hj
    refine Finset.card_bij (fun π _ => π * sw) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact hπ.2 (sw j) (hsw_mem j hj)
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro π' hπ'
      rw [Finset.mem_filter] at hπ'
      refine ⟨π' * sw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        exact hπ'.2 (sw j) (hsw_mem j hj)
      · simp [mul_assoc, sw]
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))) = T'.biUnion B := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    have hTne : T'.Nonempty := ⟨0, Finset.mem_insert_self 0 T⟩
    obtain ⟨u, huT, humax⟩ := Finset.exists_max_image T' π hTne
    exact ⟨u, huT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, humax⟩⟩
  have hdisj : (T' : Set (Fin (n + 1))).PairwiseDisjoint B := by
    intro u hu v hv huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π hπu hπv
    rw [Finset.mem_filter] at hπu hπv
    have h1 := hπu.2 v hv
    have h2 := hπv.2 u hu
    exact huv (π.injective (le_antisymm h2 h1))
  have htotal : (Fintype.card (Equiv.Perm (Fin (n + 1)))) = ∑ u ∈ T', (B u).card := by
    rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
  rw [Finset.sum_congr rfl hBu, Finset.sum_const, smul_eq_mul, hT'_card, hB0,
    Fintype.card_perm, Fintype.card_fin] at htotal
  exact htotal.symm

private lemma prob_below0_superset {d n : ℕ} {T : Finset (Fin (n + 1))}
    (hT : T ⊆ Finset.univ.erase 0) :
    ((Finset.univ.filter fun p : Orders d (n + 1) => T ⊆ below0 p).card : ℝ) /
      (Fintype.card (Orders d (n + 1)) : ℝ) =
    (1 / ((T.card + 1 : ℕ) : ℝ)) ^ d := by
  classical
  let B : Finset (Equiv.Perm (Fin (n + 1))) :=
    Finset.univ.filter fun π => ∀ j ∈ T, π j < π 0
  have hset : (Finset.univ.filter fun p : Orders d (n + 1) => T ⊆ below0 p) =
      Fintype.piFinset fun _ : Fin d => B := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, B]
    constructor
    · intro hp a j hj
      have hjB := hp hj
      rw [below0, Finset.mem_filter] at hjB
      exact hjB.2.2 a
    · intro hp j hj
      rw [below0, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (Finset.mem_erase.mp (hT hj)).1, fun a => hp a j hj⟩
  rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, card_orders]
  push_cast
  have hfac := card_perm_below0_superset hT
  have hfacR : ((T.card + 1 : ℕ) : ℝ) * (B.card : ℝ) = ((n + 1).factorial : ℝ) := by
    exact_mod_cast hfac
  have hTpos : ((T.card + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnpos : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← div_pow]
  congr 1
  push_cast at hfacR hTpos
  have hBpos : (B.card : ℝ) ≠ 0 := right_ne_zero_of_mul (hfacR.symm ▸ hnpos)
  rw [← hfacR]
  field_simp [hTpos, hBpos]

private lemma sum_powerset_neg_one {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ J ∈ A.powerset, (-1 : ℝ) ^ J.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ J ∈ s.powerset.image (insert a), (-1 : ℝ) ^ J.card =
          ∑ J ∈ s.powerset, (-1 : ℝ) ^ (J.card + 1) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun J hJ => ?_
          have haJ : a ∉ J := fun ha => has (Finset.mem_powerset.mp hJ ha)
          rw [Finset.card_insert_of_notMem haJ]
        · intro J₁ hJ₁ J₂ hJ₂ heq
          have ha1 : a ∉ J₁ := fun ha => has (Finset.mem_powerset.mp hJ₁ ha)
          have ha2 : a ∉ J₂ := fun ha => has (Finset.mem_powerset.mp hJ₂ ha)
          have h := congrArg (fun X => X.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h
      rw [himg]
      simp_rw [pow_succ, mul_neg_one]
      rw [Finset.sum_neg_distrib, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
    · rw [Finset.disjoint_left]
      intro X hX1 hX2
      rw [Finset.mem_image] at hX2
      rcases hX2 with ⟨Y, _, rfl⟩
      exact has (Finset.mem_powerset.mp hX1 (Finset.mem_insert_self a Y))

private lemma prob_below0_eq {d n : ℕ} (S : Finset (Fin (n + 1)))
    (hSU : S ⊆ Finset.univ.erase 0) :
    ((Finset.univ.filter fun p : Orders d (n + 1) => below0 p = S).card : ℝ) /
      (Fintype.card (Orders d (n + 1)) : ℝ) =
    ∑ j ∈ Finset.range (n - S.card + 1),
      ((n - S.card).choose j : ℝ) * (-1 : ℝ) ^ j * (1 / ((S.card + j + 1 : ℕ) : ℝ)) ^ d := by
  classical
  let U : Finset (Fin (n + 1)) := Finset.univ.erase 0
  have hUcard : U.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hUS_card : (U \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset hSU, hUcard]
  have hind : ∀ p : Orders d (n + 1),
      (if below0 p = S then (1 : ℝ) else 0) =
        ∑ T ∈ (U \ S).powerset, (-1 : ℝ) ^ T.card * (if S ∪ T ⊆ below0 p then 1 else 0) := by
    intro p
    by_cases hSsub : S ⊆ below0 p
    · let A := below0 p \ S
      have hA_sub : A ⊆ U \ S := by
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨below0_subset_erase p hx.1, hx.2⟩
      have hrewrite : ∑ T ∈ (U \ S).powerset,
          (-1 : ℝ) ^ T.card * (if S ∪ T ⊆ below0 p then 1 else 0) =
          ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card := by
        symm
        calc ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card
            = ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card * (if S ∪ T ⊆ below0 p then 1 else 0) := by
              refine Finset.sum_congr rfl fun T hT => ?_
              rw [Finset.mem_powerset] at hT
              have hsub : S ∪ T ⊆ below0 p := Finset.union_subset hSsub fun x hx =>
                (Finset.mem_sdiff.mp (hT hx)).1
              simp [if_pos hsub]
          _ = ∑ T ∈ (U \ S).powerset,
                (-1 : ℝ) ^ T.card * (if S ∪ T ⊆ below0 p then 1 else 0) := by
              refine Finset.sum_subset (Finset.powerset_mono.mpr hA_sub) fun T hT hTnot => ?_
              have hnot : ¬ (S ∪ T ⊆ below0 p) := by
                intro hsub
                apply hTnot
                rw [Finset.mem_powerset]
                intro x hx
                exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_right S hx),
                  (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hx)).2⟩
              simp [if_neg hnot]
      rw [hrewrite, sum_powerset_neg_one]
      have hA_eq : (A = ∅) ↔ (below0 p = S) := by
        constructor
        · intro hA
          exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hA) hSsub
        · intro hEq
          simp [A, hEq]
      by_cases hEq : below0 p = S
      · simp [hEq, hA_eq.mpr hEq]
      · simp [hEq, mt hA_eq.mp hEq]
    · have hneq : below0 p ≠ S := fun h => hSsub (h ▸ Finset.Subset.rfl)
      rw [if_neg hneq]
      symm
      refine Finset.sum_eq_zero fun T _ => ?_
      have hnot : ¬ (S ∪ T ⊆ below0 p) := fun h => hSsub (Finset.Subset.trans Finset.subset_union_left h)
      simp [if_neg hnot]
  have hcard_eq : ((Finset.univ.filter fun p : Orders d (n + 1) => below0 p = S).card : ℝ) =
      ∑ T ∈ (U \ S).powerset, (-1 : ℝ) ^ T.card *
        ((Finset.univ.filter fun p : Orders d (n + 1) => S ∪ T ⊆ below0 p).card : ℝ) := by
    have h1 : ((Finset.univ.filter fun p : Orders d (n + 1) => below0 p = S).card : ℝ) =
        ∑ p : Orders d (n + 1), if below0 p = S then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]; simp
    rw [h1]
    simp_rw [hind]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.card_filter]; simp
  rw [hcard_eq, Finset.sum_div]
  have hterm : ∑ T ∈ (U \ S).powerset, (-1 : ℝ) ^ T.card *
      ((Finset.univ.filter fun p : Orders d (n + 1) => S ∪ T ⊆ below0 p).card : ℝ) /
      (Fintype.card (Orders d (n + 1)) : ℝ) =
      ∑ T ∈ (U \ S).powerset, (-1 : ℝ) ^ T.card *
        (1 / ((S.card + T.card + 1 : ℕ) : ℝ)) ^ d := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTsub : T ⊆ U \ S := Finset.mem_powerset.mp hT
    have hSTsub : S ∪ T ⊆ U := Finset.union_subset hSU fun x hx => (Finset.mem_sdiff.mp (hTsub hx)).1
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT =>
      (Finset.mem_sdiff.mp (hTsub hxT)).2 hxS
    have hcard_un : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hdisj
    rw [mul_div_assoc, prob_below0_superset hSTsub, hcard_un]
  rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (U \ S).powerset)
    (t := Finset.range (n - S.card + 1)) (g := Finset.card) (fun T hT => by
      rw [Finset.mem_range, Nat.lt_succ_iff, ← hUS_card]
      exact Finset.card_le_card (Finset.mem_powerset.mp hT))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hconst : ∑ T ∈ (U \ S).powerset with T.card = j,
      (-1 : ℝ) ^ T.card * (1 / ((S.card + T.card + 1 : ℕ) : ℝ)) ^ d =
      ∑ T ∈ (U \ S).powerset with T.card = j,
        (-1 : ℝ) ^ j * (1 / ((S.card + j + 1 : ℕ) : ℝ)) ^ d := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.mp hT).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hpc : ((U \ S).powerset.filter fun T => T.card = j).card = (n - S.card).choose j := by
    rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard, hUS_card]
  rw [hpc]
  ring

private lemma integral_unitCube_prod_pow (d r : ℕ) :
    ∫ x in unitCube d, (∏ a : Fin d, x a) ^ r = (1 / ((r + 1 : ℕ) : ℝ)) ^ d := by
  have hunit : unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := rfl
  have hvol : (volume : Measure (Fin d → ℝ)).restrict (unitCube d) =
      Measure.pi fun _ : Fin d => volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [hunit, volume_pi, Measure.restrict_pi_pi]
  have hf_eq : (fun x : Fin d → ℝ => (∏ a : Fin d, x a) ^ r) =
      fun x => ∏ a : Fin d, (x a) ^ r := by
    funext x; rw [Finset.prod_pow]
  rw [hvol, hf_eq]
  have hprob : ∀ _ : Fin d, IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun _ =>
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin d => volume.restrict (Set.Icc (0 : ℝ) 1))
    (fun (_ : Fin d) (t : ℝ) => t ^ r)]
  have h1d : ∫ t : ℝ in Set.Icc (0 : ℝ) 1, t ^ r = 1 / ((r + 1 : ℕ) : ℝ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp [one_div]
  simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integral_unitCube_prod_mul_one_sub {d : ℕ} (_hd : 0 < d) (m a : ℕ) :
    ∫ x in unitCube d, (∏ i : Fin d, x i) ^ m * (1 - ∏ i : Fin d, x i) ^ a =
      ∑ j ∈ Finset.range (a + 1),
        (a.choose j : ℝ) * (-1 : ℝ) ^ j * (1 / ((m + j + 1 : ℕ) : ℝ)) ^ d := by
  have h_int : ∀ j : ℕ, IntegrableOn (fun x : Fin d → ℝ =>
      (a.choose j : ℝ) * (-1 : ℝ) ^ j * (∏ i : Fin d, x i) ^ (m + j)) (unitCube d) := by
    intro j
    have hcont : Continuous fun x : Fin d → ℝ =>
        (a.choose j : ℝ) * (-1 : ℝ) ^ j * (∏ i : Fin d, x i) ^ (m + j) := by
      fun_prop
    have hcompact : IsCompact (unitCube d) := isCompact_univ_pi fun _ => isCompact_Icc
    exact hcont.continuousOn.integrableOn_compact hcompact
  have hexp : ∀ x : Fin d → ℝ,
      (∏ i : Fin d, x i) ^ m * (1 - ∏ i : Fin d, x i) ^ a =
        ∑ j ∈ Finset.range (a + 1),
          (a.choose j : ℝ) * (-1 : ℝ) ^ j * (∏ i : Fin d, x i) ^ (m + j) := by
    intro x
    set q := ∏ i : Fin d, x i
    have h1q : (1 - q) ^ a = (-q + 1) ^ a := by ring_nf
    rw [h1q, add_pow]
    simp only [one_pow, mul_one, pow_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow]
    ring
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => h_int j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_const_mul, integral_unitCube_prod_pow d (m + j)]

private lemma part1_layerMean (d n k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    layerMean d (n + 1) k =
      ((n + 1 : ℕ) : ℝ) * ∫ x in unitCube d,
        let q := ∏ a, x a
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) * heightMass d m (k - 1) := by
  classical
  let U : Finset (Fin (n + 1)) := Finset.univ.erase 0
  have hUcard : U.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  rw [layerMean_eq_mul_zero]
  have hdepth_rew : (Finset.univ.filter fun p : Orders d (n + 1) => depth p 0 = k) =
      U.powerset.biUnion fun S => Finset.univ.filter fun p : Orders d (n + 1) =>
        below0 p = S ∧ chainLength p S = k - 1 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_powerset]
    constructor
    · intro hp
      refine ⟨below0 p, below0_subset_erase p, rfl, ?_⟩
      unfold depth at hp
      change chainLength p (below0 p) + 1 = k at hp
      omega
    · rintro ⟨S, _, rfl, hcl⟩
      unfold depth
      change chainLength p (below0 p) + 1 = k
      omega
  have hdisj : (U.powerset : Set (Finset (Fin (n + 1)))).PairwiseDisjoint
      (fun S => Finset.univ.filter fun p : Orders d (n + 1) =>
        below0 p = S ∧ chainLength p S = k - 1) := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)
  rw [hdepth_rew, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  have hS_term : ∑ S ∈ U.powerset, ((n + 1 : ℕ) : ℝ) *
      ((Finset.univ.filter fun p : Orders d (n + 1) =>
        below0 p = S ∧ chainLength p S = k - 1).card : ℝ) /
      (Fintype.card (Orders d (n + 1)) : ℝ) =
      ∑ S ∈ U.powerset, ((n + 1 : ℕ) : ℝ) *
        ((∫ x in unitCube d, (∏ a, x a) ^ S.card * (1 - ∏ a, x a) ^ (n - S.card)) *
          heightMass d S.card (k - 1)) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSU := Finset.mem_powerset.mp hS
    rw [mul_div_assoc, card_below0_and_chainLength S hSU, prob_below0_eq S hSU,
      integral_unitCube_prod_mul_one_sub hd S.card (n - S.card)]
  rw [hS_term]
  rw [← Finset.sum_fiberwise_of_maps_to (s := U.powerset) (t := Finset.range (n + 1))
    (g := Finset.card) (fun S hS => by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      calc S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        _ = n := hUcard)]
  have hgrp : ∑ m ∈ Finset.range (n + 1), ∑ S ∈ U.powerset with S.card = m,
      ((n + 1 : ℕ) : ℝ) * ((∫ x in unitCube d,
        (∏ a, x a) ^ S.card * (1 - ∏ a, x a) ^ (n - S.card)) *
        heightMass d S.card (k - 1)) =
      ∑ m ∈ Finset.range (n + 1), ((n + 1 : ℕ) : ℝ) * ((n.choose m : ℝ) *
        (∫ x in unitCube d, (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m)) *
        heightMass d m (k - 1)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hconst : ∑ S ∈ U.powerset with S.card = m, ((n + 1 : ℕ) : ℝ) *
        ((∫ x in unitCube d, (∏ a, x a) ^ S.card * (1 - ∏ a, x a) ^ (n - S.card)) *
          heightMass d S.card (k - 1)) =
        ∑ S ∈ U.powerset with S.card = m, ((n + 1 : ℕ) : ℝ) *
          ((∫ x in unitCube d, (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m)) *
            heightMass d m (k - 1)) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_filter.mp hS).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hpc : (U.powerset.filter fun S => S.card = m).card = n.choose m := by
      rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard, hUcard]
    rw [hpc]
    ring
  rw [hgrp, ← Finset.mul_sum]
  congr 1
  have hint_m : ∀ m : ℕ, IntegrableOn (fun x : Fin d → ℝ =>
      (n.choose m : ℝ) * (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m) *
        heightMass d m (k - 1)) (unitCube d) := by
    intro m
    have hcont : Continuous fun x : Fin d → ℝ =>
        (n.choose m : ℝ) * (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m) *
          heightMass d m (k - 1) := by
      fun_prop
    exact hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  rw [MeasureTheory.integral_finsetSum _ (fun m _ => hint_m m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfn : (fun x : Fin d → ℝ => (n.choose m : ℝ) * (∏ a, x a) ^ m *
      (1 - ∏ a, x a) ^ (n - m) * heightMass d m (k - 1)) =
      fun x => ((n.choose m : ℝ) * heightMass d m (k - 1)) *
        ((∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m)) := by
    funext x; ring
  rw [hfn, MeasureTheory.integral_const_mul]
  ring

/-! ### Section 3: Part 2 — Exact recurrence in dimension 2 -/

private lemma beta_integral (m a : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ m * (1 - u) ^ a =
      (m.factorial : ℝ) * (a.factorial : ℝ) / ((m + a + 1).factorial : ℝ) := by
  induction a generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero, Nat.factorial_succ]
    rw [integral_pow]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    field_simp [hm1, hmf]
  | succ a ih =>
    let F : ℝ → ℝ := fun u => u ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * (1 - u) ^ (a + 1)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (u ^ m * (1 - u) ^ (a + 1) -
          ((a + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (u ^ (m + 1) * (1 - u) ^ a)) u := by
      intro u _
      have h1 : HasDerivAt (fun t => t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (u ^ m) u := by
        have hp := (hasDerivAt_pow (m + 1) u).div_const ((m + 1 : ℕ) : ℝ)
        refine hp.congr_deriv ?_
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm1]
      have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (a + 1))
          (-((a + 1 : ℕ) : ℝ) * (1 - u) ^ a) u := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := (hasDerivAt_id u).const_sub 1
        have hp := (hasDerivAt_pow (a + 1) (1 - u)).comp u hsub
        refine hp.congr_deriv ?_
        push_cast
        ring
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hint1 : IntervalIntegrable (fun u : ℝ => u ^ m * (1 - u) ^ (a + 1)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ => u ^ m * (1 - u) ^ (a + 1)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun u : ℝ =>
        ((a + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (u ^ (m + 1) * (1 - u) ^ a)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ =>
        ((a + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (u ^ (m + 1) * (1 - u) ^ a)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    have hF0 : F 0 = 0 := by simp [F]
    have hF1 : F 1 = 0 := by simp [F]
    rw [hF1, hF0, sub_zero, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, sub_eq_zero] at hftc
    rw [hftc, ih (m + 1)]
    have hfac1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hidx : m + 1 + a + 1 = m + (a + 1) + 1 := by omega
    rw [hidx, hfac1, hfac2]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [hm1]

private lemma beta_alt_sum (m k : ℕ) :
    ((m + k + 1).choose m : ℝ) *
      ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) * (-1 : ℝ) ^ j / ((m + j + 1 : ℕ) : ℝ) =
      1 / ((m + k + 2 : ℕ) : ℝ) := by
  have hint_lhs : ∫ u in (0 : ℝ)..1, u ^ m * (1 - u) ^ (k + 1) =
      ∑ j ∈ Finset.range (k + 2),
        ((k + 1).choose j : ℝ) * (-1 : ℝ) ^ j / ((m + j + 1 : ℕ) : ℝ) := by
    have hexp : ∀ u : ℝ, u ^ m * (1 - u) ^ (k + 1) =
        ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) * (-1 : ℝ) ^ j * u ^ (m + j) := by
      intro u
      have h1u : (1 - u) ^ (k + 1) = (-u + 1) ^ (k + 1) := by ring_nf
      rw [h1u, add_pow]
      simp only [one_pow, mul_one, pow_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_pow]
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [div_eq_mul_inv]
    · intro j _
      exact (by fun_prop : Continuous fun u : ℝ =>
        ((k + 1).choose j : ℝ) * (-1 : ℝ) ^ j * u ^ (m + j)).intervalIntegrable 0 1
  rw [← hint_lhs, beta_integral m (k + 1)]
  have hchoose : ((m + k + 1).choose m : ℝ) * (m.factorial : ℝ) * ((k + 1).factorial : ℝ) =
      ((m + k + 1).factorial : ℝ) := by
    have hnat : (m + k + 1).choose m * m.factorial * (k + 1).factorial = (m + k + 1).factorial := by
      have hm_le : m ≤ m + k + 1 := by omega
      have h1 := Nat.choose_mul_factorial_mul_factorial hm_le
      have hsub : m + k + 1 - m = k + 1 := by omega
      rw [hsub] at h1
      exact h1
    exact_mod_cast hnat
  have hfac_succ : ((m + (k + 1) + 1).factorial : ℝ) =
      ((m + k + 2 : ℕ) : ℝ) * ((m + k + 1).factorial : ℝ) := by
    have hidx : m + (k + 1) + 1 = (m + k + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ]
    push_cast
    ring
  rw [hfac_succ]
  have hf1 : ((m + k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((m + k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  calc ((m + k + 1).choose m : ℝ) * ((m.factorial : ℝ) * ((k + 1).factorial : ℝ) /
        (((m + k + 2 : ℕ) : ℝ) * ((m + k + 1).factorial : ℝ)))
      = (((m + k + 1).choose m : ℝ) * (m.factorial : ℝ) * ((k + 1).factorial : ℝ)) /
          (((m + k + 2 : ℕ) : ℝ) * ((m + k + 1).factorial : ℝ)) := by ring
    _ = ((m + k + 1).factorial : ℝ) / (((m + k + 2 : ℕ) : ℝ) * ((m + k + 1).factorial : ℝ)) := by
          rw [hchoose]
    _ = 1 / ((m + k + 2 : ℕ) : ℝ) := by field_simp [hf1, hf2]

private noncomputable def W2 (m k : ℕ) : ℝ :=
  ((m + k + 1 : ℕ) : ℝ) * ((m + k).choose m : ℝ) *
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j * (1 / ((m + j + 1 : ℕ) : ℝ)) ^ 2

private lemma W2_zero (m : ℕ) : W2 m 0 = 1 / ((m : ℝ) + 1) := by
  simp only [W2, add_zero, Nat.choose_self, Nat.cast_one, mul_one, zero_add,
    Finset.range_one, Finset.sum_singleton, pow_zero, one_div]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1]

private lemma W2_succ_sub (m k : ℕ) :
    W2 m (k + 1) - W2 m k = 1 / ((m + k + 2 : ℕ) : ℝ) := by
  have h_mul_k : ((m + k + 1 : ℕ) : ℝ) * ((m + k).choose m : ℝ) =
      ((k + 1 : ℕ) : ℝ) * ((m + k + 1).choose m : ℝ) := by
    have hnat : (m + k + 1) * (m + k).choose m = (k + 1) * (m + k + 1).choose m := by
      have hm1 : m ≤ m + k := by omega
      have hm2 : m ≤ m + k + 1 := by omega
      have ha := Nat.choose_mul_factorial_mul_factorial hm1
      have hb := Nat.choose_mul_factorial_mul_factorial hm2
      have hs1 : m + k - m = k := by omega
      have hs2 : m + k + 1 - m = k + 1 := by omega
      rw [hs1] at ha
      rw [hs2] at hb
      have hf1 : (m + k + 1).factorial = (m + k + 1) * (m + k).factorial := Nat.factorial_succ _
      have hf2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ _
      have hpos : 0 < m.factorial * k.factorial := mul_pos (Nat.factorial_pos m) (Nat.factorial_pos k)
      have hmul : (m + k + 1) * (m + k).choose m * (m.factorial * k.factorial) =
          (k + 1) * (m + k + 1).choose m * (m.factorial * k.factorial) := by
        calc (m + k + 1) * (m + k).choose m * (m.factorial * k.factorial)
            = (m + k + 1) * ((m + k).choose m * m.factorial * k.factorial) := by ring
          _ = (m + k + 1) * (m + k).factorial := by rw [ha]
          _ = (m + k + 1).factorial := hf1.symm
          _ = (m + k + 1).choose m * m.factorial * (k + 1).factorial := hb.symm
          _ = (m + k + 1).choose m * m.factorial * ((k + 1) * k.factorial) := by rw [hf2]
          _ = (k + 1) * (m + k + 1).choose m * (m.factorial * k.factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    exact_mod_cast hnat
  have hterm_j : ∀ j ∈ Finset.range (k + 2),
      ((m + k + 2 : ℕ) : ℝ) * ((k + 1).choose j : ℝ) -
        ((k + 1 : ℕ) : ℝ) * (if j ≤ k then (k.choose j : ℝ) else 0) =
      ((m + j + 1 : ℕ) : ℝ) * ((k + 1).choose j : ℝ) := by
    intro j hj
    have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : (k + 1) * (if j ≤ k then k.choose j else 0) = (k + 1 - j) * (k + 1).choose j := by
      by_cases h : j ≤ k
      · rw [if_pos h]
        have h1 := Nat.choose_mul_factorial_mul_factorial h
        have h2 := Nat.choose_mul_factorial_mul_factorial hj_le
        have hs1 : k + 1 - j = (k - j) + 1 := by omega
        have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        have hf2 : (k + 1 - j).factorial = (k + 1 - j) * (k - j).factorial := by
          rw [hs1, Nat.factorial_succ]
        have hpos : 0 < j.factorial * (k - j).factorial :=
          mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (k - j))
        have hmul : (k + 1) * k.choose j * (j.factorial * (k - j).factorial) =
            (k + 1 - j) * (k + 1).choose j * (j.factorial * (k - j).factorial) := by
          calc (k + 1) * k.choose j * (j.factorial * (k - j).factorial)
              = (k + 1) * (k.choose j * j.factorial * (k - j).factorial) := by ring
            _ = (k + 1) * k.factorial := by rw [h1]
            _ = (k + 1).factorial := hf1.symm
            _ = (k + 1).choose j * j.factorial * (k + 1 - j).factorial := h2.symm
            _ = (k + 1).choose j * j.factorial * ((k + 1 - j) * (k - j).factorial) := by rw [hf2]
            _ = (k + 1 - j) * (k + 1).choose j * (j.factorial * (k - j).factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      · have hj_eq : j = k + 1 := by omega
        subst hj_eq
        simp
    have hjkR : ((k + 1 : ℕ) : ℝ) * (if j ≤ k then (k.choose j : ℝ) else 0) =
        ((k + 1 - j : ℕ) : ℝ) * ((k + 1).choose j : ℝ) := by
      by_cases h : j ≤ k
      · simp only [if_pos h] at hjk ⊢
        exact_mod_cast hjk
      · simp only [if_neg h] at hjk ⊢
        exact_mod_cast hjk
    rw [hjkR, ← sub_mul]
    congr 1
    have hsubR : ((k + 1 - j : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub hj_le]
    rw [hsubR]
    push_cast
    ring
  have hS_rew : W2 m k = ((m + k + 1).choose m : ℝ) * ∑ j ∈ Finset.range (k + 2),
      ((k + 1 : ℕ) : ℝ) * (if j ≤ k then (k.choose j : ℝ) else 0) *
        (-1 : ℝ) ^ j * (1 / ((m + j + 1 : ℕ) : ℝ)) ^ 2 := by
    dsimp only [W2]
    rw [h_mul_k, mul_comm ((k + 1 : ℕ) : ℝ) _, mul_assoc, Finset.mul_sum]
    congr 1
    have hlast : ((k + 1 : ℕ) : ℝ) * (if k + 1 ≤ k then (k.choose (k + 1) : ℝ) else 0) *
        (-1 : ℝ) ^ (k + 1) * (1 / ((m + (k + 1) + 1 : ℕ) : ℝ)) ^ 2 = 0 := by
      simp
    conv_rhs => rw [Finset.sum_range_succ, hlast, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [if_pos hjle]
    ring
  have hW_succ : W2 m (k + 1) = ((m + k + 1).choose m : ℝ) * ∑ j ∈ Finset.range (k + 2),
      ((m + k + 2 : ℕ) : ℝ) * ((k + 1).choose j : ℝ) *
        (-1 : ℝ) ^ j * (1 / ((m + j + 1 : ℕ) : ℝ)) ^ 2 := by
    dsimp only [W2]
    have hidx1 : m + (k + 1) + 1 = m + k + 2 := by omega
    have hidx2 : m + (k + 1) = m + k + 1 := by omega
    have hidx3 : k + 1 + 1 = k + 2 := by omega
    rw [hidx1, hidx2, hidx3, mul_comm ((m + k + 2 : ℕ) : ℝ) _, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hW_succ, hS_rew, ← mul_sub, ← Finset.sum_sub_distrib]
  have hdiff : ∑ j ∈ Finset.range (k + 2),
      (((m + k + 2 : ℕ) : ℝ) * ((k + 1).choose j : ℝ) * (-1 : ℝ) ^ j *
          (1 / ((m + j + 1 : ℕ) : ℝ)) ^ 2 -
        ((k + 1 : ℕ) : ℝ) * (if j ≤ k then (k.choose j : ℝ) else 0) * (-1 : ℝ) ^ j *
          (1 / ((m + j + 1 : ℕ) : ℝ)) ^ 2) =
      ∑ j ∈ Finset.range (k + 2),
        ((k + 1).choose j : ℝ) * (-1 : ℝ) ^ j / ((m + j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsub1 : ((m + k + 2 : ℕ) : ℝ) * ((k + 1).choose j : ℝ) * (-1 : ℝ) ^ j *
          (1 / ((m + j + 1 : ℕ) : ℝ)) ^ 2 -
        ((k + 1 : ℕ) : ℝ) * (if j ≤ k then (k.choose j : ℝ) else 0) * (-1 : ℝ) ^ j *
          (1 / ((m + j + 1 : ℕ) : ℝ)) ^ 2 =
        (((m + k + 2 : ℕ) : ℝ) * ((k + 1).choose j : ℝ) -
          ((k + 1 : ℕ) : ℝ) * (if j ≤ k then (k.choose j : ℝ) else 0)) *
          (-1 : ℝ) ^ j * (1 / ((m + j + 1 : ℕ) : ℝ)) ^ 2 := by ring
    rw [hsub1, hterm_j j hj]
    have hmjp : ((m + j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [hmjp]
  rw [hdiff, beta_alt_sum]

private lemma W2_eq_harmonic (m k : ℕ) :
    W2 m k = ∑ r ∈ Finset.Icc m (m + k), (1 : ℝ) / ((r : ℝ) + 1) := by
  induction k with
  | zero =>
    simp [W2_zero]
  | succ k ih =>
    have hsub := W2_succ_sub m k
    have hsplit : Finset.Icc m (m + (k + 1)) = insert (m + k + 1) (Finset.Icc m (m + k)) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + k + 1 ∉ Finset.Icc m (m + k) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, ← ih]
    have hidx : ((m + k + 2 : ℕ) : ℝ) = ((m + k + 1 : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hidx] at hsub
    linarith

private lemma part2_recurrence (n k : ℕ) (hk : 0 < k) :
    layerMean 2 n k =
      ∑ j ∈ Finset.range n,
        (∑ m ∈ Finset.range (j + 1), heightMass 2 m (k - 1)) / ((j : ℝ) + 1) := by
  cases n with
  | zero =>
    unfold layerMean
    simp
  | succ n =>
    rw [part1_layerMean 2 n k (by norm_num) hk]
    have hint_m : ∀ m : ℕ, IntegrableOn (fun x : Fin 2 → ℝ =>
        (n.choose m : ℝ) * (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m) *
          heightMass 2 m (k - 1)) (unitCube 2) := by
      intro m
      have hcont : Continuous fun x : Fin 2 → ℝ =>
          (n.choose m : ℝ) * (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m) *
            heightMass 2 m (k - 1) := by fun_prop
      exact hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
    rw [MeasureTheory.integral_finsetSum _ (fun m _ => hint_m m), Finset.mul_sum]
    have hm_eval : ∀ m ∈ Finset.range (n + 1),
        ((n + 1 : ℕ) : ℝ) * ∫ x in unitCube 2,
          (n.choose m : ℝ) * (∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m) *
            heightMass 2 m (k - 1) =
          (∑ j ∈ Finset.Icc m n, (1 : ℝ) / ((j : ℝ) + 1)) * heightMass 2 m (k - 1) := by
      intro m hm
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hfn : (fun x : Fin 2 → ℝ => (n.choose m : ℝ) * (∏ a, x a) ^ m *
          (1 - ∏ a, x a) ^ (n - m) * heightMass 2 m (k - 1)) =
          fun x => ((n.choose m : ℝ) * heightMass 2 m (k - 1)) *
            ((∏ a, x a) ^ m * (1 - ∏ a, x a) ^ (n - m)) := by
        funext x; ring
      rw [hfn, MeasureTheory.integral_const_mul, integral_unitCube_prod_mul_one_sub (by norm_num) m (n - m)]
      have hW := W2_eq_harmonic m (n - m)
      have hidx1 : m + (n - m) = n := Nat.add_sub_cancel' hm_le
      rw [hidx1] at hW
      rw [← hW]
      dsimp only [W2]
      rw [hidx1]
      ring
    rw [Finset.sum_congr rfl hm_eval]
    have hswap1 : ∑ m ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.Icc m n, (1 : ℝ) / ((j : ℝ) + 1)) * heightMass 2 m (k - 1) =
        ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc m n,
          heightMass 2 m (k - 1) / ((j : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hswap1]
    have hdouble1 : ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc m n,
        heightMass 2 m (k - 1) / ((j : ℝ) + 1) =
        ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if m ≤ j then heightMass 2 m (k - 1) / ((j : ℝ) + 1) else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    have hdouble2 : ∑ j ∈ Finset.range (n + 1),
        (∑ m ∈ Finset.range (j + 1), heightMass 2 m (k - 1)) / ((j : ℝ) + 1) =
        ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          if m ≤ j then heightMass 2 m (k - 1) / ((j : ℝ) + 1) else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.sum_div, ← Finset.sum_filter]
      congr 1
      ext m
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hdouble1, hdouble2, Finset.sum_comm]

/-! ### Section 4: Part 3 — Patience-sorting bound, harmonic asymptotics, and Cesàro limit -/

private lemma antitone_on_eq_of_image_eq {m : ℕ} (π₀ : Equiv.Perm (Fin m))
    (A B : Finset (Fin m)) (f g : Equiv.Perm (Fin m))
    (hf_img : A.image f = B) (hg_img : A.image g = B)
    (hf_anti : ∀ a ∈ A, ∀ b ∈ A, π₀ a < π₀ b → f b < f a)
    (hg_anti : ∀ a ∈ A, ∀ b ∈ A, π₀ a < π₀ b → g b < g a)
    {i : Fin m} (hiA : i ∈ A) : f i = g i := by
  have hcount_f : (B.filter fun v => f i < v).card = (A.filter fun j => π₀ j < π₀ i).card := by
    symm
    refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine Finset.mem_filter.mpr ⟨hf_img ▸ Finset.mem_image_of_mem f hj.1, ?_⟩
      exact hf_anti j hj.1 i hiA hj.2
    · intro j₁ _ j₂ _ h; exact f.injective h
    · intro v hv
      rw [Finset.mem_filter] at hv
      have hv_img : v ∈ A.image f := hf_img ▸ hv.1
      rcases Finset.mem_image.mp hv_img with ⟨j, hjA, rfl⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨hjA, ?_⟩, rfl⟩
      rcases lt_trichotomy (π₀ j) (π₀ i) with h | h | h
      · exact h
      · exfalso; have := π₀.injective h; subst this; exact (lt_irrefl _ hv.2).elim
      · exfalso; exact (lt_asymm hv.2 (hf_anti i hiA j hjA h)).elim
  have hcount_g : (B.filter fun v => g i < v).card = (A.filter fun j => π₀ j < π₀ i).card := by
    symm
    refine Finset.card_bij (fun j _ => g j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine Finset.mem_filter.mpr ⟨hg_img ▸ Finset.mem_image_of_mem g hj.1, ?_⟩
      exact hg_anti j hj.1 i hiA hj.2
    · intro j₁ _ j₂ _ h; exact g.injective h
    · intro v hv
      rw [Finset.mem_filter] at hv
      have hv_img : v ∈ A.image g := hg_img ▸ hv.1
      rcases Finset.mem_image.mp hv_img with ⟨j, hjA, rfl⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨hjA, ?_⟩, rfl⟩
      rcases lt_trichotomy (π₀ j) (π₀ i) with h | h | h
      · exact h
      · exfalso; have := π₀.injective h; subst this; exact (lt_irrefl _ hv.2).elim
      · exfalso; exact (lt_asymm hv.2 (hg_anti i hiA j hjA h)).elim
  have hfiB : f i ∈ B := hf_img ▸ Finset.mem_image_of_mem f hiA
  have hgiB : g i ∈ B := hg_img ▸ Finset.mem_image_of_mem g hiA
  rcases lt_trichotomy (f i) (g i) with hlt | heq | hgt
  · exfalso
    have hsub : (B.filter fun v => g i < v) ⊂ (B.filter fun v => f i < v) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv => ?_, fun h => ?_⟩
      · rw [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, lt_trans hlt hv.2⟩
      · have hgmem : g i ∈ B.filter fun v => f i < v := Finset.mem_filter.mpr ⟨hgiB, hlt⟩
        rw [← h, Finset.mem_filter] at hgmem
        exact lt_irrefl _ hgmem.2
    have hclt := Finset.card_lt_card hsub
    omega
  · exact heq
  · exfalso
    have hsub : (B.filter fun v => f i < v) ⊂ (B.filter fun v => g i < v) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv => ?_, fun h => ?_⟩
      · rw [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, lt_trans hgt hv.2⟩
      · have hfmem : f i ∈ B.filter fun v => g i < v := Finset.mem_filter.mpr ⟨hfiB, hgt⟩
        rw [← h, Finset.mem_filter] at hfmem
        exact lt_irrefl _ hfmem.2
    have hclt := Finset.card_lt_card hsub
    omega

private lemma heightMass_two_le (m h : ℕ) :
    heightMass 2 m h ≤ ((h : ℝ) ^ 2) ^ m / (m.factorial : ℝ) := by
  classical
  cases h with
  | zero =>
    cases m with
    | zero =>
      have hfilt : (Finset.univ.filter fun p : Orders 2 0 =>
          chainLength p Finset.univ = 0).card = 1 := by
        rw [Finset.filter_eq_self.mpr fun p _ => by
          rw [show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, chainLength_empty],
          Finset.card_univ, card_orders]
        norm_num
      unfold heightMass
      rw [hfilt, card_orders]
      norm_num
    | succ m =>
      have h0 : (Finset.univ.filter fun p : Orders 2 (m + 1) =>
          chainLength p Finset.univ = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _
        have hpos := one_le_chainLength_of_nonempty p (⟨0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (m + 1))).Nonempty)
        omega
      unfold heightMass
      rw [h0]
      simp
  | succ h =>
    let pairOf (π₀ π₁ : Equiv.Perm (Fin m)) : Orders 2 m := fun a => if a = 0 then π₀ else π₁
    have hord_equiv : Fintype.card (Orders 2 m) =
        Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) := by
      simp [Fintype.card_perm, Fintype.card_fin, sq]
    have hcard_split : (Finset.univ.filter fun p : Orders 2 m =>
        chainLength p Finset.univ = h + 1).card =
        ∑ π₀ : Equiv.Perm (Fin m), (Finset.univ.filter fun π₁ : Equiv.Perm (Fin m) =>
          chainLength (pairOf π₀ π₁) Finset.univ = h + 1).card := by
      have hbij : (Finset.univ.filter fun p : Orders 2 m => chainLength p Finset.univ = h + 1).card =
          (Finset.univ.filter fun q : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) =>
            chainLength (pairOf q.1 q.2) Finset.univ = h + 1).card := by
        refine Finset.card_bij (fun p _ => (p 0, p 1)) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp ⊢
          have hpeq : pairOf (p 0) (p 1) = p := by
            funext a; fin_cases a <;> rfl
          exact ⟨Finset.mem_univ _, by rw [hpeq]; exact hp.2⟩
        · intro p₁ _ p₂ _ heq
          funext a
          fin_cases a
          · exact congrArg Prod.fst heq
          · exact congrArg Prod.snd heq
        · intro ⟨π₀, π₁⟩ hq
          rw [Finset.mem_filter] at hq
          refine ⟨pairOf π₀ π₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, rfl⟩
      rw [hbij]
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (s := Finset.univ.filter fun q : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) =>
          chainLength (pairOf q.1 q.2) Finset.univ = h + 1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun π₀ _ => ?_
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro ⟨q₀, q₁⟩ hq
        rw [Finset.mem_filter, Finset.mem_filter] at hq
        rcases hq with ⟨hq1, hq2⟩
        dsimp only at hq2
        subst hq2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1.2⟩
      · intro ⟨a₀, a₁⟩ ha ⟨b₀, b₁⟩ hb heq
        rw [Finset.mem_filter] at ha hb
        dsimp only at ha hb heq
        exact Prod.ext (ha.2.trans hb.2.symm) heq
      · intro π₁ hπ₁
        rw [Finset.mem_filter] at hπ₁
        exact ⟨(π₀, π₁), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ₁.2⟩, rfl⟩, rfl⟩
    have hfib_le : ∀ π₀ : Equiv.Perm (Fin m),
        (Finset.univ.filter fun π₁ : Equiv.Perm (Fin m) =>
          chainLength (pairOf π₀ π₁) Finset.univ = h + 1).card ≤ ((h + 1) ^ 2) ^ m := by
      intro π₀
      let Sπ := Finset.univ.filter fun π₁ : Equiv.Perm (Fin m) =>
        chainLength (pairOf π₀ π₁) Finset.univ = h + 1
      let col (π₁ : Equiv.Perm (Fin m)) (i : Fin m) : Fin (h + 1) :=
        if hlt : depth (pairOf π₀ π₁) i - 1 < h + 1 then
          ⟨depth (pairOf π₀ π₁) i - 1, hlt⟩
        else ⟨0, Nat.succ_pos h⟩
      have hcol_val : ∀ π₁ ∈ Sπ, ∀ i : Fin m,
          (col π₁ i).val + 1 = depth (pairOf π₀ π₁) i := by
        intro π₁ hπ₁ i
        have hcl : chainLength (pairOf π₀ π₁) Finset.univ = h + 1 := (Finset.mem_filter.mp hπ₁).2
        have h1 := depth_pos (pairOf π₀ π₁) i
        have h2 := depth_le_chainLength_univ (pairOf π₀ π₁) i
        have hlt : depth (pairOf π₀ π₁) i - 1 < h + 1 := by omega
        simp only [col, dif_pos hlt]
        omega
      let Φ (π₁ : Equiv.Perm (Fin m)) : (Fin m → Fin (h + 1)) × (Fin m → Fin (h + 1)) :=
        (col π₁, fun v => col π₁ (π₁.symm v))
      have hΦ_inj : Set.InjOn Φ (Sπ : Set (Equiv.Perm (Fin m))) := by
        intro π₁ hπ₁ π₂ hπ₂ heq
        have hcol_eq : col π₁ = col π₂ := congrArg Prod.fst heq
        have hd_eq : (fun v => col π₁ (π₁.symm v)) = (fun v => col π₂ (π₂.symm v)) :=
          congrArg Prod.snd heq
        refine Equiv.ext fun i => ?_
        let c := col π₁ i
        let A : Finset (Fin m) := Finset.univ.filter fun j => col π₁ j = c
        let B : Finset (Fin m) := Finset.univ.filter fun v => col π₁ (π₁.symm v) = c
        have hA_eq : A = Finset.univ.filter fun j => col π₂ j = c := by
          ext j; simp [A, hcol_eq]
        have hB_eq : B = Finset.univ.filter fun v => col π₂ (π₂.symm v) = c := by
          ext v
          have hdv : col π₁ (π₁.symm v) = col π₂ (π₂.symm v) := congrFun hd_eq v
          simp [B, hdv]
        have himg1 : A.image π₁ = B := by
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
          constructor
          · rintro ⟨j, hj, rfl⟩; simpa using hj
          · intro hv; exact ⟨π₁.symm v, hv, π₁.apply_symm_apply v⟩
        have himg2 : A.image π₂ = B := by
          rw [hA_eq, hB_eq]
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; simpa using hj
          · intro hv; exact ⟨π₂.symm v, hv, π₂.apply_symm_apply v⟩
        have hanti1 : ∀ a ∈ A, ∀ b ∈ A, π₀ a < π₀ b → π₁ b < π₁ a := by
          intro a ha b hb hlt0
          rw [Finset.mem_filter] at ha hb
          have hc_eq : col π₁ a = col π₁ b := ha.2.trans hb.2.symm
          have hdep : depth (pairOf π₀ π₁) a = depth (pairOf π₀ π₁) b := by
            have ha1 := hcol_val π₁ hπ₁ a
            have hb1 := hcol_val π₁ hπ₁ b
            have hv := congrArg Fin.val hc_eq
            omega
          have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hlt0
          rcases lt_trichotomy (π₁ a) (π₁ b) with hlt1 | heq1 | hgt1
          · exfalso
            have hprec : Precedes (pairOf π₀ π₁) a b := ⟨hne, fun idx => by
              fin_cases idx
              · exact hlt0
              · exact hlt1⟩
            have hdl := depth_lt_of_precedes (by norm_num : 0 < 2) hprec
            omega
          · exfalso; exact hne (π₁.injective heq1)
          · exact hgt1
        have hanti2 : ∀ a ∈ A, ∀ b ∈ A, π₀ a < π₀ b → π₂ b < π₂ a := by
          intro a ha b hb hlt0
          rw [hA_eq, Finset.mem_filter] at ha hb
          have hc_eq : col π₂ a = col π₂ b := ha.2.trans hb.2.symm
          have hdep : depth (pairOf π₀ π₂) a = depth (pairOf π₀ π₂) b := by
            have ha1 := hcol_val π₂ hπ₂ a
            have hb1 := hcol_val π₂ hπ₂ b
            have hv := congrArg Fin.val hc_eq
            omega
          have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hlt0
          rcases lt_trichotomy (π₂ a) (π₂ b) with hlt2 | heq2 | hgt2
          · exfalso
            have hprec : Precedes (pairOf π₀ π₂) a b := ⟨hne, fun idx => by
              fin_cases idx
              · exact hlt0
              · exact hlt2⟩
            have hdl := depth_lt_of_precedes (by norm_num : 0 < 2) hprec
            omega
          · exfalso; exact hne (π₂.injective heq2)
          · exact hgt2
        have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        exact antitone_on_eq_of_image_eq π₀ A B π₁ π₂ himg1 himg2 hanti1 hanti2 hiA
      have hcard_le := Finset.card_le_card_of_injOn Φ (fun _ _ => Finset.mem_univ _) hΦ_inj
      simpa [Sπ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq, mul_pow] using hcard_le
    unfold heightMass
    have hnum_le : ((Finset.univ.filter fun p : Orders 2 m =>
        chainLength p Finset.univ = h + 1).card : ℝ) ≤
        (m.factorial : ℝ) * (((h + 1 : ℕ) : ℝ) ^ 2) ^ m := by
      have hsum_le : (Finset.univ.filter fun p : Orders 2 m =>
          chainLength p Finset.univ = h + 1).card ≤ m.factorial * ((h + 1) ^ 2) ^ m := by
        rw [hcard_split]
        calc ∑ π₀ : Equiv.Perm (Fin m),
              (Finset.univ.filter fun π₁ : Equiv.Perm (Fin m) =>
                chainLength (pairOf π₀ π₁) Finset.univ = h + 1).card
            ≤ ∑ _π₀ : Equiv.Perm (Fin m), ((h + 1) ^ 2) ^ m :=
              Finset.sum_le_sum fun π₀ _ => hfib_le π₀
          _ = m.factorial * ((h + 1) ^ 2) ^ m := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                smul_eq_mul]
      exact_mod_cast hsum_le
    rw [card_orders]
    push_cast at hnum_le ⊢
    have hm_pos : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    calc ((Finset.univ.filter fun p : Orders 2 m =>
            chainLength p Finset.univ = h + 1).card : ℝ) / ((m.factorial : ℝ) ^ 2)
        ≤ ((m.factorial : ℝ) * (((h : ℝ) + 1) ^ 2) ^ m) / ((m.factorial : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (((h : ℝ) + 1) ^ 2) ^ m / (m.factorial : ℝ) := by
          rw [sq]
          field_simp [hm_pos]

private lemma summable_heightMass (k : ℕ) :
    Summable (fun m : ℕ => heightMass 2 m (k - 1)) := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => heightMass_two_le m (k - 1))
    (Real.summable_pow_div_factorial (((k - 1 : ℕ) : ℝ) ^ 2))
  unfold heightMass
  positivity

private noncomputable def harmonic (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1)

private lemma harmonic_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ harmonic n ∧ harmonic n ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [harmonic, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
        div_one, Nat.cast_one, Real.log_one, add_zero, le_refl, and_true]
      have h2 : Real.log (2 : ℝ) ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      norm_num at h2 ⊢
      exact h2
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      rcases ih hm1 with ⟨ih_lo, ih_hi⟩
      have hharm : harmonic (m + 2) = harmonic (m + 1) + 1 / ((m + 1 : ℕ) + 1 : ℝ) := by
        simp only [harmonic, Finset.sum_range_succ]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hlog_step_lo : 1 / (((m + 1 : ℕ) : ℝ) + 1) ≤
          Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm2_pos)
        rw [Real.log_div hm_pos.ne' hm2_pos.ne'] at h
        have halg : ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) - 1 =
            -(1 / (((m + 1 : ℕ) : ℝ) + 1)) := by
          field_simp [hm2_pos.ne']
          ring
        linarith
      have hlog_step_hi : Real.log (((m + 1 : ℕ) : ℝ) + 2) - Real.log (((m + 1 : ℕ) : ℝ) + 1) ≤
          1 / (((m + 1 : ℕ) : ℝ) + 1) := by
        have hm3_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 2 := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hm3_pos hm2_pos)
        rw [Real.log_div hm3_pos.ne' hm2_pos.ne'] at h
        have halg : (((m + 1 : ℕ) : ℝ) + 2) / (((m + 1 : ℕ) : ℝ) + 1) - 1 =
            1 / (((m + 1 : ℕ) : ℝ) + 1) := by
          field_simp [hm2_pos.ne']
          ring
        linarith
      rw [hharm]
      push_cast at ih_lo ih_hi hlog_step_lo hlog_step_hi ⊢
      have h21 : (m : ℝ) + 1 + 1 + 1 = (m : ℝ) + 1 + 2 := by ring
      rw [h21]
      constructor <;> linarith

private lemma tendsto_harmonic_div_log :
    Tendsto (fun n : ℕ => harmonic n / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog_inv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  have hupper : Tendsto (fun n : ℕ => 1 + (Real.log (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hlog_inv
  have h1_inv : Tendsto (fun n : ℕ => (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlog_1p : Tendsto (fun n : ℕ => Real.log ((1 : ℝ) + (n : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have hcomp := hcont.tendsto.comp h1_inv
    simpa [Function.comp_def, Real.log_one] using hcomp
  have hlower : Tendsto (fun n : ℕ => 1 + Real.log ((1 : ℝ) + (n : ℝ)⁻¹) * (Real.log (n : ℝ))⁻¹)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hlog_1p.mul hlog_inv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlo := (harmonic_bounds hn1).1
    have hlog_split : Real.log ((n : ℝ) + 1) = Real.log (n : ℝ) + Real.log ((1 : ℝ) + (n : ℝ)⁻¹) := by
      have hmul : (n : ℝ) + 1 = (n : ℝ) * ((1 : ℝ) + (n : ℝ)⁻¹) := by
        field_simp [hn_pos.ne']
      rw [hmul, Real.log_mul hn_pos.ne' (by positivity)]
    rw [hlog_split] at hlo
    calc 1 + Real.log ((1 : ℝ) + (n : ℝ)⁻¹) * (Real.log (n : ℝ))⁻¹
        = (Real.log (n : ℝ) + Real.log ((1 : ℝ) + (n : ℝ)⁻¹)) / Real.log (n : ℝ) := by
          field_simp [hlog_pos.ne']
      _ ≤ harmonic n / Real.log (n : ℝ) := div_le_div_of_nonneg_right hlo hlog_pos.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hhi := (harmonic_bounds hn1).2
    calc harmonic n / Real.log (n : ℝ)
        ≤ (1 + Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hhi hlog_pos.le
      _ = 1 + (Real.log (n : ℝ))⁻¹ := by
          field_simp [hlog_pos.ne']
          ring

private lemma part3_asymptotic (k : ℕ) (hk : 0 < k) :
    Summable (fun m : ℕ => heightMass 2 m (k - 1)) ∧
      Tendsto (fun n : ℕ => layerMean 2 n k / Real.log n) atTop (𝓝 (layerConstant k)) := by
  have hsumm := summable_heightMass k
  refine ⟨hsumm, ?_⟩
  let a : ℕ → ℝ := fun j => ∑ m ∈ Finset.range (j + 1), heightMass 2 m (k - 1)
  let L : ℝ := layerConstant k
  have ha_tendsto : Tendsto a atTop (𝓝 L) := by
    have ht := hsumm.hasSum.tendsto_sum_nat
    exact ht.comp (tendsto_add_atTop_nat 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  rcases (Metric.tendsto_atTop.mp ha_tendsto) (ε / 4) hε4 with ⟨N, hN⟩
  let C_head : ℝ := ∑ j ∈ Finset.range N, |a j - L| / ((j : ℝ) + 1)
  have hC_nn : 0 ≤ C_head := Finset.sum_nonneg fun j _ => by positivity
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC_tend : Tendsto (fun n : ℕ => C_head / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hH_tend := tendsto_harmonic_div_log
  have hL_tend : Tendsto (fun n : ℕ => |L| * |harmonic n / Real.log (n : ℝ) - 1|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ => |harmonic n / Real.log (n : ℝ) - 1|) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by
        simpa [sub_self] using hH_tend.sub (tendsto_const_nhds (x := (1 : ℝ))))
    simpa using tendsto_const_nhds.mul hsub
  rcases (Metric.tendsto_atTop.mp hC_tend) (ε / 4) hε4 with ⟨N₁, hN₁⟩
  rcases (Metric.tendsto_atTop.mp hH_tend) 1 one_pos with ⟨N₂, hN₂⟩
  rcases (Metric.tendsto_atTop.mp hL_tend) (ε / 4) hε4 with ⟨N₃, hN₃⟩
  refine ⟨max 2 (max N (max N₁ (max N₂ N₃))), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn2' : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hrec := part2_recurrence n k hk
  have hsplit_eq : layerMean 2 n k / Real.log (n : ℝ) - L =
      (∑ j ∈ Finset.range n, (a j - L) / ((j : ℝ) + 1)) / Real.log (n : ℝ) +
        L * (harmonic n / Real.log (n : ℝ) - 1) := by
    rw [hrec]
    change (∑ j ∈ Finset.range n, a j / ((j : ℝ) + 1)) / Real.log (n : ℝ) - L = _
    simp_rw [sub_div]
    rw [Finset.sum_sub_distrib, sub_div]
    have hLsum : (∑ j ∈ Finset.range n, L / ((j : ℝ) + 1)) = L * harmonic n := by
      simp only [harmonic, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hLsum]
    field_simp [hlog_pos.ne']
    ring
  have hsum_abs : |∑ j ∈ Finset.range n, (a j - L) / ((j : ℝ) + 1)| ≤
      C_head + (ε / 4) * harmonic n := by
    calc |∑ j ∈ Finset.range n, (a j - L) / ((j : ℝ) + 1)|
        ≤ ∑ j ∈ Finset.range n, |(a j - L) / ((j : ℝ) + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range n, |a j - L| / ((j : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_div, abs_of_pos (show (0 : ℝ) < (j : ℝ) + 1 by positivity)]
      _ = ∑ j ∈ Finset.range N, |a j - L| / ((j : ℝ) + 1) +
            ∑ j ∈ Finset.Ico N n, |a j - L| / ((j : ℝ) + 1) :=
          (Finset.sum_range_add_sum_Ico _ hnN).symm
      _ ≤ C_head + ∑ j ∈ Finset.Ico N n, (ε / 4) / ((j : ℝ) + 1) := by
          refine add_le_add (le_refl _) (Finset.sum_le_sum fun j hj => ?_)
          have hjN : N ≤ j := (Finset.mem_Ico.mp hj).1
          have haj : |a j - L| < ε / 4 := by
            simpa [Real.dist_eq] using hN j hjN
          exact div_le_div_of_nonneg_right haj.le (by positivity)
      _ ≤ C_head + ∑ j ∈ Finset.range n, (ε / 4) / ((j : ℝ) + 1) := by
          refine add_le_add (le_refl _) (Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun _ _ _ => by positivity))
      _ = C_head + (ε / 4) * harmonic n := by
          simp only [harmonic, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have h1_lt : C_head / Real.log (n : ℝ) < ε / 4 := by
    have h := hN₁ n hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC_nn hlog_pos.le)] at h
    exact h
  have hH_lt : harmonic n / Real.log (n : ℝ) < 2 := by
    have h := hN₂ n hn2'
    rw [Real.dist_eq] at h
    linarith [abs_lt.mp h]
  have h2_lt : (ε / 4) * (harmonic n / Real.log (n : ℝ)) < ε / 2 := by
    calc (ε / 4) * (harmonic n / Real.log (n : ℝ))
        < (ε / 4) * 2 := mul_lt_mul_of_pos_left hH_lt hε4
      _ = ε / 2 := by ring
  have h3_lt : |L * (harmonic n / Real.log (n : ℝ) - 1)| < ε / 4 := by
    have h := hN₃ n hn3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    simpa [abs_mul] using h
  rw [Real.dist_eq, hsplit_eq]
  calc |(∑ j ∈ Finset.range n, (a j - L) / ((j : ℝ) + 1)) / Real.log (n : ℝ) +
          L * (harmonic n / Real.log (n : ℝ) - 1)|
      ≤ |(∑ j ∈ Finset.range n, (a j - L) / ((j : ℝ) + 1)) / Real.log (n : ℝ)| +
          |L * (harmonic n / Real.log (n : ℝ) - 1)| := abs_add_le _ _
    _ = |∑ j ∈ Finset.range n, (a j - L) / ((j : ℝ) + 1)| / Real.log (n : ℝ) +
          |L * (harmonic n / Real.log (n : ℝ) - 1)| := by
          rw [abs_div, abs_of_pos hlog_pos]
    _ ≤ (C_head + (ε / 4) * harmonic n) / Real.log (n : ℝ) +
          |L * (harmonic n / Real.log (n : ℝ) - 1)| :=
          add_le_add (div_le_div_of_nonneg_right hsum_abs hlog_pos.le) (le_refl _)
    _ = C_head / Real.log (n : ℝ) + (ε / 4) * (harmonic n / Real.log (n : ℝ)) +
          |L * (harmonic n / Real.log (n : ℝ) - 1)| := by ring
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

/-! ### Section 5: Part 4 — Exact values `layerConstant 1 = 1` and `layerConstant 2 = exp 1 - 1` -/

private lemma layerConstant_one : layerConstant 1 = 1 := by
  unfold layerConstant
  have h0 : heightMass 2 0 0 = 1 := by
    have hfilt : (Finset.univ.filter fun p : Orders 2 0 =>
        chainLength p Finset.univ = 0).card = 1 := by
      rw [Finset.filter_eq_self.mpr fun p _ => by
        rw [show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, chainLength_empty],
        Finset.card_univ, card_orders]
      norm_num
    unfold heightMass
    rw [hfilt, card_orders]
    norm_num
  have hsucc : ∀ m : ℕ, heightMass 2 (m + 1) 0 = 0 := by
    intro m
    have hfilt : (Finset.univ.filter fun p : Orders 2 (m + 1) =>
        chainLength p Finset.univ = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      have hpos := one_le_chainLength_of_nonempty p
        (⟨0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (m + 1))).Nonempty)
      omega
    unfold heightMass
    rw [hfilt]
    simp
  have hts : (∑' m : ℕ, heightMass 2 m (1 - 1)) = heightMass 2 0 0 := by
    refine tsum_eq_single 0 fun m hm => ?_
    cases m with
    | zero => exact absurd rfl hm
    | succ m => exact hsucc m
  rw [hts, h0]

private lemma chainLength_two_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (π₀ π₁ : Equiv.Perm (Fin m)) :
    chainLength (fun a : Fin 2 => if a = 0 then π₀ else π₁) Finset.univ = 1 ↔
      π₁ = Fin.revPerm * π₀ := by
  let p : Orders 2 m := fun a => if a = 0 then π₀ else π₁
  have hp0 : p 0 = π₀ := rfl
  have hp1 : p 1 = π₁ := rfl
  have hno2 : (chainLength p Finset.univ = 1) ↔
      (∀ i j : Fin m, ¬ Precedes p i j) := by
    constructor
    · intro h i j hprec
      have h2le : 2 ≤ chainLength p Finset.univ := by
        have hch : ∀ a ∈ ({i, j} : Finset (Fin m)), ∀ b ∈ ({i, j} : Finset (Fin m)),
            a ≠ b → Precedes p a b ∨ Precedes p b a := by
          intro a ha b hb hab
          rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl hprec
          · exact Or.inr hprec
          · exact absurd rfl hab
        have hle := le_chainLength_of_isChain p (Finset.subset_univ {i, j}) hch
        rw [Finset.card_pair hprec.1] at hle
        exact hle
      omega
    · intro hno
      have hle1 : chainLength p Finset.univ ≤ 1 := by
        obtain ⟨T, hTF, hTcard⟩ := exists_max_chain p Finset.univ
        rw [← hTcard]
        rw [Finset.mem_filter] at hTF
        by_contra! hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        rcases hTF.2 a ha b hb hab with h1 | h2
        · exact hno a b h1
        · exact hno b a h2
      have hge1 : 1 ≤ chainLength p Finset.univ := by
        have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        exact one_le_chainLength_of_nonempty p hne
      omega
  rw [hno2]
  have hrev_lt : ∀ x y : Fin m, Fin.revPerm x < Fin.revPerm y ↔ y < x := fun x y => by
    simp [Fin.revPerm, Fin.rev_lt_rev]
  constructor
  · intro hno
    symm
    refine perm_eq_of_lt_iff fun i j => ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hrev_lt]
    constructor
    · intro h0
      have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ h0
      rcases lt_trichotomy (π₁ i) (π₁ j) with hlt | heq | hgt
      · exact hlt
      · exact absurd (π₁.injective heq).symm hne
      · exfalso
        exact hno j i ⟨hne, fun a => by
          dsimp [p]
          fin_cases a <;> simp [h0, hgt]⟩
    · intro h1
      have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ h1
      rcases lt_trichotomy (π₀ j) (π₀ i) with hlt | heq | hgt
      · exact hlt
      · exact absurd (π₀.injective heq).symm hne
      · exfalso
        exact hno i j ⟨hne, fun a => by
          dsimp [p]
          fin_cases a <;> simp [hgt, h1]⟩
  · rintro rfl i j ⟨hne, hlt⟩
    have h0 : π₀ i < π₀ j := by simpa [hp0] using hlt 0
    have h1 : (Fin.revPerm (n := m) * π₀) i < (Fin.revPerm (n := m) * π₀) j := by
      simpa [hp1] using hlt 1
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hrev_lt] at h1
    exact lt_asymm h0 h1

private lemma layerConstant_two : layerConstant 2 = Real.exp 1 - 1 := by
  unfold layerConstant
  have h0 : heightMass 2 0 1 = 0 := by
    have hfilt : (Finset.univ.filter fun p : Orders 2 0 =>
        chainLength p Finset.univ = 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      have he : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
      rw [he, chainLength_empty]
      norm_num
    unfold heightMass
    rw [hfilt]
    simp
  have hsucc : ∀ m : ℕ, heightMass 2 (m + 1) 1 = 1 / ((m + 1).factorial : ℝ) := by
    intro m
    let pairOf (π₀ π₁ : Equiv.Perm (Fin (m + 1))) : Orders 2 (m + 1) :=
      fun a => if a = 0 then π₀ else π₁
    have hcard : (Finset.univ.filter fun p : Orders 2 (m + 1) =>
        chainLength p Finset.univ = 1).card = (m + 1).factorial := by
      have hbij : (Finset.univ.filter fun p : Orders 2 (m + 1) =>
          chainLength p Finset.univ = 1).card =
          (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))).card := by
        refine Finset.card_bij (fun p _ => p 0) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h0eq
          rw [Finset.mem_filter] at hp₁ hp₂
          have h1 := (chainLength_two_eq_one_iff (Nat.succ_pos m) (p₁ 0) (p₁ 1)).mp
            (by convert hp₁.2 using 2; funext a; fin_cases a <;> rfl)
          have h2 := (chainLength_two_eq_one_iff (Nat.succ_pos m) (p₂ 0) (p₂ 1)).mp
            (by convert hp₂.2 using 2; funext a; fin_cases a <;> rfl)
          funext a
          fin_cases a
          · exact h0eq
          · change p₁ 1 = p₂ 1
            rw [h1, h2, h0eq]
        · intro π₀ _
          refine ⟨pairOf π₀ (Fin.revPerm * π₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          exact (chainLength_two_eq_one_iff (Nat.succ_pos m) π₀ (Fin.revPerm * π₀)).mpr rfl
      rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    unfold heightMass
    rw [hcard, card_orders]
    push_cast
    have hm_pos : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [sq]
    field_simp [hm_pos]
  have hexp1 : Real.exp 1 = ∑' m : ℕ, 1 / (m.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp
  have htsum_split := (Real.summable_pow_div_factorial (1 : ℝ)).tsum_eq_zero_add
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_pow, one_div] at hexp1 htsum_split
  have htsum_eq : (∑' m : ℕ, heightMass 2 m (2 - 1)) =
      heightMass 2 0 1 + ∑' m : ℕ, heightMass 2 (m + 1) 1 := by
    exact (summable_heightMass 2).tsum_eq_zero_add
  have hterm : (∑' m : ℕ, heightMass 2 (m + 1) 1) =
      ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ := by
    refine tsum_congr fun m => ?_
    rw [hsucc m, one_div]
  rw [htsum_eq, h0, zero_add, hterm]
  have h1 : Real.exp 1 = 1 + ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ := by
    rw [hexp1]
    simpa [one_div] using htsum_split
  linarith

theorem solution : type_of% @OMA.S_mo_143611.main := by
  refine ⟨?_, ?_, ?_, layerConstant_one, layerConstant_two⟩
  · intro d n k hd hk
    exact part1_layerMean d n k hd hk
  · intro n k hk
    exact part2_recurrence n k hk
  · intro k hk
    exact part3_asymptotic k hk

end Mo143611Proof

theorem OMA.solution : type_of% @OMA.S_mo_143611.main :=
  Mo143611Proof.solution

