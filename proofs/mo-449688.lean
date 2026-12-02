import OMAStatements.S_mo_449688

open scoped BigOperators
open Finset Polynomial Complex
open OMA.S_mo_449688

namespace OMA.WeightedLah

/-- The continuants for the homogenized partition polynomials, with the factor for the
first block and the factorial normalization removed. -/
private noncomputable def cont (a b : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X + C (a + b)
  | k + 2 => (C ((k + 2 : ℂ)⁻¹) * X + C (a + b)) * cont a b (k + 1) -
      C (a * b) * cont a b k

/-- The continued fraction preserves the lower bound on the imaginary part of its ratios. -/
private lemma pivot_im {x r : ℂ} (hx : 0 < x.im) (hr : x.im ≤ r.im) :
    ((x ^ 2 + 1) / r).im < x.im := by
  have hr' : 0 < r.im := lt_of_lt_of_le hx hr
  have hne : r ≠ 0 := by rintro rfl; simp at hr'
  have hnorm := Complex.normSq_pos.mpr hne
  rw [Complex.div_im, ← sub_div, div_lt_iff₀ hnorm, Complex.normSq_apply]
  simp only [pow_two, Complex.add_im, Complex.add_re, Complex.one_im, Complex.one_re,
    Complex.mul_im, Complex.mul_re, add_zero]
  have h₁ := mul_nonneg hx.le (sq_nonneg (r.re - x.re))
  have h₂ := mul_nonneg (sub_nonneg.mpr hr)
    (add_nonneg (mul_nonneg hx.le hr'.le) (sq_nonneg x.re))
  nlinarith only [h₁, h₂, hr']

private lemma eval_cont_steps {a b x t : ℂ} (hs : a + b = 2 * x)
    (hp : a * b = x ^ 2 + 1) (hx : 0 < x.im) (ht : 0 ≤ t.im) (k : ℕ) :
    (cont a b k).eval t ≠ 0 ∧
    x.im ≤ ((cont a b (k + 1)).eval t / (cont a b k).eval t).im := by
  induction k with
  | zero =>
    simp only [cont, eval_one, ne_eq, one_ne_zero, not_false_eq_true, eval_add, eval_X,
      eval_C, div_one, true_and, hs, Complex.add_im, Complex.mul_im, show (2 : ℂ).re = 2 by norm_num,
      show (2 : ℂ).im = 0 by norm_num, zero_mul, add_zero]
    linarith
  | succ k ih =>
    obtain ⟨hk, hr⟩ := ih
    let r := (cont a b (k + 1)).eval t / (cont a b k).eval t
    have hr0 : r ≠ 0 := by
      intro h
      change x.im ≤ r.im at hr
      rw [h, Complex.zero_im] at hr
      linarith
    have hk1 : (cont a b (k + 1)).eval t ≠ 0 := (div_ne_zero_iff.mp hr0).1
    refine ⟨hk1, ?_⟩
    have he : (cont a b (k + 2)).eval t / (cont a b (k + 1)).eval t =
        (k + 2 : ℂ)⁻¹ * t + 2 * x - (x ^ 2 + 1) / r := by
      simp only [cont, eval_sub, eval_mul, eval_add, eval_C, eval_X, hs, hp]
      dsimp only [r]
      field_simp
    rw [he]
    have hcast : (k + 2 : ℂ)⁻¹ = ((↑(((k : ℝ) + 2)⁻¹) : ℂ)) := by push_cast; rfl
    rw [hcast]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num, zero_mul, add_zero]
    have hnon := mul_nonneg (by positivity : 0 ≤ ((k : ℝ) + 2)⁻¹) ht
    have hbound := pivot_im (x := x) (r := r) hx hr
    linarith only [hbound, hnon]

private lemma natDegree_cont (a b : ℂ) (k : ℕ) : (cont a b k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cont]
  | one => exact natDegree_X_add_C _
  | more k ih0 ih1 =>
    have hc : (k + 2 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show k + 2 ≠ 0 by omega))
    have hlin : (C ((k + 2 : ℂ)⁻¹) * X + C (a + b)).natDegree = 1 := by
      apply (natDegree_add_eq_left_of_natDegree_lt ?_).trans
      · rw [natDegree_C_mul_X _ hc]
      · rw [natDegree_C, natDegree_C_mul_X _ hc]
        decide
    have hleft : ((C ((k + 2 : ℂ)⁻¹) * X + C (a + b)) * cont a b (k + 1)).natDegree = k + 2 := by
      rw [natDegree_mul, hlin, ih1]
      · omega
      · exact ne_zero_of_natDegree_gt (n := 0) (by rw [hlin]; decide)
      · exact ne_zero_of_natDegree_gt (n := 0) (by rw [ih1]; omega)
    have hright : (C (a * b) * cont a b k).natDegree ≤ k := by
      exact (natDegree_C_mul_le _ _).trans_eq ih0
    rw [cont, natDegree_sub_eq_left_of_natDegree_lt, hleft]
    omega

private lemma derivative_roots_lower {p : ℂ[X]} (hp : 0 < p.natDegree)
    (hr : p.rootSet ℂ ⊆ {z : ℂ | z.im < 0}) :
    p.derivative.rootSet ℂ ⊆ {z : ℂ | z.im < 0} := by
  have hc : Convex ℝ {z : ℂ | z.im < 0} :=
    convex_halfSpace_lt (Complex.imLm.isLinear) 0
  exact (rootSet_derivative_subset_convexHull_rootSet
    (natDegree_pos_iff_degree_pos.mp hp)).trans (convexHull_min hr hc)

/-- Successive derivatives retain their roots in the open lower half-plane. -/
private lemma coeff_nonzero_of_lower {p : ℂ[X]} (hp : p ≠ 0)
    (hr : p.rootSet ℂ ⊆ {z : ℂ | z.im < 0}) {m : ℕ} (hm : m ≤ p.natDegree) :
    p.coeff m ≠ 0 := by
  induction m generalizing p with
  | zero =>
    intro h
    have hz : (0 : ℂ) ∈ p.rootSet ℂ := by
      rw [mem_rootSet, coe_aeval_eq_eval, ← coeff_zero_eq_eval_zero]
      exact ⟨hp, h⟩
    simpa using hr hz
  | succ m ih =>
    have hpos : 0 < p.natDegree := by omega
    have hd : m ≤ p.derivative.natDegree := by rw [natDegree_derivative]; omega
    have hn := ih (derivative_ne_zero.mpr hpos.ne') (derivative_roots_lower hpos hr) hd
    intro h
    exact hn (by simp [coeff_derivative, h])

private lemma cont_coeff_ne {a b x : ℂ} (hs : a + b = 2 * x) (hp : a * b = x ^ 2 + 1)
    (hx : 0 < x.im) {n m : ℕ} (hm : m ≤ n) : (cont a b n).coeff m ≠ 0 := by
  have hne : cont a b n ≠ 0 := by
    intro h
    exact (eval_cont_steps hs hp hx (t := 0) (by simp) n).1 (by rw [h, eval_zero])
  apply coeff_nonzero_of_lower hne
  · intro t ht
    change t.im < 0
    rw [mem_rootSet, coe_aeval_eq_eval] at ht
    by_contra! h
    exact (eval_cont_steps hs hp hx h n).1 ht.2
  · rwa [natDegree_cont]

section Counting

variable {α : Type*} [LinearOrder α]

private def Good (U : Finset α) (S : Finset (List α)) : Prop :=
  (∀ l ∈ S, l ≠ [] ∧ l.Nodup) ∧
  (∀ l ∈ S, ∀ k ∈ S, l ≠ k → ∀ i ∈ l, i ∉ k) ∧
  (∀ i, i ∈ U ↔ ∃ l ∈ S, i ∈ l)

private def listsOn (U : Finset α) : Finset (List α) :=
  ⟨U.val.lists, Multiset.lists_nodup_finset U⟩

private lemma mem_listsOn {U : Finset α} {l : List α} :
    l ∈ listsOn U ↔ l.Nodup ∧ l.toFinset = U := by
  change l ∈ U.val.lists ↔ _
  rw [Multiset.mem_lists_iff]
  constructor
  · intro h
    have hd : l.Nodup := by simpa [h] using U.nodup
    refine ⟨hd, Finset.ext fun a => ?_⟩
    rw [List.mem_toFinset, ← Finset.mem_val, h]
    rfl
  · rintro ⟨hd, rfl⟩
    exact Multiset.dedup_eq_self.mpr (Multiset.coe_nodup.mpr hd)

omit [LinearOrder α] in
private lemma card_listsOn (U : Finset α) : (listsOn U).card = U.card.factorial := by
  change U.val.lists.card = _
  rw [← U.coe_toList, Multiset.lists_coe, Multiset.coe_card, List.length_permutations,
    Finset.length_toList]

private noncomputable def parts (U : Finset α) : Finset (Finset (List α)) := by
  classical
  exact (U.powerset.biUnion listsOn).powerset.filter (Good U)

private lemma mem_parts {U : Finset α} {S : Finset (List α)} :
    S ∈ parts U ↔ Good U S := by
  classical
  simp only [parts, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h l hl
  apply mem_biUnion.mpr
  refine ⟨l.toFinset, mem_powerset.mpr ?_, mem_listsOn.mpr ⟨(h.1 _ hl).2, rfl⟩⟩
  intro i hi
  exact (h.2.2 i).mpr ⟨l, hl, List.mem_toFinset.mp hi⟩

private def bweight (l : List α) : ℕ :=
  match l with
  | [] => 0
  | a :: t => (t.filter fun i => decide (i < a)).length

private lemma bweight_le (l : List α) : bweight l ≤ l.length - 1 := by
  cases l with
  | nil => simp [bweight]
  | cons a t => simpa [bweight] using List.length_filter_le (fun i => decide (i < a)) t

private noncomputable def blockTerm (a b : ℂ) (l : List α) : ℂ[X] :=
  X * C (a ^ bweight l * b ^ (l.length - 1 - bweight l))

private noncomputable def partTerm (a b : ℂ) (S : Finset (List α)) : ℂ[X] :=
  ∏ l ∈ S, blockTerm a b l

private noncomputable def gen (a b : ℂ) (U : Finset α) : ℂ[X] :=
  ∑ S ∈ parts U, partTerm a b S

private lemma gen_empty (a b : ℂ) : gen a b (∅ : Finset α) = 1 := by
  have hp : parts (∅ : Finset α) = {∅} := by
    ext S
    rw [mem_parts, mem_singleton]
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      cases l with
      | nil => exact (h.1 _ hl).1 rfl
      | cons i t =>
        exact (notMem_empty i) ((h.2.2 i).mpr ⟨_, hl, by simp⟩)
    · rintro rfl
      simp [Good]
  simp [gen, hp, partTerm]

private lemma good_insert {D B : Finset α} {l : List α} {S : Finset (List α)}
    (hl : l ∈ listsOn B) (hn : l ≠ []) (hS : Good D S) (hDB : Disjoint D B) :
    Good (D ∪ B) (insert l S) := by
  rcases mem_listsOn.mp hl with ⟨hnd, hto⟩
  have hs (i : α) (k : List α) (hk : k ∈ S) (hi : i ∈ k) : i ∈ D :=
    (hS.2.2 i).mpr ⟨k, hk, hi⟩
  have hb (i : α) : i ∈ B ↔ i ∈ l := by rw [← hto, List.mem_toFinset]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact ⟨hn, hnd⟩
    · exact hS.1 _ hk
  · intro k hk j hj hkj i hi hij
    rcases mem_insert.mp hk with he | hk
    · subst k
      rcases mem_insert.mp hj with he | hj
      · exact hkj he.symm
      · exact (Finset.disjoint_left.mp hDB (hs _ _ hj hij)) ((hb _).mpr hi)
    · rcases mem_insert.mp hj with he | hj
      · subst j
        exact (Finset.disjoint_left.mp hDB (hs _ _ hk hi)) ((hb _).mpr hij)
      · exact hS.2.1 _ hk _ hj hkj i hi hij
  · intro i
    simp only [mem_union, hS.2.2 i, hb i, mem_insert]
    aesop

private lemma good_erase {U : Finset α} {l : List α} {S : Finset (List α)}
    (h : Good U S) (hl : l ∈ S) :
    Good (U \ l.toFinset) (S.erase l) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact h.1 _ (mem_of_mem_erase hk)
  · intro k hk j hj
    exact h.2.1 _ (mem_of_mem_erase hk) _ (mem_of_mem_erase hj)
  · intro i
    simp only [mem_sdiff, List.mem_toFinset, h.2.2 i, mem_erase]
    constructor
    · rintro ⟨⟨k, hk, hi⟩, hin⟩
      exact ⟨k, ⟨by rintro rfl; contradiction, hk⟩, hi⟩
    · rintro ⟨k, ⟨hkl, hk⟩, hi⟩
      exact ⟨⟨k, hk, hi⟩, h.2.1 _ hk _ hl hkl i hi⟩

/-- Splitting off the block containing `x` leaves a partition of a subset of `U.erase x`. -/
private lemma gen_split (a b : ℂ) {U : Finset α} {x : α} (hx : x ∈ U) :
    gen a b U = ∑ D ∈ (U.erase x).powerset,
      (∑ l ∈ listsOn (U \ D), blockTerm a b l) * gen a b D := by
  classical
  simp only [gen]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => insert p.2.1 p.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨D, l, S⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    rcases hp with ⟨hD, hl, hS⟩
    have hD' : D ⊆ U := hD.trans (erase_subset _ _)
    have hxB : x ∈ U \ D := mem_sdiff.mpr ⟨hx, fun h => (mem_erase.mp (hD h)).1 rfl⟩
    have hnl : l ≠ [] := by
      intro h
      have he := (mem_listsOn.mp hl).2
      simp [h, ← he] at hxB
    apply mem_parts.mpr
    rw [← union_sdiff_of_subset hD']
    exact good_insert hl hnl (mem_parts.mp hS) disjoint_sdiff
  · rintro ⟨D, l, S⟩ hp ⟨E, k, T⟩ hq he
    simp only [mem_sigma, mem_powerset] at hp hq
    rcases hp with ⟨hD, hl, hS⟩
    rcases hq with ⟨hE, hk, hT⟩
    have aux {F : Finset α} {v : List α} {V : Finset (List α)}
        (hF : F ⊆ U.erase x) (hv : v ∈ listsOn (U \ F)) (hV : V ∈ parts F) :
        x ∈ v ∧ ∀ w ∈ V, x ∉ w := by
      have hxn : x ∉ F := fun h => (mem_erase.mp (hF h)).1 rfl
      refine ⟨List.mem_toFinset.mp ?_, ?_⟩
      · rw [(mem_listsOn.mp hv).2]
        exact mem_sdiff.mpr ⟨hx, hxn⟩
      · intro w hw h
        exact hxn (((mem_parts.mp hV).2.2 x).mpr ⟨w, hw, h⟩)
    obtain ⟨hxl, hxS⟩ := aux hD hl hS
    obtain ⟨hxk, hxT⟩ := aux hE hk hT
    have hlk : l = k := by
      have hm : l ∈ insert k T := by rw [← he]; simp
      exact (mem_insert.mp hm).resolve_right (fun h => hxT _ h hxl)
    subst k
    have hDE : D = E := by
      have h1 := (mem_listsOn.mp hl).2.symm.trans (mem_listsOn.mp hk).2
      have hD' : D ⊆ U := hD.trans (erase_subset _ _)
      have hE' : E ⊆ U := hE.trans (erase_subset _ _)
      ext i
      by_cases hi : i ∈ U
      · simpa [hi] using not_congr (Finset.ext_iff.mp h1 i)
      · exact iff_of_false (fun h => hi (hD' h)) (fun h => hi (hE' h))
    subst E
    have hnS : l ∉ S := fun h => hxS _ h hxl
    have hnT : l ∉ T := fun h => hxT _ h hxk
    have hST := congrArg (fun V : Finset (List α) => V.erase l) he
    simpa [erase_insert hnS, erase_insert hnT] using hST
  · intro S hS
    have h := mem_parts.mp hS
    obtain ⟨l, hl, hxl⟩ := (h.2.2 x).mp hx
    have hsub : l.toFinset ⊆ U := fun i hi => (h.2.2 i).mpr ⟨l, hl, List.mem_toFinset.mp hi⟩
    refine ⟨⟨U \ l.toFinset, l, S.erase l⟩, ?_, insert_erase hl⟩
    simp only [mem_sigma, mem_powerset]
    refine ⟨?_, ?_, mem_parts.mpr (good_erase h hl)⟩
    · intro i hi
      obtain ⟨hiU, hin⟩ := mem_sdiff.mp hi
      exact mem_erase.mpr ⟨fun e => hin (e ▸ List.mem_toFinset.mpr hxl), hiU⟩
    · exact mem_listsOn.mpr ⟨(h.1 _ hl).2, (Finset.sdiff_sdiff_eq_self hsub).symm⟩
  · rintro ⟨D, l, S⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    rcases hp with ⟨hD, hl, hS⟩
    have hxl : x ∈ l := by
      apply List.mem_toFinset.mp
      rw [(mem_listsOn.mp hl).2]
      exact mem_sdiff.mpr ⟨hx, fun h => (mem_erase.mp (hD h)).1 rfl⟩
    have hnl : l ∉ S := by
      intro h
      exact (mem_erase.mp (hD (((mem_parts.mp hS).2.2 x).mpr ⟨l, h, hxl⟩))).1 rfl
    simp [partTerm, prod_insert hnl]

private noncomputable def homogeneous (a b : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range (n + 1), a ^ i * b ^ (n - i)

private lemma homogeneous_succ (a b : ℂ) (n : ℕ) :
    homogeneous a b (n + 1) = a ^ (n + 1) + b * homogeneous a b n := by
  simpa only [homogeneous, Nat.add_sub_cancel] using
    (Commute.all a b).geom_sum₂_succ_eq (n := n + 1)

private lemma homogeneous_rec (a b : ℂ) (n : ℕ) :
    homogeneous a b (n + 2) = (a + b) * homogeneous a b (n + 1) - a * b * homogeneous a b n := by
  rw [homogeneous_succ a b (n + 1), homogeneous_succ a b n]
  ring

private lemma cons_mem_listsOn {B : Finset α} {a : α} {l : List α} :
    a :: l ∈ listsOn B ↔ a ∈ B ∧ l ∈ listsOn (B.erase a) := by
  simp only [mem_listsOn, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨ha, hl⟩, rfl⟩
    exact ⟨by simp, hl, (erase_insert (by simpa using ha)).symm⟩
  · rintro ⟨ha, hl, he⟩
    refine ⟨⟨?_, hl⟩, ?_⟩
    · rw [← List.mem_toFinset, he]
      exact notMem_erase _ _
    · rw [he, insert_erase ha]

private lemma rank_eq {B : Finset α} (e : Fin B.card ≃o B) (i : Fin B.card) :
    (B.filter (· < (e i).val)).card = i.val := by
  rw [← Fin.card_Iio]
  refine Finset.card_bij (fun a ha => e.symm ⟨a, (mem_filter.mp ha).1⟩) ?_ ?_ ?_
  · intro a ha
    apply mem_Iio.mpr
    rw [← e.lt_iff_lt, e.apply_symm_apply]
    exact (mem_filter.mp ha).2
  · intro a ha b hb h
    exact congrArg Subtype.val (e.symm.injective h)
  · intro j hj
    have hji := e.lt_iff_lt.mpr (mem_Iio.mp hj)
    exact ⟨(e j).val, mem_filter.mpr ⟨(e j).property, hji⟩, e.symm_apply_apply j⟩

private lemma term_cons {B : Finset α} {a₀ : α} {l : List α}
    (hl : a₀ :: l ∈ listsOn B) (a b : ℂ) :
    blockTerm a b (a₀ :: l) =
      X * C (a ^ (B.filter (· < a₀)).card * b ^ (B.card - 1 - (B.filter (· < a₀)).card)) := by
  obtain ⟨ha, htail⟩ := cons_mem_listsOn.mp hl
  obtain ⟨hnd, hto⟩ := mem_listsOn.mp htail
  have hw : bweight (a₀ :: l) = (B.filter (· < a₀)).card := by
    simp only [bweight]
    rw [← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter, hto]
    congr 1
    ext i
    simp only [mem_filter, mem_erase, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
  have hlen : l.length = B.card - 1 := by
    rw [← List.toFinset_card_of_nodup hnd, hto, card_erase_of_mem ha]
  simp only [blockTerm, hw, List.length_cons, Nat.add_sub_cancel, hlen]

/-- For each possible rank of the first element, the tail can be ordered in `(B.card - 1)!`
ways. -/
private lemma sum_blockTerm (a b : ℂ) {B : Finset α} (hB : B.Nonempty) :
    (∑ l ∈ listsOn B, blockTerm a b l) =
      C (((B.card - 1).factorial : ℕ) : ℂ) * X * C (homogeneous a b (B.card - 1)) := by
  classical
  have he : (∑ l ∈ listsOn B, blockTerm a b l) =
      ∑ a₀ ∈ B, ∑ l ∈ listsOn (B.erase a₀), blockTerm a b (a₀ :: l) := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ => p.1 :: p.2) ?_ ?_ ?_ ?_
    · rintro ⟨c, l⟩ hp
      exact cons_mem_listsOn.mpr (mem_sigma.mp hp)
    · rintro ⟨c, l⟩ _ ⟨d, t⟩ _ he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      rfl
    · intro l hl
      cases l with
      | nil =>
        have hBe : B = ∅ := by simpa using (mem_listsOn.mp hl).2.symm
        simp [hBe] at hB
      | cons c t => exact ⟨⟨c, t⟩, mem_sigma.mpr (cons_mem_listsOn.mp hl), rfl⟩
    · intros
      rfl
  rw [he]
  trans ∑ c ∈ B, C (((B.card - 1).factorial : ℕ) : ℂ) * X * C (a ^ (B.filter (· < c)).card * b ^ (B.card - 1 - (B.filter (· < c)).card))
  · refine sum_congr rfl fun c hc => ?_
    rw [sum_congr rfl (fun l hl => term_cons (cons_mem_listsOn.mpr ⟨hc, hl⟩) a b),
      sum_const, card_listsOn, card_erase_of_mem hc, nsmul_eq_mul]
    rw [map_natCast]
    ring
  · rw [← Finset.mul_sum, ← map_sum]
    congr 2
    unfold homogeneous
    have hcard : B.card - 1 + 1 = B.card := by
      have := hB.card_pos
      omega
    generalize heq : B.card - 1 = j
    rw [← heq, hcard]
    let e := B.orderIsoOfFin rfl
    refine Finset.sum_bij (fun c hc => (e.symm ⟨c, hc⟩).val) ?_ ?_ ?_ ?_
    · intro c hc
      exact mem_range.mpr (e.symm ⟨c, hc⟩).isLt
    · intro c hc d hd h
      exact congrArg Subtype.val (e.symm.injective (Fin.ext h))
    · intro i hi
      let j : Fin B.card := ⟨i, mem_range.mp hi⟩
      exact ⟨(e j).val, (e j).property, congrArg Fin.val (e.symm_apply_apply j)⟩
    · intro c hc
      have h := rank_eq e (e.symm ⟨c, hc⟩)
      rw [e.apply_symm_apply] at h
      rw [h]

private noncomputable def normalized (a b : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => C ((n + 1 : ℂ)⁻¹) * X * cont a b n

private noncomputable def convGen (a b : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ range (n + 1), C (homogeneous a b (n - j)) * normalized a b j

private lemma convGen_rec (a b : ℂ) (n : ℕ) :
    convGen a b (n + 2) = normalized a b (n + 2) + C (a + b) * convGen a b (n + 1) - C (a * b) * convGen a b n := by
  have hzero : homogeneous a b 0 = 1 := by simp [homogeneous]
  have hone : homogeneous a b 1 = a + b := by simp [homogeneous, sum_range_succ, add_comm]
  unfold convGen
  rw [sum_range_succ _ (n + 2), sum_range_succ _ (n + 1), sum_range_succ _ (n + 1)]
  simp only [Nat.sub_self, Nat.add_sub_add_left, hzero, hone, map_one, one_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hs :
    (∑ j ∈ range (n + 1), C (homogeneous a b (n + 2 - j)) * normalized a b j) =
    ∑ j ∈ range (n + 1),
      (C (a + b) * (C (homogeneous a b (n + 1 - j)) * normalized a b j) -
        C (a * b) * (C (homogeneous a b (n - j)) * normalized a b j)) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show n + 2 - j = (n - j) + 2 by omega, homogeneous_rec,
      show n + 1 - j = (n - j) + 1 by omega, map_sub, map_mul, map_mul]
    ring
  -- Separate the common convolution and its two boundary terms.
  rw [hs, sum_sub_distrib]
  ring

private lemma convGen_eq (a b : ℂ) (n : ℕ) : convGen a b n = cont a b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [convGen, cont, normalized, homogeneous]
  | one => simp [convGen, cont, normalized, homogeneous, sum_range_succ]; ring
  | more k ih0 ih1 =>
    rw [convGen_rec, ih0, ih1, normalized, cont]
    push_cast
    ring_nf

/-- Grouping the remaining subsets by size gives the factorial-normalized convolution. -/
private lemma gen_eq (a b : ℂ) (U : Finset α) :
    gen a b U = C (U.card.factorial : ℂ) * normalized a b U.card := by
  have aux (n : ℕ) : ∀ V : Finset α, V.card = n →
      gen a b V = C (n.factorial : ℂ) * normalized a b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V hn
      cases n with
      | zero =>
        rw [card_eq_zero.mp hn, gen_empty, normalized]
        simp
      | succ k =>
        have hV : V.Nonempty := card_pos.mp (by omega)
        obtain ⟨x, hx⟩ := hV
        have hE : (V.erase x).card = k := by rw [card_erase_of_mem hx, hn]; omega
        rw [gen_split a b hx]
        let f (D : Finset α) :=
          (∑ l ∈ listsOn (V \ D), blockTerm a b l) * gen a b D
        change (∑ D ∈ (V.erase x).powerset, f D) = _
        have hfib : ∀ D ∈ (V.erase x).powerset, D.card ∈ range (k + 1) := by
          intro D hD
          have hc := card_le_card (mem_powerset.mp hD)
          rw [hE] at hc
          exact mem_range.mpr (by omega)
        rw [← Finset.sum_fiberwise_of_maps_to hfib f]
        have hs (j : ℕ) :
            ((V.erase x).powerset.filter fun D => D.card = j) = (V.erase x).powersetCard j := by
          ext D
          simp [mem_powersetCard]
        simp_rw [hs]
        have hterm (j : ℕ) (hj : j ∈ range (k + 1)) :
            (∑ D ∈ (V.erase x).powersetCard j, f D) =
              C (k.factorial : ℂ) * X * (C (homogeneous a b (k - j)) * normalized a b j) := by
          have hj' := mem_range.mp hj
          have hconst (D : Finset α) (hD : D ∈ (V.erase x).powersetCard j) :
              f D =
                C ((k - j).factorial : ℂ) * X * C (homogeneous a b (k - j)) * (C (j.factorial : ℂ) * normalized a b j) := by
            obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hD
            have hx' : x ∈ V \ D := mem_sdiff.mpr ⟨hx, fun h => (mem_erase.mp (hsub h)).1 rfl⟩
            have hcs : (V \ D).card - 1 = k - j := by
              rw [card_sdiff_of_subset (hsub.trans (erase_subset _ _)), hn, hcard]
              omega
            dsimp only [f]
            rw [sum_blockTerm _ _ ⟨x, hx'⟩, hcs, ih j hj' D hcard]
          rw [sum_congr rfl hconst, sum_const, card_powersetCard, hE, nsmul_eq_mul]
          have hfact := Nat.choose_mul_factorial_mul_factorial (show j ≤ k by omega)
          have hfact' : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) =
              (k.factorial : ℂ) := by exact_mod_cast hfact
          rw [← hfact', map_mul, map_mul]
          simp only [map_natCast]
          ring
        rw [sum_congr rfl hterm, ← Finset.mul_sum]
        change C (k.factorial : ℂ) * X * convGen a b k = _
        rw [convGen_eq, normalized, Nat.factorial_succ, Nat.cast_mul, map_mul]
        have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
        push_cast
        calc
          _ = C (((k : ℂ) + 1) * ((k : ℂ) + 1)⁻¹) * (C (k.factorial : ℂ) * X * cont a b k) := by
            rw [mul_inv_cancel₀ hk, map_one, one_mul]
          _ = _ := by rw [map_mul]; ring
  exact aux U.card U rfl

private lemma sum_lengths {U : Finset α} {S : Finset (List α)} (h : Good U S) :
    ∑ l ∈ S, l.length = U.card := by
  have hU : S.biUnion List.toFinset = U := by
    ext i
    simpa [mem_biUnion, List.mem_toFinset] using (h.2.2 i).symm
  rw [← hU, card_biUnion]
  · exact sum_congr rfl fun l hl => (List.toFinset_card_of_nodup (h.1 _ hl).2).symm
  · intro l hl k hk hne
    exact Finset.disjoint_left.mpr fun i hi hk' =>
      h.2.1 l hl k hk hne i (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hk')

private lemma sum_lengths_sub {U : Finset α} {S : Finset (List α)} (h : Good U S) :
    ∑ l ∈ S, (l.length - 1) = U.card - S.card := by
  have he : (∑ l ∈ S, (l.length - 1)) + S.card = U.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← sum_lengths h]
    exact sum_congr rfl fun l hl => Nat.sub_add_cancel
      (List.length_pos_iff.mpr (h.1 _ hl).1)
  omega

private lemma sum_weights_le {U : Finset α} {S : Finset (List α)} (h : Good U S) :
    (∑ l ∈ S, bweight l) ≤ U.card - S.card := by
  rw [← sum_lengths_sub h]
  exact Finset.sum_le_sum fun l _ => bweight_le l

private lemma partTerm_eq {U : Finset α} {S : Finset (List α)} (h : Good U S)
    (z b : ℂ) : partTerm (z * b) b S =
      C (b ^ (U.card - S.card) * z ^ (∑ l ∈ S, bweight l)) * X ^ S.card := by
  unfold partTerm
  have he (l : List α) :
      (z * b) ^ bweight l * b ^ (l.length - 1 - bweight l) =
        b ^ (l.length - 1) * z ^ bweight l := by
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le (bweight_le l), mul_comm]
  simp only [blockTerm, he, prod_mul_distrib, ← map_prod, prod_const, prod_pow_eq_pow_sum,
    sum_lengths_sub h, mul_comm]

end Counting

private lemma mem_parts_univ {n m : ℕ} {S : Finset (List (Fin n))} :
    S ∈ parts (univ : Finset (Fin n)) ∧ S.card = m ↔ IsOrderedPartition m S := by
  rw [mem_parts]
  simp only [Good, IsOrderedPartition, mem_univ, true_iff]
  tauto

private lemma W_card (l n m : ℕ) :
    W l n m = (((parts (univ : Finset (Fin n))).filter
      (fun S => S.card = m)).filter (fun S => weight S = l)).card := by
  classical
  let T := (((parts (univ : Finset (Fin n))).filter
      (fun S => S.card = m)).filter (fun S => weight S = l))
  have he : {S : Finset (List (Fin n)) | IsOrderedPartition m S ∧ weight S = l} =
      (T : Set (Finset (List (Fin n)))) := by
    ext S
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, T, mem_filter, mem_parts_univ]
  unfold W
  rw [he]
  change (T : Set (Finset (List (Fin n)))).ncard = T.card
  simp

private lemma sum_bweight_eq_weight {n : ℕ} (S : Finset (List (Fin n))) :
    (∑ l ∈ S, bweight l) = weight S := by
  refine sum_congr rfl fun l _ => ?_
  cases l with
  | nil => rfl
  | cons a t => simp only [bweight, blockWeight]

private lemma gen_coeff (n m : ℕ) (z b : ℂ) :
    (gen (z * b) b (univ : Finset (Fin n))).coeff m = b ^ (n - m) * (P n m).eval z := by
  classical
  let V := parts (univ : Finset (Fin n))
  let T := V.filter fun S => S.card = m
  have hc : ∀ S ∈ V, (partTerm (z * b) b S).coeff m =
      if S.card = m then b ^ (n - m) * z ^ (weight S) else 0 := by
    intro S hS
    rw [partTerm_eq (mem_parts.mp hS), coeff_C_mul, coeff_X_pow]
    rw [sum_bweight_eq_weight]
    by_cases hm : S.card = m
    · simp [hm, Fintype.card_fin]
    · simp [hm, Ne.symm hm]
  unfold gen
  change (∑ S ∈ V, partTerm (z * b) b S).coeff m = _
  rw [finsetSum_coeff, sum_congr rfl hc, ← sum_filter]
  change (∑ S ∈ T, b ^ (n - m) * z ^ (weight S)) = _
  rw [← Finset.mul_sum]
  congr 1
  have hmaps : ∀ S ∈ T, weight S ∈ range (n - m + 1) := by
    intro S hS
    obtain ⟨hV, hm⟩ := mem_filter.mp hS
    have hw := sum_weights_le (mem_parts.mp hV)
    rw [sum_bweight_eq_weight] at hw
    simpa [hm, Fintype.card_fin] using hw
  rw [← sum_fiberwise_of_maps_to hmaps (fun S => z ^ (weight S))]
  simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine sum_congr rfl fun l _ => ?_
  rw [W_card]
  change (∑ x ∈ T.filter (fun S => weight S = l), z ^ weight x) =
    ((T.filter (fun S => weight S = l)).card : ℂ) * z ^ l
  rw [sum_congr rfl (fun S hS => by rw [(mem_filter.mp hS).2]), sum_const, nsmul_eq_mul]

/-- A point off the unit circle has a Cayley parameter in the upper half-plane for one
of the two choices of sign. -/
private lemma cayley {z : ℂ} (hz : ‖z‖ ≠ 1) :
    ∃ b x : ℂ, b ≠ 0 ∧ z * b + b = 2 * x ∧ (z * b) * b = x ^ 2 + 1 ∧ 0 < x.im := by
  have hz1 : z ≠ 1 := by intro h; apply hz; simp [h]
  have hd : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  let q := (z + 1) / (z - 1)
  have hq : q.re = (‖z‖^2 - 1) / normSq (z - 1) := by
    change ((z + 1) / (z - 1)).re = _
    rw [Complex.div_re, ← add_div, Complex.sq_norm]
    simp only [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.one_re, Complex.one_im, add_zero, sub_zero]
    ring
  have hq0 : q.re ≠ 0 := by
    rw [hq]
    refine div_ne_zero (sub_ne_zero.mpr ?_) (Complex.normSq_pos.mpr hd).ne'
    intro h
    apply hz
    nlinarith [norm_nonneg z]
  obtain ⟨s, hs, hsi⟩ : ∃ s : ℂ, s ^ 2 = -1 ∧ 0 < (s * q).im := by
    rcases lt_or_gt_of_ne hq0 with h | h
    · refine ⟨-I, by rw [neg_sq, I_sq], ?_⟩
      rw [neg_mul, Complex.neg_im, Complex.I_mul_im]
      linarith
    · exact ⟨I, I_sq, by rwa [Complex.I_mul_im]⟩
  let x := s * q
  let b := x - s
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hb : b = (2 * s) / (z - 1) := by
    dsimp [b,x,q]
    field_simp
    ring
  have hab : z * b = x + s := by
    rw [hb]
    dsimp [x,q]
    field_simp
    ring
  refine ⟨b, x, ?_, ?_, ?_, hsi⟩
  · rw [hb]
    exact div_ne_zero (mul_ne_zero (by norm_num) hs0) hd
  · rw [hab]
    dsimp [b]
    ring
  · rw [hab]
    change (x + s) * (x - s) = _
    linear_combination -hs

private lemma gen_eq_cont (n : ℕ) (a b : ℂ) :
    gen a b (univ : Finset (Fin (n + 1))) = C (n.factorial : ℂ) * (X * cont a b n) := by
  rw [gen_eq, card_univ, Fintype.card_fin, normalized, Nat.factorial_succ, Nat.cast_mul, map_mul]
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  push_cast
  calc
    _ = C (((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹) * C (n.factorial : ℂ) * (X * cont a b n) := by
      rw [map_mul]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hn, map_one, one_mul]

private lemma no_zero_blocks (n : ℕ) (hn : 0 < n) (l : ℕ) : W l n 0 = 0 := by
  classical
  rw [W_card]
  have ht : (parts (univ : Finset (Fin n))).filter (fun S => S.card = 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨h, hs⟩ := mem_filter.mp hS
    have he := card_eq_zero.mp hs
    subst S
    obtain ⟨v, hv, _⟩ := ((mem_parts.mp h).2.2 ⟨0, hn⟩).mp (mem_univ _)
    exact notMem_empty v hv
  rw [ht]
  simp

end OMA.WeightedLah

open OMA.WeightedLah in
theorem OMA.solution : type_of% @OMA.S_mo_449688.main := by
  intro n m z hz
  by_cases hnm : m < n
  · by_cases hm : m = 0
    · subst m
      have hP : P n 0 = 0 := by simp [P, no_zero_blocks n hnm]
      simp [hP] at hz
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      by_contra hne
      obtain ⟨b, x, _, hs, hp, hx⟩ := cayley hne
      have h := gen_coeff (n + 1) (m + 1) z b
      rw [gen_eq_cont, coeff_C_mul, coeff_X_mul,
        isRoot_of_mem_roots hz, mul_zero] at h
      exact (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
        (cont_coeff_ne hs hp hx (show m ≤ n by omega))) h
  · have hsub : n - m = 0 := by omega
    simp [P, hsub] at hz
