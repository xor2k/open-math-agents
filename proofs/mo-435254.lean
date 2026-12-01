import OMAStatements.S_mo_435254

open Finset Matrix MvPolynomial OMA.S_mo_435254

namespace OMA.S_mo_435254

open Function Equiv Classical
noncomputable section

-- adapted from `cauchy_binet` in proofs/oeis-a396563.lean.
private abbrev Selection (l m : ℕ) := {s : Finset (Fin l) // s.card = m}

private def selectionIndex {l m : ℕ} (s : Selection l m) : Fin m ↪o Fin l :=
  s.val.orderEmbOfFin s.property

private def enumerate {l m : ℕ} (q : Selection l m × Perm (Fin m)) :
    {f : Fin m → Fin l // Injective f} :=
  ⟨fun i => selectionIndex q.1 (q.2 i), (selectionIndex q.1).injective.comp q.2.injective⟩

private theorem enum_image {l m : ℕ} (s : Selection l m) (p : Perm (Fin m)) :
    univ.image (enumerate (s, p)).val = s.val := by
  change univ.image (selectionIndex s ∘ p) = s.val
  rw [← image_image]
  have hp : univ.image p = univ := by
    ext i
    simp
  rw [hp]
  exact image_orderEmbOfFin_univ _ _

private theorem enumeration {l m : ℕ} : Bijective (@enumerate l m) := by
  constructor
  · rintro ⟨s, p⟩ ⟨t, q⟩ h
    have hs := congrArg (fun a : {f : Fin m → Fin l // Injective f} => univ.image a.val) h
    rw [enum_image, enum_image] at hs
    have hst : s = t := Subtype.ext hs
    subst t
    congr 1
    apply Equiv.ext
    intro i
    exact (selectionIndex s).injective (congrFun (congrArg Subtype.val h) i)
  · rintro ⟨f, hf⟩
    have hcard : (univ.image f).card = m := by
      rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
    let s : Selection l m := ⟨univ.image f, hcard⟩
    let lift (i : Fin m) : s.val := ⟨f i, mem_image_of_mem _ (mem_univ _)⟩
    have bij : Bijective lift := by
      constructor
      · intro i j h
        exact hf (congrArg Subtype.val h)
      · rintro ⟨y, hy⟩
        obtain ⟨x, _, rfl⟩ := mem_image.mp hy
        exact ⟨x, rfl⟩
    let p : Perm (Fin m) :=
      (Equiv.ofBijective lift bij).trans (s.val.orderIsoOfFin s.property).symm.toEquiv
    refine ⟨(s, p), Subtype.ext (funext (fun i => ?_))⟩
    exact congrArg Subtype.val ((s.val.orderIsoOfFin s.property).apply_symm_apply (lift i))

private theorem det_expand {m l : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin l) (Fin m) R) :
    (A * B).det = ∑ f : Fin m → Fin l, (A.submatrix id f).det * ∏ i, B (f i) i := by
  simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib]
  simp only [submatrix_apply, id_eq]
  ring

private theorem cauchy_binet {m l : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin l) (Fin m) R) :
    (A * B).det = ∑ s : Selection l m,
      (A.submatrix id (selectionIndex s)).det * (B.submatrix (selectionIndex s) id).det := by
  let w (f : Fin m → Fin l) := (A.submatrix id f).det * ∏ i, B (f i) i
  have vanish (f : Fin m → Fin l) (h : ¬ Injective f) : w f = 0 := by
    simp only [Injective, not_forall] at h
    obtain ⟨i, j, hij, hne⟩ := h
    have hd : (A.submatrix id f).det = 0 :=
      det_zero_of_column_eq hne (fun _ => by simp [hij])
    simp [w, hd]
  rw [det_expand]
  change (∑ f, w f) = _
  calc
    _ = ∑ f ∈ univ.filter Injective, w f := by
      symm
      exact sum_subset (filter_subset _ _) (fun f _ h => vanish f (by simpa using h))
    _ = ∑ f : {f : Fin m → Fin l // Injective f}, w f := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = ∑ q : Selection l m × Perm (Fin m), w (enumerate q).val :=
      (Fintype.sum_equiv (Equiv.ofBijective enumerate enumeration) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun s _ => ?_
      rw [det_apply' (B.submatrix _ _), mul_sum]
      refine sum_congr rfl fun p _ => ?_
      have hd := det_permute' p (A.submatrix id (selectionIndex s))
      change (A.submatrix id (fun i => selectionIndex s (p i))).det * _ = _
      change (A.submatrix id (fun i => selectionIndex s (p i))).det = _ at hd
      rw [hd]
      simp only [enumerate, submatrix_apply, id_eq]
      ring

private def factMatrix {n : ℕ} (e : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun j i => factEntry (e i) j.val

private theorem index_le {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) (i : Fin n) :
    i.val ≤ e i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (he i.castSucc_lt_succ))

private theorem boxes_zero {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) (h : boxes e = 0) :
    e = Fin.val := by
  funext i
  have hi : e i - i.val ≤ boxes e :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (e j - j.val)) (Finset.mem_univ i)
  have := index_le he i
  omega

private theorem factMatrix_empty {n : ℕ} : (factMatrix (@Fin.val n)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [factMatrix, factEntry]
  · intro j i hij
    exact if_neg (Nat.not_le_of_lt hij)

private theorem fact_down (r j : ℕ) :
    (if 0 < r then factEntry (r - 1) j else 0) = ((r : ℚ) - j) * factEntry r j := by
  by_cases h : j < r
  · have hr : 0 < r := by omega
    have hj : j ≤ r - 1 := by omega
    have hd : r - j = (r - 1 - j) + 1 := by omega
    rw [if_pos hr, factEntry, if_pos hj, factEntry, if_pos h.le,
      ← Nat.cast_sub h.le, hd, Nat.factorial_succ, Nat.cast_mul]
    have hf : ((r - 1 - j).factorial : ℚ) ≠ 0 := by positivity
    have hn : (((r - 1 - j) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  · rcases eq_or_lt_of_le (Nat.le_of_not_gt h) with h' | h'
    · subst j
      by_cases hr : 0 < r
      · have hj : ¬ r ≤ r - 1 := by omega
        simp [factEntry, hr, hj]
      · simp [hr]
    · have hj : ¬ j ≤ r - 1 := by omega
      simp [factEntry, Nat.not_le_of_lt h', hj]

private theorem lower_sum {n : ℕ} (e : Fin n → ℕ) (i : Fin n) (hi : 0 < e i) :
    (∑ k, lower e i k) + 1 = ∑ k, e k := by
  rw [lower, Finset.sum_update_of_mem (Finset.mem_univ i)]
  have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n))) e (Finset.mem_univ i)
  rw [Finset.sdiff_singleton_eq_erase]
  omega

private theorem boxes_add {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) :
    boxes e + (∑ i : Fin n, i.val) = ∑ i, e i := by
  unfold boxes
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (index_le he i)

private theorem lower_boxes {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e)
    (i : Fin n) (hi : available e i) : boxes (lower e i) + 1 = boxes e := by
  have h₁ := boxes_add he
  have h₂ := boxes_add hi.2
  have h₃ := lower_sum e i hi.1
  omega

private theorem lower_monotone {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) (i : Fin n) :
    Monotone (lower e i) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hab
  · rfl
  have h := he hab
  by_cases hb : b = i
  · subst b
    simp only [lower, update_self, update_of_ne (ne_of_lt hab)]
    omega
  · by_cases ha : a = i
    · subst a
      simp only [lower, update_self, update_of_ne hb]
      omega
    · simpa [lower, update_of_ne ha, update_of_ne hb] using h.le

private theorem factMatrix_lower_vanish {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e)
    (i : Fin n) (hi : 0 < e i) (hna : ¬ available e i) : (factMatrix (lower e i)).det = 0 := by
  have hn : ¬ Injective (lower e i) := fun inj =>
    hna ⟨hi, (lower_monotone he i).strictMono_of_injective inj⟩
  simp only [Injective, not_forall] at hn
  obtain ⟨a, b, hab, hne⟩ := hn
  exact Matrix.det_zero_of_column_eq hne (fun j => by simp [factMatrix, hab])

private theorem product_lower {n : ℕ} (e j : Fin n → ℕ) (i : Fin n) :
    (if 0 < e i then ∏ k, factEntry (lower e i k) (j k) else 0) =
      ((e i : ℚ) - j i) * ∏ k, factEntry (e k) (j k) := by
  have hup (k : Fin n) : factEntry (lower e i k) (j k) =
      update (fun l => factEntry (e l) (j l)) i (factEntry (e i - 1) (j i)) k := by
    by_cases hk : k = i
    · subst k
      simp [lower]
    · simp [lower, update_of_ne hk]
  simp_rw [hup]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase univ (fun k => factEntry (e k) (j k)) (Finset.mem_univ i),
    ← mul_assoc, ← fact_down]
  split_ifs <;> simp

private theorem sum_degrees {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e)
    (p : Perm (Fin n)) :
    (∑ i, ((e i : ℚ) - (p i).val)) = (boxes e : ℚ) := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp p (fun i => (i.val : ℚ))]
  unfold boxes
  simp_rw [Nat.cast_sum, Nat.cast_sub (index_le he _), Finset.sum_sub_distrib]

-- The determinant obeys the recurrence obtained by removing one corner.
private theorem fact_recurrence {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) :
    (factMatrix e).det * (boxes e : ℚ) =
      ∑ i : {i : Fin n // available e i}, (factMatrix (lower e i.val)).det := by
  classical
  calc
    _ = ∑ p : Perm (Fin n), ((Perm.sign p : ℤ) : ℚ) *
        ∑ i, if 0 < e i then ∏ k, factEntry (lower e i k) (p k).val else 0 := by
      rw [Matrix.det_apply', Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [product_lower e (fun k => (p k).val)]
      rw [← Finset.sum_mul, sum_degrees he p]
      simp only [factMatrix, of_apply]
      ring
    _ = ∑ i : Fin n, if 0 < e i then (factMatrix (lower e i)).det else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < e i
      · simp only [if_pos hi, Matrix.det_apply', factMatrix, Matrix.of_apply]
      · simp [hi]
    _ = ∑ i : Fin n, if available e i then (factMatrix (lower e i)).det else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha : available e i
      · simp [ha, ha.1]
      · by_cases hi : 0 < e i
        · simp [ha, hi, factMatrix_lower_vanish he i hi ha]
        · simp [hi, ha]
    _ = _ := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
      simp

private theorem filling_card_zero {n : ℕ} :
    Fintype.card (Filling 0 (@Fin.val n)) = 1 := by
  have h : Filling 0 (@Fin.val n) = Fin 1 := by simp [Filling]
  exact (Fintype.card_congr' h).trans (Fintype.card_fin _)

private theorem filling_card_succ {n d : ℕ} (e : Fin n → ℕ) :
    Fintype.card (Filling (d + 1) e) =
      ∑ i : {i : Fin n // available e i}, Fintype.card (Filling d (lower e i.val)) := by
  classical
  let (i : {i : Fin n // available e i}) := finiteFilling d (lower e i.val)
  exact (Fintype.card_congr' (show Filling (d + 1) e = _ from rfl)).trans Fintype.card_sigma

private theorem fact_weight_aux {n : ℕ} (d : ℕ) (e : Fin n → ℕ)
    (he : StrictMono e) (hd : boxes e = d) :
    (factMatrix e).det = (Fintype.card (Filling d e) : ℚ) / (d.factorial : ℚ) := by
  induction d generalizing e with
  | zero =>
    have h := boxes_zero he hd
    subst e
    rw [factMatrix_empty, filling_card_zero]
    norm_num
  | succ d ih =>
    have hr := fact_recurrence he
    rw [hd] at hr
    simp_rw [fun i : {i : Fin n // available e i} =>
      ih (lower e i.val) i.property.2 (by have := lower_boxes he i.val i.property; omega)] at hr
    rw [← Finset.sum_div, ← Nat.cast_sum, ← filling_card_succ] at hr
    have h₁ : (d.factorial : ℚ) ≠ 0 := by positivity
    have h₂ : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply (eq_div_iff (mul_ne_zero h₂ h₁)).2
    rw [← mul_assoc, hr, div_mul_cancel₀ _ h₁]

private theorem rev_left {n : ℕ} (j : Fin n) :
    (Fin.castAdd n j).rev = Fin.natAdd n j.rev := by
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
  omega

private theorem rev_right {n : ℕ} (j : Fin n) :
    (Fin.natAdd n j).rev = Fin.castAdd n j.rev := by
  have h := congrArg Fin.rev (rev_left j.rev)
  simpa using h.symm

private theorem left_ne_right {n : ℕ} (i j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd n j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  exact (Nat.not_le_of_lt i.isLt) (by omega)

private theorem color_fiber {n : ℕ} (r : Slot n) (j : Fin n) :
    color r = j ↔ r = Fin.castAdd n j ∨ r = Fin.natAdd n j.rev := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) r
  · simp only [color, Fin.addCases_left, id_eq, (Fin.castAdd_injective n n).eq_iff,
      left_ne_right a j.rev, or_false]
  · simp only [color, Fin.addCases_right, Ne.symm (left_ne_right j a), false_or,
      (Fin.natAdd_injective n n).eq_iff, Fin.rev_eq_iff]

private theorem transpose_fixed {n : ℕ} (s : Diagram n) :
    transpose s = s ↔ ∀ j : Fin n, Fin.castAdd n j ∈ s.val ↔ Fin.natAdd n j.rev ∉ s.val := by
  have hm (r : Slot n) : r ∈ (transpose s).val ↔ r.rev ∉ s.val := by
    change r ∈ s.valᶜ.map Fin.revPerm.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    simp
  rw [Subtype.ext_iff, Finset.ext_iff]
  simp_rw [hm]
  constructor
  · intro h j
    simpa only [rev_left] using (h (Fin.castAdd n j)).symm
  · intro h r
    refine Fin.addCases (fun j => ?_) (fun j => ?_) r
    · exact (rev_left j ▸ (h j).symm)
    · rw [rev_right]
      have hj := h j.rev
      rw [Fin.rev_rev] at hj
      tauto

private theorem card_color_fiber {n : ℕ} (s : Diagram n) (j : Fin n) :
    (s.val.filter (fun r => color r = j)).card = 1 ↔
      (Fin.castAdd n j ∈ s.val ↔ Fin.natAdd n j.rev ∉ s.val) := by
  let l := Fin.castAdd n j
  let r := Fin.natAdd n j.rev
  have hne : l ≠ r := left_ne_right j j.rev
  have hf : s.val.filter (fun a => color a = j) =
      (if l ∈ s.val then {l} else ∅) ∪ (if r ∈ s.val then {r} else ∅) := by
    ext a
    rw [mem_filter, color_fiber]
    change a ∈ s.val ∧ (a = l ∨ a = r) ↔ _
    by_cases hl : l ∈ s.val <;> by_cases hr : r ∈ s.val <;>
      simp only [hl, hr, if_true, if_false, mem_union, mem_singleton, notMem_empty] <;>
      aesop
  rw [hf]
  change _ ↔ (l ∈ s.val ↔ r ∉ s.val)
  by_cases hl : l ∈ s.val <;> by_cases hr : r ∈ s.val <;>
    simp [hl, hr, hne]

private def colorWeight {n : ℕ} (s : Diagram n) : Fin n →₀ ℕ :=
  ∑ r ∈ s.val, Finsupp.single (color r) 1

private theorem colorWeight_eq_ones {n : ℕ} (s : Diagram n) :
    colorWeight s = ones n ↔ transpose s = s := by
  rw [transpose_fixed]
  constructor
  · intro h j
    apply (card_color_fiber s j).1
    have hj := congrArg (fun f : Fin n →₀ ℕ => f j) h
    simpa [colorWeight, ones, Finsupp.finsetSum_apply, Finsupp.single_apply] using hj
  · intro h
    ext j
    have hj := (card_color_fiber s j).2 (h j)
    simpa [colorWeight, ones, Finsupp.finsetSum_apply, Finsupp.single_apply] using hj

-- Cauchy–Binet separates the factorial minor, the Schur minor, and the color monomial.
private theorem kernel_expansion {K : Type} [CommRing K] [Algebra ℚ K] {n : ℕ} (x : Fin n → K) :
    (kernel x).det = ∑ s : Diagram n, monomial (colorWeight s)
      (algebraMap ℚ K ((factMatrix (positions s)).det) * schur (List.ofFn x) s) := by
  let f : ℚ →+* MvPolynomial (Fin n) K := C.comp (algebraMap ℚ K)
  let A : Matrix (Fin n) (Slot n) (MvPolynomial (Fin n) K) :=
    Matrix.of fun i r => X (color r) * f (factEntry r.val i.val)
  let B : Matrix (Slot n) (Fin n) (MvPolynomial (Fin n) K) :=
    Matrix.of fun r j => C (hEntry (List.ofFn x) r.val j.val)
  have hk : kernel x = A * B := by
    ext i j
    simp only [kernel, of_apply, Matrix.mul_apply, A, B, f, RingHom.comp_apply, map_mul, mul_assoc]
  rw [hk, cauchy_binet]
  refine Finset.sum_congr rfl fun s _ => ?_
  let idx : Fin n ↪o Slot n := s.val.orderEmbOfFin s.property
  change (A.submatrix id idx).det * (B.submatrix idx id).det = _
  have ha : (A.submatrix id idx).det =
      (∏ i, X (color (idx i))) * f (factMatrix (positions s)).det := by
    change (Matrix.of fun i j => X (color (idx j)) *
      (f.mapMatrix (factMatrix (positions s))) i j).det = _
    rw [Matrix.det_mul_row, ← RingHom.map_det]
  have hb : (B.submatrix idx id).det = C (schur (List.ofFn x) s) := by
    symm
    exact RingHom.map_det C _
  have hm : (∏ i, X (color (idx i)) : MvPolynomial (Fin n) K) =
      monomial (colorWeight s) 1 := by
    have hsum : (∑ i, Finsupp.single (color (idx i)) 1) = colorWeight s := by
      unfold colorWeight
      rw [← Finset.map_orderEmbOfFin_univ s.val s.property, Finset.sum_map]
      rfl
    rw [← hsum, monomial_sum_one]
    rfl
  rw [ha, hb, hm, mul_assoc]
  change monomial (colorWeight s) 1 *
      (C (algebraMap ℚ K ((factMatrix (positions s)).det)) * C (schur (List.ofFn x) s)) = _
  rw [← map_mul, mul_comm, C_mul_monomial, mul_one]

end
end OMA.S_mo_435254

theorem OMA.solution : type_of% @OMA.S_mo_435254.main := by
  intro K _ _ n x
  classical
  rw [kernel_expansion, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : StrictMono (positions s) :=
    fun _ _ hij => (s.val.orderEmbOfFin s.property).strictMono hij
  simp only [coeff_monomial, colorWeight_eq_ones, fact_weight_aux _ _ hs rfl]
