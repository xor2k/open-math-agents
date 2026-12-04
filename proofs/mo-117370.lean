import OMAStatements.S_mo_117370
import Mathlib

open OMA.S_mo_117370
open scoped BigOperators

namespace OMA.Mo117370

lemma sum_change_one {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℝ) (i : α) (hi : i ∈ s)
    (h : ∀ j ∈ s, j ≠ i → f j = g j) :
    (∑ j ∈ s, f j) = (∑ j ∈ s, g j) + f i - g i := by
  have he : (∑ j ∈ s.erase i, f j) = ∑ j ∈ s.erase i, g j :=
    Finset.sum_congr rfl fun j hj =>
      h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  have hf := Finset.sum_erase_add s f hi
  have hg := Finset.sum_erase_add s g hi
  linarith

lemma heading_range {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j)
    (i : Fin (n+1)) : 0 ≤ heading u i ∧ heading u i ≤ ∑ j, u j := by
  unfold heading
  exact ⟨Finset.sum_nonneg fun j _ => hu j,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hu j⟩

lemma heading_strict {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0 < u j) :
    StrictMono (heading u) := by
  intro i k hik
  let j : Fin n := ⟨i.val, by have := k.isLt; change i.val < k.val at hik; omega⟩
  let s := Finset.univ.filter (fun x : Fin n => x.val < i.val)
  let t := Finset.univ.filter (fun x : Fin n => x.val < k.val)
  have hj : j ∈ t := by simpa [t, j] using hik
  have hs : s ⊆ t.erase j := by
    intro x hx
    have hh : x.val < i.val := (Finset.mem_filter.mp hx).2
    exact Finset.mem_erase.mpr ⟨fun e => by subst x; exact (lt_irrefl _) hh,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hh hik⟩⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hs (f := u)
    (fun x _ _ => (hu x).le)
  have he := Finset.sum_erase_add t u hj
  change (∑ x ∈ s, u x) < ∑ x ∈ t, u x
  linarith [hu j]

lemma heading_step {n : ℕ} (u : Fin n → ℝ) (a : Fin n) (i j : Fin (n+1))
    (hi : i.val = a.val) (hj : j.val = a.val + 1) :
    heading u j = heading u i + u a := by
  classical
  have h : (Finset.univ.filter fun k : Fin n => k.val < j.val) =
      insert a (Finset.univ.filter fun k : Fin n => k.val < i.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold heading
  rw [h, Finset.sum_insert]
  · ring
  · simp [hi]

lemma heading_swap {n : ℕ} (u : Fin n → ℝ) (a b : Fin n)
    (hab : b.val = a.val + 1) (i : Fin (n+1)) :
    heading (u ∘ Equiv.swap a b) i =
      if i.val = b.val then heading u i + u b - u a else heading u i := by
  classical
  let s := Finset.univ.filter (fun k : Fin n => k.val < i.val)
  change (∑ k ∈ s, u (Equiv.swap a b k)) =
    if i.val = b.val then (∑ k ∈ s, u k) + u b - u a else ∑ k ∈ s, u k
  split_ifs with h
  · have ha : a ∈ s := by simp [s]; omega
    rw [sum_change_one s (fun k => u (Equiv.swap a b k)) u a ha]
    · simp
    · intro k hk hka
      have hh : k.val < i.val := (Finset.mem_filter.mp hk).2
      have hkb : k ≠ b := fun e => by subst k; omega
      rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
  · apply Finset.sum_equiv (Equiv.swap a b)
    · intro k
      by_cases hka : k = a
      · subst k
        simp [s]
        omega
      by_cases hkb : k = b
      · subst k
        simp [s]
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
    · intro k _
      rfl

noncomputable def projection {n : ℕ} (l : Fin (n+1) → ℝ) (u : Fin n → ℝ) (d : ℝ) :=
  ∑ i, l i * Real.cos (heading u i - d)

noncomputable def perpendicular {n : ℕ} (l : Fin (n+1) → ℝ) (u : Fin n → ℝ) (d : ℝ) :=
  ∑ i, l i * Real.sin (d - heading u i)

lemma endpoint_projection {n : ℕ} (l : Fin (n+1) → ℝ) (u : Fin n → ℝ) (d : ℝ) :
    endpointSquared l u = projection l u d ^ 2 + perpendicular l u d ^ 2 := by
  let x := ∑ i, l i * Real.cos (heading u i)
  let y := ∑ i, l i * Real.sin (heading u i)
  have hp : projection l u d = x * Real.cos d + y * Real.sin d := by
    simp only [projection, Real.cos_sub, mul_add, Finset.sum_add_distrib, x, y,
      Finset.sum_mul, mul_assoc]
  have hq : perpendicular l u d = x * Real.sin d - y * Real.cos d := by
    simp only [perpendicular, Real.sin_sub, mul_sub, Finset.sum_sub_distrib, x, y,
      Finset.sum_mul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  unfold endpointSquared
  rw [Complex.normSq_apply, hp, hq]
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  change x * x + y * y = _
  linear_combination -(x^2 + y^2) * Real.sin_sq_add_cos_sq d

lemma direction_exists {n : ℕ} (l : Fin (n+1) → ℝ) (u : Fin n → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hu : ∀ j, 0 ≤ u j) (ht : (∑ j, u j) ≤ Real.pi / 2) :
    ∃ d ∈ Set.Icc 0 (∑ j, u j), perpendicular l u d = 0 := by
  let t := ∑ j, u j
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ => hu j
  have h0 : perpendicular l u 0 ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have hi := heading_range u hu i
    exact mul_nonpos_of_nonneg_of_nonpos (hl i) (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos]))
  have h1 : 0 ≤ perpendicular l u t := by
    apply Finset.sum_nonneg
    intro i _
    have hi := heading_range u hu i
    exact mul_nonneg (hl i) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
  have hc : Continuous (perpendicular l u) := by
    unfold perpendicular
    fun_prop
  exact intermediate_value_Icc ht0 hc.continuousOn ⟨h0, h1⟩

lemma projection_nonneg {n : ℕ} (l : Fin (n+1) → ℝ) (u : Fin n → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hu : ∀ j, 0 ≤ u j) (ht : (∑ j, u j) ≤ Real.pi / 2)
    {d : ℝ} (hd : d ∈ Set.Icc 0 (∑ j, u j)) : 0 ≤ projection l u d := by
  apply Finset.sum_nonneg
  intro i _
  have hi := heading_range u hu i
  exact mul_nonneg (hl i) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hd.2], by linarith [hd.1]⟩)

lemma projection_optimal {n : ℕ} (l l' : Fin (n+1) → ℝ) (u u' : Fin n → ℝ) (d : ℝ)
    (hp : 0 ≤ projection l u d) (hq : perpendicular l u d = 0)
    (h : endpointSquared l' u' ≤ endpointSquared l u) :
    projection l' u' d ≤ projection l u d := by
  rw [endpoint_projection l' u' d, endpoint_projection l u d, hq] at h
  by_contra! hlt
  have hh := mul_pos (sub_pos.mpr hlt) (show 0 < projection l' u' d + projection l u d by linarith)
  nlinarith [sq_nonneg (perpendicular l' u' d)]

lemma length_pos {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    0 < orderedLength p i := by
  unfold orderedLength
  positivity

lemma projection_order {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (u : Fin n → ℝ) (d : ℝ)
    (h : ∀ q : Equiv.Perm (Fin (n+1)), projection (orderedLength q) u d ≤
      projection (orderedLength p) u d) :
    OrderedByProjection (orderedLength p) u d := by
  classical
  intro i j hij
  by_contra! hji
  have hne : i ≠ j := by intro e; subst j; exact (lt_irrefl _) hij
  let q := (Equiv.swap i j).trans p
  let c := fun k => Real.cos (heading u k - d)
  let f := fun k => orderedLength q k * c k
  let g := fun k => orderedLength p k * c k
  let s : Finset (Fin (n+1)) := Finset.univ.erase i
  have hj : j ∈ s := by simp [s, hne.symm]
  have h₁ := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add Finset.univ g (Finset.mem_univ i)
  have h₃ : (∑ k ∈ s, f k) = (∑ k ∈ s, g k) + f j - g j := by
    apply sum_change_one _ _ _ _ hj
    intro k hk hkj
    have hki := (Finset.mem_erase.mp hk).1
    simp [f, g, q, orderedLength, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hq := h q
  change (∑ k, f k) ≤ ∑ k, g k at hq
  have h₄ : f i + f j ≤ g i + g j := by
    change (∑ k ∈ s, f k) + f i = _ at h₁
    change (∑ k ∈ s, g k) + g i = _ at h₂
    linarith
  have hfi : f i = orderedLength p j * c i := by simp [f, q, orderedLength]
  have hfj : f j = orderedLength p i * c j := by simp [f, q, orderedLength]
  rw [hfi, hfj] at h₄
  change _ ≤ orderedLength p i * c i + orderedLength p j * c j at h₄
  change c i < c j at hij
  nlinarith [mul_pos (sub_pos.mpr hij) (sub_pos.mpr hji)]

lemma cos_lt_of_sq_lt {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (h : y ^ 2 < x ^ 2) : Real.cos x < Real.cos y := by
  have hlt : |y| < |x| := by
    by_contra! hh
    have he := mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (abs_nonneg y) (abs_nonneg x))
    nlinarith [sq_abs x, sq_abs y]
  rw [← Real.cos_abs x, ← Real.cos_abs y]
  exact Real.strictAntiOn_cos ⟨abs_nonneg y, hy⟩ ⟨abs_nonneg x, hx⟩ hlt

noncomputable def gapMid {n : ℕ} (u : Fin n → ℝ) (a b : Fin n) : ℝ :=
  (heading u ⟨a.val, by omega⟩ + heading u ⟨b.val+1, by omega⟩) / 2

lemma gap_condition {n : ℕ} (l : Fin (n+1) → ℝ) (u : Fin n → ℝ) (d : ℝ)
    (hl : ∀ i, 0 < l i) (hu : ∀ j, 0 ≤ u j) (ht : (∑ j, u j) ≤ Real.pi / 2)
    (hd : d ∈ Set.Icc 0 (∑ j, u j))
    (a b : Fin n) (hab : b.val = a.val + 1)
    (h : projection l (u ∘ Equiv.swap a b) d ≤ projection l u d) :
    (u a < u b → d ≤ gapMid u a b) ∧ (u b < u a → gapMid u a b ≤ d) := by
  let i : Fin (n+1) := ⟨b.val, by omega⟩
  let v := u ∘ Equiv.swap a b
  have hvi : heading v i = heading u i + u b - u a := by
    rw [heading_swap u a b hab]
    simp [i]
  have hc : Real.cos (heading v i - d) ≤ Real.cos (heading u i - d) := by
    have he : projection l v d = projection l u d +
        l i * Real.cos (heading v i - d) - l i * Real.cos (heading u i - d) := by
      apply sum_change_one _ _ _ _ (Finset.mem_univ i)
      intro k _ hki
      have hk : k.val ≠ b.val := fun e => hki (Fin.ext e)
      rw [show heading v k = heading u k by rw [heading_swap u a b hab, if_neg hk]]
    change projection l v d ≤ projection l u d at h
    linarith [nonpos_of_mul_nonpos_right (show l i *
      (Real.cos (heading v i - d) - Real.cos (heading u i - d)) ≤ 0 by linarith) (hl i)]
  have hs : (heading u i - d)^2 ≤ (heading v i - d)^2 := by
    have hv : (∑ j, v j) = ∑ j, u j := Equiv.sum_comp (Equiv.swap a b) u
    have hb (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (he : (∑ j, w j) = ∑ j, u j) :
        |heading w i - d| ≤ Real.pi := by
      have hh := heading_range w hw i
      rw [he] at hh
      exact abs_le.mpr ⟨by linarith [hd.2, Real.pi_pos], by linarith [hd.1, Real.pi_pos]⟩
    exact le_of_not_gt fun hh =>
      (not_lt_of_ge hc) (cos_lt_of_sq_lt (hb u hu rfl) (hb v (fun j => hu _) hv) hh)
  have hleft := heading_step u a ⟨a.val, by omega⟩ i rfl hab
  have hright := heading_step u b i ⟨b.val+1, by omega⟩ rfl rfl
  have hm : 2 * gapMid u a b = 2 * heading u i + u b - u a := by
    unfold gapMid
    linarith
  rw [hvi] at hs
  constructor
  · intro hh
    by_contra! hd'
    have hneg : 2 * (heading u i - d) + u b - u a < 0 := by linarith
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hh) hneg]
  · intro hh
    by_contra! hd'
    have hpos : 0 < 2 * (heading u i - d) + u b - u a := by linarith
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hh) hpos]

lemma chain {n : ℕ} {r : Fin n → Fin n → Prop} (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (hr : ∀ a, r a a) (i j : Fin n) (hij : i ≤ j)
    (h : ∀ a b : Fin n, i ≤ a → b ≤ j → b.val = a.val + 1 → r a b) :
    r i j := by
  let m := j.val - i.val
  have hm : j.val = i.val + m := by
    change i.val ≤ j.val at hij
    omega
  clear_value m
  induction m generalizing j with
  | zero =>
    have e : j = i := Fin.ext (by omega)
    subst j
    exact hr i
  | succ m ih =>
    let k : Fin n := ⟨i.val + m, by omega⟩
    have hik : i ≤ k := by change i.val ≤ i.val + m; omega
    have hkj : k ≤ j := by change i.val + m ≤ j.val; omega
    exact ht (ih k hik (fun a b ha hb => h a b ha (le_trans hb hkj)) rfl)
      (h k j hik le_rfl (by change j.val = i.val + m + 1; omega))

lemma valley_of_gaps {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0 < u j) (d : ℝ)
    (h : ∀ a b : Fin n, b.val = a.val + 1 →
      (u a < u b → d ≤ gapMid u a b) ∧ (u b < u a → gapMid u a b ≤ d)) :
    DecreasesThenIncreases u := by
  intro i j k hij hjk
  by_contra! hbad
  have h₁ : ∃ a b : Fin n, i ≤ a ∧ b ≤ j ∧ b.val = a.val + 1 ∧ u a < u b := by
    by_contra! hh
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) hbad))
      (chain (r := fun a b => u b ≤ u a) (fun _ _ _ hab hbc => le_trans hbc hab)
        (fun _ => le_rfl) i j hij.le hh)
  have h₂ : ∃ a b : Fin n, j ≤ a ∧ b ≤ k ∧ b.val = a.val + 1 ∧ u b < u a := by
    by_contra! hh
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hbad))
      (chain (r := fun a b => u a ≤ u b) (fun _ _ _ hab hbc => le_trans hab hbc)
        (fun _ => le_rfl) j k hjk.le hh)
  obtain ⟨a, b, _, hb, hab, hup⟩ := h₁
  obtain ⟨c, e, hc, _, hce, hdown⟩ := h₂
  have hbc : b.val ≤ c.val := le_trans hb hc
  have hs := heading_strict u hu
  have hleft : heading u ⟨a.val, by omega⟩ < heading u ⟨c.val, by omega⟩ :=
    hs (show a.val < c.val by omega)
  have hright : heading u ⟨b.val+1, by omega⟩ < heading u ⟨e.val+1, by omega⟩ :=
    hs (show b.val+1 < e.val+1 by omega)
  have hgap : gapMid u a b < gapMid u c e := by
    unfold gapMid
    linarith
  exact (not_lt_of_ge (le_trans ((h c e hce).2 hdown) ((h a b hab).1 hup))) hgap

end OMA.Mo117370

open OMA.Mo117370

theorem OMA.solution : type_of% @OMA.S_mo_117370.main := by
  classical
  intro n turn hturn htotal
  let F : Equiv.Perm (Fin (n+1)) × Equiv.Perm (Fin n) → ℝ :=
    fun p => endpointSquared (orderedLength p.1) (turn ∘ p.2)
  obtain ⟨⟨p, q⟩, _, hm⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  have hmax (p' : Equiv.Perm (Fin (n+1))) (q' : Equiv.Perm (Fin n)) :
      endpointSquared (orderedLength p') (turn ∘ q') ≤
        endpointSquared (orderedLength p) (turn ∘ q) :=
    hm (p', q') (Finset.mem_univ _)
  let u := turn ∘ q
  let l := orderedLength p
  have hu (j : Fin n) : 0 < u j := hturn _
  have hlu (i : Fin (n+1)) : 0 ≤ l i := (length_pos p i).le
  have he : (∑ j, u j) = ∑ j, turn j := Equiv.sum_comp q turn
  have ht : (∑ j, u j) ≤ Real.pi / 2 := he.trans_le htotal
  obtain ⟨d, hd, hz⟩ := direction_exists l u hlu (fun j => (hu j).le) ht
  have hp := projection_nonneg l u hlu (fun j => (hu j).le) ht hd
  have hproj (p' : Equiv.Perm (Fin (n+1))) (q' : Equiv.Perm (Fin n)) :
      projection (orderedLength p') (turn ∘ q') d ≤ projection l u d :=
    projection_optimal _ _ _ _ d hp hz (hmax p' q')
  refine ⟨p, q, valley_of_gaps u hu d ?_, ⟨d, he ▸ hd, ?_⟩, hmax⟩
  · intro a b hab
    apply gap_condition l u d (length_pos p) (fun j => (hu j).le) ht hd a b hab
    exact hproj p ((Equiv.swap a b).trans q)
  · exact projection_order p u d fun p' => hproj p' q
