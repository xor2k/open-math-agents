import OMAStatements.S_arxiv_1807_06564
import Mathlib

namespace OMA.Proof_arxiv_1807_06564

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Remove a specified block, with the empty set allowed as a dummy block. -/
private def detach {s : Finset α} (P : Finpartition s) (B : Finset α)
    (hB : B ∈ insert ∅ P.parts) : Finpartition (s \ B) :=
  P.ofSubset (erase_subset B P.parts) (by
    ext x
    simp only [mem_sup, id_eq, mem_sdiff, mem_erase]
    constructor
    · rintro ⟨C, ⟨hne, hC⟩, hx⟩
      refine ⟨P.subset hC hx, fun hxB => ?_⟩
      rcases mem_insert.mp hB with he | hB'
      · simp [he] at hxB
      · exact hne (P.eq_of_mem_parts hC hB' hx hxB)
    · rintro ⟨hx, hxB⟩
      obtain ⟨C, hC, hxc⟩ := P.exists_mem hx
      exact ⟨C, ⟨fun h => hxB (h ▸ hxc), hC⟩, hxc⟩)

private def attach {s B : Finset α} (hB : B ⊆ s)
    (P : Finpartition (s \ B)) : Finpartition s :=
  if he : B = ∅ then P.copy (by simp [he])
  else P.extend (show B ≠ ⊥ from he) (disjoint_sdiff_self_left)
    (sdiff_union_of_subset hB)

private theorem attach_parts {s B : Finset α} (hB : B ⊆ s)
    (P : Finpartition (s \ B)) :
    (attach hB P).parts = if B = ∅ then P.parts else insert B P.parts := by
  by_cases h : B = ∅ <;> simp [attach, h, Finpartition.copy]

private theorem attach_mem {s B : Finset α} (hB : B ⊆ s)
    (P : Finpartition (s \ B)) : B ∈ insert ∅ (attach hB P).parts := by
  by_cases h : B = ∅ <;> simp [attach_parts, h]

private theorem erase_attach {s B : Finset α} (hB : B ⊆ s)
    (P : Finpartition (s \ B)) : (attach hB P).parts.erase B = P.parts := by
  have hn : B ∉ P.parts := by
    intro hb
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hb
    exact (mem_sdiff.mp (P.subset hb hx)).2 hx
  by_cases h : B = ∅ <;> simp [attach_parts, h, erase_eq_of_notMem, hn]

private theorem attach_detach {s B : Finset α} (P : Finpartition s)
    (hB : B ∈ insert ∅ P.parts) (hs : B ⊆ s) : attach hs (detach P B hB) = P := by
  apply Finpartition.ext
  rw [attach_parts]
  change (if B = ∅ then P.parts.erase B else insert B (P.parts.erase B)) = P.parts
  rcases mem_insert.mp hB with he | hb
  · simp [he, erase_eq_of_notMem]
  · simp [P.ne_empty hb, insert_erase hb]

private abbrev Marked (s D : Finset α) :=
  Σ P : Finpartition s, {B // B ∈ insert ∅ P.parts ∧ D ⊆ B}

private abbrev Cut (t : Finset α) :=
  Σ C : {C : Finset α // C ⊆ t}, Finpartition (t \ C.val)

private theorem finpartition_heq {s t : Finset α} (h : s = t)
    {P : Finpartition s} {Q : Finpartition t} (hp : P.parts = Q.parts) : HEq P Q := by
  subst t
  exact heq_of_eq (Finpartition.ext hp)

private theorem sdiff_cut {s D B : Finset α} (h : D ⊆ B) :
    s \ B = (s \ D) \ (B \ D) := by
  ext x
  simp only [mem_sdiff]
  have h' : x ∈ D → x ∈ B := fun hx => h hx
  tauto

/-- After removing the distinguished elements from the marked block, the cut consists
of an arbitrary subset of the remaining ground set and a partition of its complement. -/
private def cutEquiv {s D : Finset α} (hD : D ⊆ s) : Marked s D ≃ Cut (s \ D) := by
  let sub : ∀ p : Marked s D, p.2.val ⊆ s := fun p => by
    rcases mem_insert.mp p.2.property.1 with h | h
    · simp [h]
    · exact p.1.subset h
  let disj : ∀ c : Cut (s \ D), Disjoint c.1.val D := fun c =>
    Finset.disjoint_left.mpr (fun x hx hd => (mem_sdiff.mp (c.1.property hx)).2 hd)
  let sub' : ∀ c : Cut (s \ D), c.1.val ∪ D ⊆ s := fun c =>
    union_subset (c.1.property.trans sdiff_subset) hD
  let eq' : ∀ c : Cut (s \ D), (s \ D) \ c.1.val = s \ (c.1.val ∪ D) :=
    fun c => (sdiff_cut (subset_union_right : D ⊆ c.1.val ∪ D)).trans
      (by rw [union_sdiff_cancel_right (disj c)]) |>.symm
  let cut : Marked s D → Cut (s \ D) := fun p =>
    ⟨⟨p.2.val \ D, sdiff_subset_sdiff_left D (sub p)⟩,
      (detach p.1 p.2.val p.2.property.1).copy (sdiff_cut p.2.property.2)⟩
  let glue : Cut (s \ D) → Marked s D := fun c =>
    ⟨attach (sub' c) (c.2.copy (eq' c)),
      ⟨c.1.val ∪ D, attach_mem (sub' c) _, subset_union_right⟩⟩
  refine ⟨cut, glue, ?_, ?_⟩
  · intro p
    have h : p.2.val \ D ∪ D = p.2.val := sdiff_union_of_subset p.2.property.2
    have hh : ∀ {B : Finset α} (e : p.2.val = B) (e' : s \ p.2.val = s \ B)
        (hs : B ⊆ s),
        attach hs ((detach p.1 p.2.val p.2.property.1).copy e') = p.1 := by
      intro B e e' hs
      subst B
      exact attach_detach p.1 p.2.property.1 hs
    have hp : (glue (cut p)).1 = p.1 :=
      hh h.symm ((sdiff_cut p.2.property.2).trans (eq' (cut p))) (sub' (cut p))
    apply Sigma.ext hp
    apply (Subtype.heq_iff_coe_eq (by intro B; simp [hp])).2
    exact h
  · intro c
    have h := union_sdiff_cancel_right (disj c)
    apply Sigma.ext
    · exact Subtype.ext h
    · apply finpartition_heq (congrArg (fun B => (s \ D) \ B) h)
      exact erase_attach (sub' c) (c.2.copy (eq' c))

/-- A block of even size has the weight of an oriented cycle, times `θ`. -/
private noncomputable def w (θ : ℝ) (n : ℕ) : ℝ :=
  if Even n then θ * ((n - 1).factorial : ℝ) else 0

/-- The factor left after distinguishing the successor of a given element in a cycle. -/
private noncomputable def v (θ : ℝ) (n : ℕ) : ℝ :=
  if Even n then θ * ((n - 2).factorial : ℝ) else 0

private noncomputable def weight (θ : ℝ) {s : Finset α} (P : Finpartition s) : ℝ :=
  ∏ B ∈ P.parts, w θ B.card

private noncomputable def total (θ : ℝ) (s : Finset α) : ℝ :=
  ∑ P : Finpartition s, weight θ P

private theorem w_eq_mul_v (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    w θ n = ((n - 1 : ℕ) : ℝ) * v θ n := by
  by_cases he : Even n
  · have hn' : 2 ≤ n := by obtain ⟨j, hj⟩ := he; omega
    have h : n - 1 = (n - 2) + 1 := by omega
    simp only [w, v, if_pos he]
    conv_lhs => rw [h, Nat.factorial_succ, Nat.cast_mul, ← h]
    ring
  · simp [w, v, he]

private theorem v_add_two (θ : ℝ) (n : ℕ) :
    v θ (n + 2) = if n = 0 then θ else (n : ℝ) * w θ n := by
  by_cases hn : n = 0
  · subst n
    norm_num [v, Nat.factorial]
  · have he : Even (n + 2) ↔ Even n := by simp [Nat.even_add]
    by_cases hn' : Even n
    · have h : n - 1 + 1 = n := by omega
      simp only [v, w, he, if_neg hn, if_pos hn', Nat.add_sub_cancel]
      conv_lhs => rw [← h, Nat.factorial_succ, Nat.cast_mul, h]
      ring
    · simp [v, w, he, hn, hn']

variable [Fintype α]

private theorem cut_sum (θ : ℝ) {s D t : Finset α} (hD : D ⊆ s) (ht : s \ D = t)
    (f : ℕ → ℝ) :
    (∑ P : Finpartition s, ∑ B ∈ insert ∅ P.parts,
      if D ⊆ B then f B.card * ∏ C ∈ P.parts.erase B, w θ C.card else 0) =
    ∑ c : Cut t, f (c.1.val.card + D.card) * weight θ c.2 := by
  subst t
  classical
  calc
    _ = ∑ p : Marked s D, f p.2.val.card * ∏ C ∈ p.1.parts.erase p.2.val, w θ C.card := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro P _
      rw [← sum_filter]
      apply sum_subtype
      intro B
      simp
    _ = _ := by
      apply Fintype.sum_equiv (cutEquiv hD)
      intro p
      change f p.2.val.card * (∏ C ∈ p.1.parts.erase p.2.val, w θ C.card) =
        f ((p.2.val \ D).card + D.card) * (∏ C ∈ p.1.parts.erase p.2.val, w θ C.card)
      rw [card_sdiff_add_card_eq_card p.2.property.2]

private theorem cut_sum_two (θ : ℝ) (t : Finset α) :
    (∑ c : Cut t, v θ (c.1.val.card + 2) * weight θ c.2) =
      (θ + (t.card : ℝ)) * total θ t := by
  classical
  have h := cut_sum θ (D := ∅) (s := t) (empty_subset _) sdiff_empty
    (fun n => v θ (n + 2))
  simp only [card_empty, add_zero, empty_subset, if_true] at h
  rw [← h]
  rw [total, mul_sum]
  apply sum_congr rfl
  intro P _
  rw [sum_insert P.empty_notMem_parts]
  simp only [card_empty, v_add_two, erase_eq_of_notMem P.empty_notMem_parts]
  rw [add_mul]
  congr 1
  rw [← P.sum_card_parts, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro B hB
  rw [if_neg (Nat.ne_of_gt (card_pos.mpr (P.nonempty_of_mem_parts hB))), mul_assoc]
  exact congrArg (fun x : ℝ => (B.card : ℝ) * x)
    (mul_prod_erase P.parts (fun C => w θ C.card) hB)

omit [Fintype α] in
private theorem total_eq_sum_pairs (θ : ℝ) {s : Finset α} {a : α} (ha : a ∈ s) :
    total θ s = ∑ b ∈ s.erase a, ∑ P : Finpartition s, ∑ B ∈ insert ∅ P.parts,
      if ({a, b} : Finset α) ⊆ B then
        v θ B.card * ∏ C ∈ P.parts.erase B, w θ C.card else 0 := by
  classical
  conv_rhs => rw [sum_comm]
  unfold total
  apply sum_congr rfl
  intro P _
  rw [sum_comm]
  have hsum (B : Finset α) (hB : B ∈ insert ∅ P.parts) :
      (∑ b ∈ s.erase a, if ({a, b} : Finset α) ⊆ B then
          v θ B.card * ∏ C ∈ P.parts.erase B, w θ C.card else 0) =
      if a ∈ B then ((B.card - 1 : ℕ) : ℝ) *
        (v θ B.card * ∏ C ∈ P.parts.erase B, w θ C.card) else 0 := by
    have hBs : B ⊆ s := by
      rcases mem_insert.mp hB with he | hb
      · simp [he]
      · exact P.subset hb
    by_cases hab : a ∈ B
    · have hfilter : (s.erase a).filter (fun b => ({a, b} : Finset α) ⊆ B) = B.erase a := by
        ext b
        simp only [mem_filter, mem_erase, insert_subset_iff, singleton_subset_iff, hab, true_and]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hBs h.2⟩, h.2⟩⟩
      rw [← sum_filter, hfilter, sum_const, card_erase_of_mem hab, if_pos hab, nsmul_eq_mul]
    · simp [insert_subset_iff, hab]
  rw [sum_congr rfl hsum]
  have hp := P.part_mem.mpr ha
  have hpa := P.mem_part_self.mpr ha
  rw [sum_eq_single (P.part a)]
  · rw [if_pos hpa, ← mul_assoc, ← w_eq_mul_v θ (card_pos.mpr (P.nonempty_of_mem_parts hp))]
    exact (mul_prod_erase P.parts (fun B => w θ B.card) hp).symm
  · intro B hB hn
    have hab : a ∉ B := by
      intro hx
      rcases mem_insert.mp hB with he | hb
      · simp [he] at hx
      · exact hn (P.part_eq_of_mem hb hx).symm
    rw [if_neg hab]
  · simp [hp]

private noncomputable def closed (θ : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (2 * (k : ℝ) + 1) * Real.Gamma ((k : ℝ) + θ / 2) /
    (Real.Gamma ((k : ℝ) + 1) * Real.Gamma (θ / 2))

private theorem closed_succ (θ : ℝ) (hθ : 0 < θ) (k : ℕ) :
    closed θ (k + 1) = (2 * (k : ℝ) + 1) * (θ + 2 * (k : ℝ)) * closed θ k := by
  have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (k : ℝ) + θ / 2 ≠ 0 := by positivity
  have h₃ : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h₄ : (2 * (k : ℝ) + 1) + 1 ≠ 0 := by positivity
  have hg : Real.Gamma ((k : ℝ) + 1) ≠ 0 := by positivity
  have hg' : Real.Gamma (θ / 2) ≠ 0 := by positivity
  unfold closed
  push_cast
  rw [show 2 * ((k : ℝ) + 1) + 1 = ((2 * (k : ℝ) + 1) + 1) + 1 by ring,
    show (k : ℝ) + 1 + θ / 2 = ((k : ℝ) + θ / 2) + 1 by ring,
    Real.Gamma_add_one h₄, Real.Gamma_add_one h₃, Real.Gamma_add_one h₂,
    Real.Gamma_add_one h₁]
  field_simp
  ring

private theorem total_formula (θ : ℝ) (hθ : 0 < θ) (k : ℕ) (s : Finset α)
    (hs : s.card = 2 * k) : total θ s = closed θ k := by
  classical
  induction k generalizing s with
  | zero =>
    have h : s = ∅ := card_eq_zero.mp (by simpa using hs)
    subst s
    have he (P : Finpartition (∅ : Finset α)) : P.parts = ∅ :=
      P.parts_eq_empty_iff.mpr rfl
    have : Unique (Finpartition (∅ : Finset α)) := by
      change Unique (Finpartition (⊥ : Finset α))
      infer_instance
    have hg : Real.Gamma (θ / 2) ≠ 0 := by positivity
    simp [total, weight, he, closed, Real.Gamma_one, hg]
  | succ k ih =>
    obtain ⟨a, ha⟩ : s.Nonempty := card_pos.mp (by omega)
    rw [total_eq_sum_pairs θ ha, closed_succ θ hθ]
    calc
      _ = ∑ _b ∈ s.erase a, (θ + 2 * (k : ℝ)) * closed θ k := by
        apply sum_congr rfl
        intro b hb
        obtain ⟨hne, hb⟩ := mem_erase.mp hb
        let D : Finset α := {a, b}
        have hD : D ⊆ s := insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩
        have hcard : D.card = 2 := card_pair hne.symm
        have hrest : (s \ D).card = 2 * k := by
          have h := card_sdiff_add_card_eq_card hD
          omega
        rw [cut_sum θ hD rfl (v θ), hcard, cut_sum_two, ih _ hrest, hrest]
        push_cast
        rfl
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem ha,
          show s.card - 1 = 2 * k + 1 by omega]
        push_cast
        ring

open OMA.S_arxiv_1807_06564 in
private theorem main_proof (θ : ℝ) (hθ : 0 < θ) (k : ℕ) :
    Meven θ k = Real.Gamma (2 * k + 1) * Real.Gamma (k + θ / 2) * Real.Gamma θ /
      (Real.Gamma (2 * k + θ) * Real.Gamma (k + 1) * Real.Gamma (θ / 2)) := by
  classical
  let s : Finset (Fin (2 * k)) := univ
  have hs : s.card = 2 * k := by simp [s]
  have htotal := total_formula θ hθ k s hs
  have hweight (P : Finpartition s) : weight θ P =
      if ∀ B ∈ P.parts, Even B.card then
        θ ^ P.parts.card * ∏ B ∈ P.parts, Real.Gamma (B.card : ℝ) else 0 := by
    by_cases h : ∀ B ∈ P.parts, Even B.card
    · rw [if_pos h, weight, ← prod_const θ, ← prod_mul_distrib]
      apply prod_congr rfl
      intro B hB
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (card_pos.mpr (P.nonempty_of_mem_parts hB)))
      rw [w, if_pos (h B hB), hj]
      simp [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    · rw [if_neg h, weight]
      push Not at h
      obtain ⟨B, hB, he⟩ := h
      exact prod_eq_zero hB (by simp [w, he])
  have hmeven : Meven θ k =
      total θ s * (Real.Gamma θ / Real.Gamma (θ + (2 * k : ℕ))) := by
    unfold Meven total
    rw [sum_mul]
    simp only [hweight, ite_mul, zero_mul, ← sum_filter]
    apply sum_congr rfl
    intro P _
    unfold M
    ring
  rw [hmeven, htotal, closed, Nat.cast_mul, Nat.cast_ofNat,
    add_comm θ (2 * (k : ℝ))]
  ring

end OMA.Proof_arxiv_1807_06564

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_06564.main :=
  OMA.Proof_arxiv_1807_06564.main_proof
