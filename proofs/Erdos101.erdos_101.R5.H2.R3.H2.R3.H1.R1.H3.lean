import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1

set_option maxHeartbeats 1000000 in
lemma erdos101_h3_three_positions :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ m : Fin 4,
        (m + 1 = i ∨ m + 1 = j ∨ m + 1 = k) ∧
        (m + 2 = i ∨ m + 2 = j ∨ m + 2 = k) ∧
        (m + 3 = i ∨ m + 3 = j ∨ m + 3 = k) := by
  decide

lemma erdos101_h3_all_positions :
    ∀ m i : Fin 4, i = m ∨ i = m + 1 ∨ i = m + 2 ∨ i = m + 3 := by
  decide

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1.H3 := by
  have positions_ne : ∀ m : Fin 4, m + 1 ≠ m + 2 := by decide
  classical
  unfold H3
  intro α β V A r F hsize hlinear hF
  let good (f : Fin 4 → α) : Prop :=
    ∃ b ∈ A, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      r (f i) b ∧ r (f j) b ∧ r (f k) b
  suffices count :
      ∀ S : Finset (Fin 4 → α), (∀ f ∈ S, f ∈ F ∧ good f) →
        S.card ≤ 96 * V.card ^ 3 by
    apply count
    intro f hf
    exact Finset.mem_filter.mp hf
  intro S hS
  have valid (f : ↥S) : Function.Injective f.val ∧ ∀ i, f.val i ∈ V :=
    hF f.val (hS f.val f.property).1
  have witnesses (f : ↥S) :
      ∃ (b : ↥A) (m : Fin 4),
        r (f.val (m + 1)) b.val ∧
        r (f.val (m + 2)) b.val ∧
        r (f.val (m + 3)) b.val := by
    obtain ⟨b, hb, i, j, k, hij, hik, hjk, hi, hj, hk⟩ :=
      (hS f.val f.property).2
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := erdos101_h3_three_positions i j k hij hik hjk
    have mem_block (t : Fin 4) (ht : t = i ∨ t = j ∨ t = k) :
        r (f.val t) b := by
      rcases ht with h | h | h
      · simpa only [h] using hi
      · simpa only [h] using hj
      · simpa only [h] using hk
    exact ⟨⟨b, hb⟩, m, mem_block _ hm₁, mem_block _ hm₂, mem_block _ hm₃⟩
  choose block missing h₁ h₂ h₃ using witnesses
  let B (b : ↥A) : Finset α := V.filter (fun x => r x b.val)
  let label (b : ↥A) : ↥(B b) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by
      simpa only [Fintype.card_coe] using hsize b.val b.property)
  let third (f : ↥S) : ↥(B (block f)) :=
    ⟨f.val (missing f + 3), Finset.mem_filter.mpr ⟨(valid f).2 _, h₃ f⟩⟩
  let Codes := Fin 4 × Fin 4 × ↥V × ↥V × ↥V
  let encode (f : ↥S) : Codes :=
    (missing f, label (block f) (third f),
      ⟨f.val (missing f + 1), (valid f).2 _⟩,
      ⟨f.val (missing f + 2), (valid f).2 _⟩,
      ⟨f.val (missing f), (valid f).2 _⟩)
  let decode (b : ↥A) (i : Fin 4) : α := ((label b).symm i).val
  have hdecode (f : ↥S) :
      decode (block f) (encode f).2.1 = f.val (missing f + 3) := by
    change ((label (block f)).symm (label (block f) (third f))).val = (third f).val
    rw [Equiv.symm_apply_apply]
  have hinjective : Function.Injective encode := by
    intro f g hfg
    have hm : missing f = missing g := congrArg (fun z : Codes => z.1) hfg
    have hl : (encode f).2.1 = (encode g).2.1 := congrArg (fun z : Codes => z.2.1) hfg
    have hx : f.val (missing f + 1) = g.val (missing g + 1) :=
      congrArg (fun z : Codes => z.2.2.1.val) hfg
    have hy : f.val (missing f + 2) = g.val (missing g + 2) :=
      congrArg (fun z : Codes => z.2.2.2.1.val) hfg
    have hw : f.val (missing f) = g.val (missing g) :=
      congrArg (fun z : Codes => z.2.2.2.2.val) hfg
    have hxy : f.val (missing f + 1) ≠ f.val (missing f + 2) :=
      fun h => positions_ne (missing f) ((valid f).1 h)
    have hb : block f = block g := by
      apply Subtype.ext
      refine hlinear (block f).val (block f).property (block g).val (block g).property
        (f.val (missing f + 1)) ((valid f).2 _)
        (f.val (missing f + 2)) ((valid f).2 _) hxy (h₁ f) (h₂ f) ?_ ?_
      · rw [hx]
        exact h₁ g
      · rw [hy]
        exact h₂ g
    have hz : f.val (missing f + 3) = g.val (missing g + 3) := by
      calc
        f.val (missing f + 3) = decode (block f) (encode f).2.1 := (hdecode f).symm
        _ = decode (block g) (encode g).2.1 := by rw [hb, hl]
        _ = g.val (missing g + 3) := hdecode g
    apply Subtype.ext
    funext i
    rcases erdos101_h3_all_positions (missing f) i with hi | hi | hi | hi
    · simpa only [hi, ← hm] using hw
    · simpa only [hi, ← hm] using hx
    · simpa only [hi, ← hm] using hy
    · simpa only [hi, ← hm] using hz
  calc
    S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card Codes := Fintype.card_le_of_injective encode hinjective
    _ = 16 * V.card ^ 3 := by
      simp only [Codes, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] <;> ring
    _ ≤ 96 * V.card ^ 3 := Nat.mul_le_mul_right _ (by decide : (16 : ℕ) ≤ 96)
