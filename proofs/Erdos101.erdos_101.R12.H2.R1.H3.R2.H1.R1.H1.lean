import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1
open scoped BigOperators

namespace Erdos101CutProof

lemma exists_cut_before (V : Finset ℝ) (v : ℝ) :
    ∃ t : ℝ, t < v ∧ ∀ w ∈ V, w < v → w < t := by
  classical
  let W := V.filter (fun w => w < v)
  by_cases h : W.Nonempty
  · let u := W.max' h
    have huW : u ∈ W := W.max'_mem h
    have hu : u < v := (Finset.mem_filter.mp huW).2
    refine ⟨(u + v) / 2, by linarith only [hu], ?_⟩
    intro w hw hwv
    have hwW : w ∈ W := Finset.mem_filter.mpr ⟨hw, hwv⟩
    have hwu : w ≤ u := W.le_max' w hwW
    linarith only [hu, hwu]
  · refine ⟨v - 1, by linarith, ?_⟩
    intro w hw hwv
    exact (h ⟨w, Finset.mem_filter.mpr ⟨hw, hwv⟩⟩).elim

lemma interval_card_strictMonoOn (V : Finset ℝ) (l : ℝ) :
    StrictMonoOn (fun u : ℝ => (V.filter (fun v => l < v ∧ v ≤ u)).card)
      {u : ℝ | u ∈ V ∧ l < u} := by
  intro y _ z hz hyz
  change z ∈ V ∧ l < z at hz
  apply Finset.card_lt_card
  have hsub :
      V.filter (fun v => l < v ∧ v ≤ y) ⊆ V.filter (fun v => l < v ∧ v ≤ z) := by
    intro w hw
    obtain ⟨hwV, hlw, hwy⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwV, hlw, hwy.trans hyz.le⟩
  refine (Finset.ssubset_iff_of_subset hsub).2 ⟨z, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨hz.1, hz.2, le_rfl⟩
  · intro hm
    exact (not_le_of_gt hyz) (Finset.mem_filter.mp hm).2.2

lemma card_filter_as_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ℝ) = ∑ i ∈ s, if p i then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

end Erdos101CutProof

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1.H1 := by
  classical
  intro α V E a b η hη hmem hinj hdense
  obtain rfl | hV := V.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  let n : ℝ := V.card
  have hn : 0 < n := by
    change 0 < (V.card : ℝ)
    exact_mod_cast hV.card_pos
  let x : ℝ := η * n / 4
  have hx : 0 < x := div_pos (mul_pos hη hn) (by norm_num)
  let k : ℕ := Nat.floor x
  have hk : (k : ℝ) ≤ x := Nat.floor_le hx.le
  have hnext : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x

  let lo : α → ℝ := fun e => min (a e) (b e)
  let hi : α → ℝ := fun e => max (a e) (b e)
  let d : α → ℕ := fun e => (V.filter (fun v => lo e < v ∧ v ≤ hi e)).card
  have hEnds : ∀ e ∈ E, lo e ∈ V ∧ hi e ∈ V ∧ lo e < hi e := by
    intro e he
    obtain ⟨ha, hb, hab⟩ := hmem e he
    rcases lt_or_gt_of_ne hab with h | h
    · simpa only [lo, hi, min_eq_left h.le, max_eq_right h.le] using
        (show a e ∈ V ∧ b e ∈ V ∧ a e < b e from ⟨ha, hb, h⟩)
    · simpa only [lo, hi, min_eq_right h.le, max_eq_left h.le] using
        (show b e ∈ V ∧ a e ∈ V ∧ b e < a e from ⟨hb, ha, h⟩)
  have hdpos : ∀ e ∈ E, 0 < d e := by
    intro e he
    change 0 < (V.filter (fun v => lo e < v ∧ v ≤ hi e)).card
    exact Finset.card_pos.mpr
      ⟨hi e, Finset.mem_filter.mpr ⟨(hEnds e he).2.1, (hEnds e he).2.2, le_rfl⟩⟩

  let short := E.filter (fun e => d e ≤ k)
  let long := E.filter (fun e => ¬ d e ≤ k)
  let dir : α → Bool := fun e => if a e ≤ b e then true else false
  let code : α → ℝ × (ℕ × Bool) := fun e => (lo e, (d e - 1, dir e))
  have hrecover (e : α) :
      (if dir e = true then (lo e, hi e) else (hi e, lo e)) = (a e, b e) := by
    by_cases h : a e ≤ b e
    · simp [dir, lo, hi, h, min_eq_left h, max_eq_right h]
    · have h' : b e ≤ a e := (lt_of_not_ge h).le
      simp [dir, lo, hi, h, min_eq_right h', max_eq_left h']

  have hshort : short.card ≤ V.card * (k * 2) := by
    have hbound :
        short.card ≤ (V ×ˢ (Finset.range k ×ˢ (Finset.univ : Finset Bool))).card := by
      refine Finset.card_le_card_of_injOn code ?_ ?_
      · intro e he
        change e ∈ E.filter (fun f => d f ≤ k) at he
        change code e ∈ V ×ˢ (Finset.range k ×ˢ (Finset.univ : Finset Bool))
        obtain ⟨heE, hed⟩ := Finset.mem_filter.mp he
        have hdp := hdpos e heE
        have hidx : d e - 1 < k := by omega
        exact Finset.mem_product.mpr
          ⟨(hEnds e heE).1,
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hidx, Finset.mem_univ _⟩⟩
      · intro e he f hf hef
        change e ∈ E.filter (fun g => d g ≤ k) at he
        change f ∈ E.filter (fun g => d g ≤ k) at hf
        have heE := (Finset.mem_filter.mp he).1
        have hfE := (Finset.mem_filter.mp hf).1
        have hlo : lo e = lo f := congrArg Prod.fst hef
        have hidx : d e - 1 = d f - 1 :=
          congrArg (fun p : ℝ × (ℕ × Bool) => p.2.1) hef
        have hdir : dir e = dir f :=
          congrArg (fun p : ℝ × (ℕ × Bool) => p.2.2) hef
        have hd : d e = d f := by
          have hpe := hdpos e heE
          have hpf := hdpos f hfE
          omega
        have hhi : hi e = hi f := by
          apply (Erdos101CutProof.interval_card_strictMonoOn V (lo f)).injOn
          · change hi e ∈ V ∧ lo f < hi e
            rw [← hlo]
            exact (hEnds e heE).2
          · exact (hEnds f hfE).2
          · simpa only [d, hlo] using hd
        apply hinj (show e ∈ (E : Set α) from heE) (show f ∈ (E : Set α) from hfE)
        change (a e, b e) = (a f, b f)
        rw [← hrecover e, ← hrecover f, hdir, hlo, hhi]
    simpa only [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool]
      using hbound

  have hshortReal : (short.card : ℝ) ≤ n * (2 * x) := by
    calc
      _ ≤ n * ((k : ℝ) * 2) := by
        change (short.card : ℝ) ≤ (V.card : ℝ) * ((k : ℝ) * 2)
        exact_mod_cast hshort
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hn.le
        linarith only [hk]
  have hsplitNat : short.card + long.card = E.card :=
    Finset.card_filter_add_card_filter_not (s := E) (fun e => d e ≤ k)
  have hsplit : (short.card : ℝ) + (long.card : ℝ) = (E.card : ℝ) := by
    exact_mod_cast hsplitNat
  have hsize : n * (2 * x) + n * (2 * x) ≤ (E.card : ℝ) := by
    calc
      _ = η * n ^ 2 := by
        dsimp only [x]
        ring
      _ ≤ _ := hdense
  have hlong : n * (2 * x) ≤ (long.card : ℝ) := by
    linarith only [hshortReal, hsplit, hsize]

  have hdlong : ∀ e ∈ long, x ≤ (d e : ℝ) := by
    intro e he
    change e ∈ E.filter (fun f => ¬ d f ≤ k) at he
    have hlt : k < d e := lt_of_not_ge (Finset.mem_filter.mp he).2
    have hle : k + 1 ≤ d e := by omega
    have hc : (k : ℝ) + 1 ≤ (d e : ℝ) := by exact_mod_cast hle
    exact (hnext.trans_le hc).le
  have hsumLong : (long.card : ℝ) * x ≤ ∑ e ∈ E, (d e : ℝ) := by
    calc
      _ = ∑ _e ∈ long, x := by simp [nsmul_eq_mul]
      _ ≤ ∑ e ∈ long, (d e : ℝ) := Finset.sum_le_sum hdlong
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun e _ _ => Nat.cast_nonneg (d e))
  have hlower : 2 * (n * x ^ 2) ≤ ∑ e ∈ E, (d e : ℝ) := by
    calc
      _ = (n * (2 * x)) * x := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hlong hx.le).trans hsumLong

  change ∃ t : ℝ, η ^ 2 / 16 * n ^ 2 ≤
    ((E.filter (fun e => lo e < t ∧ t < hi e)).card : ℝ)
  have htarget : η ^ 2 / 16 * n ^ 2 = x ^ 2 := by
    dsimp only [x]
    ring
  rw [htarget]
  by_contra h
  have hcut : ∀ v ∈ V, ((E.filter (fun e => lo e < v ∧ v ≤ hi e)).card : ℝ) ≤ x ^ 2 := by
    intro v _
    obtain ⟨t, htv, ht⟩ := Erdos101CutProof.exists_cut_before V v
    have hsub :
        E.filter (fun e => lo e < v ∧ v ≤ hi e) ⊆ E.filter (fun e => lo e < t ∧ t < hi e) := by
      intro e he
      obtain ⟨heE, hlo, hhi⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr
        ⟨heE, ht (lo e) (hEnds e heE).1 hlo, htv.trans_le hhi⟩
    have htbound : ((E.filter (fun e => lo e < t ∧ t < hi e)).card : ℝ) < x ^ 2 :=
      lt_of_not_ge (fun ht' => h ⟨t, ht'⟩)
    calc
      _ ≤ ((E.filter (fun e => lo e < t ∧ t < hi e)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub)
      _ ≤ _ := htbound.le
  have hswap :
      (∑ e ∈ E, (d e : ℝ)) =
        ∑ v ∈ V, ((E.filter (fun e => lo e < v ∧ v ≤ hi e)).card : ℝ) := by
    dsimp only [d]
    simp_rw [Erdos101CutProof.card_filter_as_sum]
    exact Finset.sum_comm
  have hupper : (∑ e ∈ E, (d e : ℝ)) ≤ n * x ^ 2 := by
    rw [hswap]
    calc
      _ ≤ ∑ _v ∈ V, x ^ 2 := Finset.sum_le_sum hcut
      _ = _ := by simp [n, nsmul_eq_mul]
  have hpos : 0 < n * x ^ 2 := mul_pos hn (pow_pos hx 2)
  linarith only [hlower, hupper, hpos]
