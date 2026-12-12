import OMAStatements.S_mo_462382
import Mathlib

open OMA.S_mo_462382

namespace BorelProof

variable {n N : ℕ} {F : CompleteFan n} {p : PLFunction F}

lemma fs (f : Fin n → ℚ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc f]

lemma lower (f : Fin (N+1) → ℚ) (x : ℚ) :
    x ≤ finMin f ↔ ∀ k, x ≤ f k := by
  induction N with
  | zero => simp [finMin, Fin.forall_fin_one]
  | succ N ih =>
    rw [finMin, le_min_iff, ih]
    exact ⟨fun h k => Fin.lastCases h.2 h.1 k,
      fun h => ⟨fun k => h k.castSucc, h _⟩⟩

lemma mc (x : ℚ) : finMin (N := N) (fun _ => x) = x :=
  le_antisymm ((lower _ _).mp le_rfl 0) ((lower _ _).mpr fun _ => le_rfl)

lemma bd (p : PLFunction F) (s : F.ConeIdx) (J : Fin n → Fin (N+1))
    (u : Fin n → Fin (N+1) → ℚ) :
    borelDot (fun i k => (borelSlope N p s J i k : ℚ)) u =
      dot (fun i => (p.slope s i : ℚ)) (fun i => -u i (J i)) := by
  simp [borelDot, dot, fs, borelSlope, ite_mul]

lemma base (h : IsBorelStrictlyConvex N p) : IsStrictlyConvex p := by
  intro s v
  have hv : borelFiberProj (N := N) (fun i _ => -v i) = v := by
    funext i
    simp [borelFiberProj, mc]
  simpa [bd, borelVal, borelInCone, hv, mc] using
    h s (fun _ => 0) (fun i _ => -v i)

lemma positive (hn : 1 ≤ N) (h : IsBorelStrictlyConvex N p) :
    AllSlopesPositive p := by
  intro s i
  let u : Fin n → Fin (N+1) → ℚ := fun j k => if j = i ∧ k = 0 then 1 else 0
  have hm (j : Fin n) : finMin (u j) = 0 := by
    have hk : (Fin.last N) ≠ 0 := by
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    apply le_antisymm
    · simpa [u, hk] using (lower (u j) _).mp le_rfl (Fin.last N)
    · apply (lower _ _).mpr
      intro k
      unfold u
      split <;> norm_num
  have hz : p.val (fun _ => 0) = 0 := by
    rw [p.linear_on_cone s _ (F.zero_mem s)]
    simp [dot, fs]
  obtain ⟨hl, he⟩ := h s (fun _ => 0) u
  have ht := lt_of_le_of_ne hl (by
    intro e
    have := ((he.mp e.symm).2 i)
    rw [hm] at this
    simp [u] at this)
  rw [bd] at ht
  have hu : borelFiberProj u = fun _ => 0 := by
    funext j
    simp [borelFiberProj, hm]
  rw [borelVal, hu, hz] at ht
  simpa [dot, fs, u, mul_ite, neg_lt_zero] using ht

lemma increase (hp : AllSlopesPositive p) (s : F.ConeIdx) (v w : Fin n → ℚ)
    (hle : ∀ i, v i ≤ w i) (hlt : ∃ i, v i < w i) :
    dot (fun i => (p.slope s i : ℚ)) v < dot (fun i => (p.slope s i : ℚ)) w := by
  have h (i : Fin n) : 0 < (p.slope s i : ℚ) := by exact_mod_cast hp s i
  simp only [dot, fs]
  obtain ⟨i, hi⟩ := hlt
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (h j).le)
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi (h i)⟩

lemma liftConvex (h : IsStrictlyConvex p) (hp : 1 ≤ N → AllSlopesPositive p) :
    IsBorelStrictlyConvex N p := by
  intro s J u
  rw [bd, borelVal, borelInCone]
  by_cases he : ∀ i, u i (J i) = finMin (u i)
  · have eq : (fun i => -u i (J i)) = borelFiberProj u := by
      funext i
      rw [he]
      rfl
    rw [eq, and_iff_left he]
    exact h s _
  · obtain ⟨i, hi⟩ := not_forall.mp he
    have hn : 1 ≤ N := by
      cases N with
      | zero =>
        have hj : J i = 0 := by omega
        exact False.elim (hi (by rw [hj, finMin]))
      | succ => omega
    have hl (j : Fin n) : finMin (u j) ≤ u j (J j) := (lower _ _).mp le_rfl _
    have ht := increase (hp hn) s (fun j => -u j (J j)) (borelFiberProj u)
      (fun j => neg_le_neg (hl j)) ⟨i, neg_lt_neg (lt_of_le_of_ne (hl i) (Ne.symm hi))⟩
    have hs := ht.trans_le (h s _).1
    exact ⟨hs.le, iff_of_false hs.ne' (fun a => he a.2)⟩

lemma criterion (hn : 1 ≤ N) :
    IsBorelStrictlyConvex N p ↔ IsStrictlyConvex p ∧ AllSlopesPositive p :=
  ⟨fun h => ⟨base h, positive hn h⟩, fun h => liftConvex h.1 (fun _ => h.2)⟩

lemma twist (h : IsStrictlyConvex p) (c : Fin n → ℤ) :
    IsStrictlyConvex (shiftPL p c) := by
  intro s v
  simpa [shiftPL, dot, fs, add_mul, Finset.sum_add_distrib] using
    (show IsStrictlyConvex p from h) s v

lemma mono (hf : HasInteriorPoints F) (h : IsStrictlyConvex p) :
    AllSlopesPositive p ↔ StrictCoordIncreasing p.val := by
  constructor
  · intro hp v w hl ht
    obtain ⟨s, hs⟩ := F.complete v
    rw [p.linear_on_cone s v hs]
    exact (increase hp s v w hl ht).trans_le (h s w).1
  · intro hm s i
    obtain ⟨v, hv, hr⟩ := hf s
    obtain ⟨a, ha, hw⟩ := hr i
    let w := fun j => if j = i then v j + a else v j
    have ht := hm v w (by intro j; unfold w; split <;> linarith)
      ⟨i, by simp [w, ha]⟩
    rw [p.linear_on_cone s v hv, p.linear_on_cone s w hw] at ht
    have eq (j : Fin n) : w j = v j + if j = i then a else 0 := by
      by_cases e : j = i <;> simp [w, e]
    simp only [dot, fs, eq, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, lt_add_iff_pos_right] at ht
    exact_mod_cast pos_of_mul_pos_left ht ha.le

def lineFan : CompleteFan 1 where
  ConeIdx := Bool
  inCone b v := if b then 0 ≤ v 0 else v 0 ≤ 0
  zero_mem b := by simp
  cone_smul b c hc v hv := by
    cases b <;> simp at hv ⊢
    · exact mul_nonpos_of_nonneg_of_nonpos hc hv
    · exact mul_nonneg hc hv
  cone_add b u v hu hv := by
    cases b <;> simp at hu hv ⊢ <;> linarith
  complete v := by
    rcases le_total 0 (v 0) with h | h
    · exact ⟨true, by simpa⟩
    · exact ⟨false, by simpa⟩

def hinge : PLFunction lineFan where
  val v := max 0 (v 0)
  slope b _ := cond b 1 0
  linear_on_cone b v hv := by
    change Bool at b
    cases b <;> simp [lineFan, dot, fs] at hv ⊢ <;> exact hv

lemma exampleConvex : IsStrictlyConvex hinge := by
  intro b v
  change Bool at b
  cases b <;> simp [hinge, lineFan, dot, fs]

end BorelProof

open BorelProof

theorem OMA.solution : type_of% @OMA.S_mo_462382.main := by
  refine ⟨fun _ _ _ _ hn => criterion hn, ?_, ?_, ?_, fun _ _ _ => mono, ?_⟩
  · intro n F p
    exact ⟨base, fun h => liftConvex h (by omega)⟩
  · intro n N M F p hn hm
    rw [criterion hn, criterion hm]
  · intro n m N F e p he h
    let c : Fin n → ℤ := fun i => (∑ k, |p.slope (e k) i|) + 1
    refine ⟨c, liftConvex (twist h c) ?_⟩
    intro _ s i
    obtain ⟨k, rfl⟩ := he s
    have hl := Finset.single_le_sum (f := fun j => |p.slope (e j) i|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ k)
    change 0 < p.slope (e k) i + c i
    unfold c
    linarith [neg_le_abs (p.slope (e k) i)]
  · refine ⟨lineFan, hinge, exampleConvex, fun h => ?_⟩
    have ht := positive (by decide : 1 ≤ 1) h false 0
    exact (lt_irrefl (0 : ℤ)) ht
