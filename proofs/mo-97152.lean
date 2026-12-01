import OMAStatements.S_mo_97152

open Nat.Partrec (Code)
open OMA.S_mo_97152

namespace OMA.S_mo_97152

private def haltsWithin (c : Code) (k : ℕ) : Bool :=
  (Code.evaln k c 0).isSome

private theorem halts_iff (c : Code) :
    (c.eval 0).Dom ↔ ∃ k, haltsWithin c k = true := by
  simp only [Part.dom_iff_mem, Code.evaln_complete, haltsWithin, Option.isSome_iff_exists,
    Option.mem_def]
  exact exists_comm

private def firstBelow (c : Code) (k : ℕ) : ℕ :=
  (List.range k).findIdx (haltsWithin c)

private theorem firstBelow_eq_end {c : Code} {k : ℕ}
    (h : ∀ j < k, haltsWithin c j = false) : firstBelow c k = k := by
  unfold firstBelow
  calc
    _ = (List.range k).length :=
      List.findIdx_eq_length_of_false (fun j hj => h j (List.mem_range.mp hj))
    _ = k := List.length_range

private theorem firstBelow_eq_first {c : Code} {k t : ℕ} (htk : t < k)
    (ht : haltsWithin c t = true) (hmin : ∀ j < t, haltsWithin c j = false) :
    firstBelow c k = t := by
  rw [firstBelow, List.findIdx_eq (by simpa only [List.length_range] using htk)]
  simpa only [List.getElem_range] using And.intro ht hmin

private def approximation (c : Code) (k : ℕ) : ℕ :=
  if firstBelow c k < k then Nat.pair (Encodable.encode (1 : ℤ)) (firstBelow c k)
  else Nat.pair (Encodable.encode (0 : ℤ)) 0

private theorem approximation_primrec : Primrec₂ approximation := by
  have hhalts : Primrec₂ haltsWithin :=
    (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))).to₂
  have hfirst : Primrec (fun a : Code × ℕ => firstBelow a.1 a.2) :=
    Primrec.list_findIdx (Primrec.list_range.comp Primrec.snd)
      (hhalts.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.ite (Primrec.nat_lt.comp hfirst Primrec.snd)
    (Primrec.encode.comp ((Primrec.const (Encodable.encode (1 : ℤ))).pair hfirst))
    (Primrec.const _)).to₂

-- The constant is zero for a divergent computation and decreases with the first halting bound.
private noncomputable def haltValue (c : Code) : ℝ := by
  classical
  exact if h : ∃ k, haltsWithin c k = true then 1 / ((Nat.find h : ℝ) + 1) else 0

private theorem haltValue_pos (c : Code) : 0 < haltValue c ↔ (c.eval 0).Dom := by
  rw [halts_iff, haltValue]
  split_ifs with h
  · simp only [h, iff_true]
    positivity
  · simp [h]

private theorem approximation_spec (c : Code) (k : ℕ) :
    |rationalValue (approximation c k) - haltValue c| ≤ 1 / ((k : ℝ) + 1) := by
  have hz : rationalValue (Nat.pair (Encodable.encode (0 : ℤ)) 0) = 0 := by
    simp only [rationalValue, Nat.unpair_pair, Denumerable.ofNat_encode, Int.cast_zero, zero_div]
  unfold haltValue
  split_ifs with h
  · have hmin : ∀ j < Nat.find h, haltsWithin c j = false :=
      fun j hj => Bool.eq_false_iff.mpr (Nat.find_min h hj)
    by_cases htk : Nat.find h < k
    · have hf := firstBelow_eq_first htk (Nat.find_spec h) hmin
      simp only [approximation, hf, if_pos htk, rationalValue, Nat.unpair_pair,
        Denumerable.ofNat_encode, Int.cast_one, sub_self, abs_zero]
      positivity
    · have hkt : k ≤ Nat.find h := le_of_not_gt htk
      have hf := firstBelow_eq_end (fun j hj => hmin j (hj.trans_le hkt))
      simp only [approximation, hf, lt_irrefl, if_false, hz, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      have hcast : (k : ℝ) ≤ (Nat.find h : ℝ) := by exact_mod_cast hkt
      exact add_le_add_left hcast 1
  · have hf : firstBelow c k = k := firstBelow_eq_end fun j _ =>
      Bool.eq_false_iff.mpr (fun hj => h ⟨j, hj⟩)
    simp only [approximation, hf, lt_irrefl, if_false, hz, sub_self, abs_zero]
    positivity

private theorem approximation_codes :
    ∃ build : Code → Code, Computable build ∧
      ∀ c n, (build c).eval n = Part.some (approximation c n.unpair.2) := by
  let program : ℕ → ℕ := fun n =>
    approximation (Denumerable.ofNat Code n.unpair.1) n.unpair.2.unpair.2
  have hprogram : Primrec program := approximation_primrec.comp
    ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair))
    ((Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair))
  obtain ⟨base, hbase⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hprogram.to_comp.partrec)
  refine ⟨fun c => base.curry (Encodable.encode c),
    Code.primrec₂_curry.to_comp.comp (Computable.const base) Computable.encode, ?_⟩
  intro c n
  rw [Code.eval_curry, hbase]
  simp [program, Denumerable.ofNat_encode, PFun.coe_val]

end OMA.S_mo_97152

theorem OMA.solution : type_of% @OMA.S_mo_97152.main := by
  classical
  intro h
  obtain ⟨tester, htester⟩ := h
  obtain ⟨build, hbuild, heval⟩ := approximation_codes
  have hrep (c : Code) : Represents (build c) (fun _ => haltValue c) := by
    intro x k _
    refine ⟨approximation c k, ?_, approximation_spec c k⟩
    simp [heval]
  apply ComputablePred.halting_problem 0
  apply Computable.computablePred
  have hpart := Code.eval_part.comp (Computable.const tester) (Computable.encode.comp hbuild)
  have hbool : Computable₂ (fun (_ : Code) (n : ℕ) => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide.to_comp.to₂
  apply (hpart.map hbool).of_eq_tot
  intro c
  have hpos : (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < haltValue c) ↔ (c.eval 0).Dom :=
    ⟨fun hp => (haltValue_pos c).mp (hp 0 (by simp)),
      fun hd _ _ => (haltValue_pos c).mpr hd⟩
  rcases htester (build c) (fun _ => haltValue c) continuousOn_const (hrep c) with
    ⟨h1, hp⟩ | ⟨h0, hp⟩
  · exact (Part.mem_map_iff _).mpr ⟨1, h1, by simp [hpos.mp hp]⟩
  · have hd : ¬ (c.eval 0).Dom := fun hd => hp (hpos.mpr hd)
    exact (Part.mem_map_iff _).mpr ⟨0, h0, by simp [hd]⟩
