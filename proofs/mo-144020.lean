import OMAStatements.S_mo_144020
import Mathlib

open OMA.S_mo_144020
namespace KoszulProof

variable {c : ℕ} {M D : Type} [AddCommGroup M] [Ring D] [Module D M]
  {i j : Fin c} {s : Finset (Fin c)}

private lemma signIns (hi : i ∉ s) (h : i < j) :
    koszulSign j (insert i s) = -koszulSign j s := by
  unfold koszulSign
  rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp [hi]),
    pow_succ, mul_neg_one]

private lemma signStay (h : j ≤ i) (s : Finset (Fin c)) :
    koszulSign j (insert i s) = koszulSign j s := by
  unfold koszulSign
  rw [Finset.filter_insert, if_neg (not_lt.mpr h)]

private lemma signDel (hi : i ∈ s) (h : i < j) :
    koszulSign j (s.erase i) = -koszulSign j s := by
  have e := signIns (Finset.notMem_erase i s) h
  rw [Finset.insert_erase hi] at e
  omega

private lemma signKeep (hi : i ∈ s) (h : j ≤ i) :
    koszulSign j (s.erase i) = koszulSign j s := by
  simpa only [Finset.insert_erase hi] using (signStay h (s.erase i)).symm

private lemma signSq (i : Fin c) (s : Finset (Fin c)) :
    koszulSign i s * koszulSign i s = 1 := by
  unfold koszulSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma cc0 (i : Fin c) (u : KoszulChain c M) :
    koszulContr i (koszulContr i u) = 0 := by
  funext s
  by_cases h : i ∈ s <;> simp [koszulContr, h]

private lemma cc (i j : Fin c) (u : KoszulChain c M) :
    koszulContr i (koszulContr j u) = -koszulContr j (koszulContr i u) := by
  by_cases e : i = j
  · subst j
    simp [cc0]
  funext s
  by_cases hi : i ∈ s
  · simp [koszulContr, hi]
  by_cases hj : j ∈ s
  · simp [koszulContr, hj]
  simp only [koszulContr, Finset.mem_insert, hi, hj, e, (Ne.symm e), or_self,
    ↓reduceIte, Pi.neg_apply, ← mul_smul]
  rw [Finset.insert_comm j i, ← neg_smul]
  congr 1
  rcases lt_or_gt_of_ne e with h | h
  · rw [signIns hi h, signStay h.le]
    ring
  · rw [signIns hj h, signStay h.le]
    ring

private lemma cw (i j : Fin c) (u : KoszulChain c M) :
    koszulContr i (koszulWedge j u) + koszulWedge j (koszulContr i u) =
      if i = j then u else 0 := by
  funext s
  by_cases e : i = j
  · subst j
    by_cases h : i ∈ s
    · simp [koszulContr, koszulWedge, h, Finset.insert_erase h, signKeep h le_rfl,
        ← mul_smul, signSq]
    · simp [koszulContr, koszulWedge, h, signStay le_rfl, ← mul_smul, signSq]
  by_cases hi : i ∈ s
  · simp [koszulContr, koszulWedge, hi, e]
  by_cases hj : j ∈ s
  · simp only [Pi.add_apply, koszulContr, koszulWedge, hi, hj, Finset.mem_insert,
      Finset.mem_erase, e, or_true, and_false, ↓reduceIte, Pi.zero_apply,
      Finset.erase_insert_of_ne e, ← mul_smul, ← add_smul]
    rcases lt_or_gt_of_ne e with h | h
    · rw [signIns hi h, signKeep hj h.le, mul_neg, mul_comm, neg_add_cancel, zero_smul]
    · rw [signStay h.le, signDel hj h, mul_neg, mul_comm, add_neg_cancel, zero_smul]
  · simp [koszulContr, koszulWedge, hj, e, (Ne.symm e)]

variable (x : Fin c → D) (u : KoszulChain c M)

private lemma decomp :
    koszulDiff x u = ∑ i, x i • koszulContr i u := by
  funext s
  simp [koszulDiff, Finset.sum_apply]

private lemma cSum (i : Fin c) (v : Fin c → KoszulChain c M) :
    koszulContr i (∑ j, v j) = ∑ j, koszulContr i (v j) := by
  funext s
  by_cases h : i ∈ s <;> simp [koszulContr, h, Finset.sum_apply, Finset.smul_sum]

private lemma wSum (i : Fin c) (v : Fin c → KoszulChain c M) :
    koszulWedge i (∑ j, v j) = ∑ j, koszulWedge i (v j) := by
  funext s
  by_cases h : i ∈ s <;> simp [koszulWedge, h, Finset.sum_apply, Finset.smul_sum]

private lemma cMul (i : Fin c) (a : D) (v : KoszulChain c M) :
    koszulContr i (a • v) = a • koszulContr i v := by
  funext s
  by_cases h : i ∈ s <;> simp [koszulContr, h, smul_comm a]

private lemma wMul (i : Fin c) (a : D) (v : KoszulChain c M) :
    koszulWedge i (a • v) = a • koszulWedge i v := by
  funext s
  by_cases h : i ∈ s <;> simp [koszulWedge, h, smul_comm a]

private lemma dSum (v : Fin c → KoszulChain c M) :
    koszulDiff x (∑ j, v j) = ∑ j, koszulDiff x (v j) := by
  simp only [decomp, cSum, Finset.smul_sum]
  rw [Finset.sum_comm]

private lemma dAdd (v : KoszulChain c M) :
    koszulDiff x (u + v) = koszulDiff x u + koszulDiff x v := by
  funext s
  simp only [koszulDiff, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [koszulContr, h, smul_add]

private lemma dSq (hx : ∀ i j, x i * x j = x j * x i) :
    koszulDiff x (koszulDiff x u) = 0 := by
  let f := fun i j => (x i * x j) • koszulContr i (koszulContr j u)
  let g := fun i j => if i < j then f i j else 0
  have split : ∀ i j, f i j = g i j - g j i := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [g, h, h.not_gt]
    · simp [g, f, cc0]
    · simp only [g, h, h.not_gt, ↓reduceIte, zero_sub, f]
      rw [cc i j, hx i j, smul_neg]
  simp only [decomp, cSum, cMul, Finset.smul_sum, smul_smul]
  change ∑ i, ∑ j, f i j = 0
  simp_rw [split, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

private lemma dW (j : Fin c) :
    koszulDiff x (koszulWedge j u) + koszulWedge j (koszulDiff x u) = x j • u := by
  simp only [decomp, wSum, wMul, ← Finset.sum_add_distrib, ← smul_add, cw]
  simp [smul_ite]

private lemma dWC (j k : Fin c) :
    koszulDiff x (koszulWedge k (koszulContr j u)) =
    x k • koszulContr j u + koszulWedge k (koszulContr j (koszulDiff x u)) := by
  have e : koszulContr j (koszulDiff x u) = -koszulDiff x (koszulContr j u) := by
    simp only [decomp, cSum, cMul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [cc j i, smul_neg]
  have wn (v : KoszulChain c M) : koszulWedge k (-v) = -koszulWedge k v := by
    funext s
    by_cases h : k ∈ s <;> simp [koszulWedge, h]
  rw [e, wn, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact dW x (koszulContr j u) k

private lemma lie (θ : D) (A : Fin c → Fin c → D) :
    koszulLieLift θ A u =
      θ • u + ∑ j, ∑ k, A j k • koszulWedge k (koszulContr j u) := by
  funext s
  simp [koszulLieLift, Finset.sum_apply]

private lemma dLie (θ : D) (A : Fin c → Fin c → D)
    (ht : ∀ j, θ * x j - x j * θ = ∑ k, x k * A j k)
    (ha : ∀ i j k, x i * A j k = A j k * x i) :
    koszulDiff x (koszulLieLift θ A u) = koszulLieLift θ A (koszulDiff x u) := by
  have move (j k : Fin c) (v : KoszulChain c M) :
      koszulDiff x (A j k • v) = A j k • koszulDiff x v := by
    simp only [decomp, cMul, Finset.smul_sum, smul_smul, ha]
  have first : koszulDiff x (θ • u) +
      (∑ j, ∑ k, A j k • (x k • koszulContr j u)) = θ • koszulDiff x u := by
    simp only [decomp, cMul, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [← ha, ← Finset.sum_smul, ← ht, sub_smul]
    abel
  rw [lie, lie, dAdd]
  simp only [dSum, move, dWC, smul_add, Finset.sum_add_distrib]
  rw [← add_assoc, first]

private lemma leib (θ : D) (A : Fin c → Fin c → D) (f : D)
    (hf : ∀ j k, A j k * f = f * A j k) :
    koszulLieLift θ A (f • u) =
      f • koszulLieLift θ A u + (θ * f - f * θ) • u := by
  simp only [lie, cMul, wMul, smul_add, Finset.smul_sum, smul_smul, hf, sub_smul]
  abel

private lemma nullH (ξ : Fin c → D) (B : Fin c → Fin c → D)
    (hB : ∀ j k, ξ k * x j - x j * ξ k = B j k) :
    koszulDiff x (koszulNullHomotopy ξ u) + koszulNullHomotopy ξ (koszulDiff x u) =
      koszulLieLift (∑ k, x k * ξ k) B u := by
  have expand (v : KoszulChain c M) :
      koszulNullHomotopy ξ v = ∑ k, koszulWedge k (ξ k • v) := by
    funext s
    rw [Finset.sum_apply]
    rfl
  have corr (k : Fin c) :
      koszulWedge k (ξ k • koszulDiff x u) - koszulWedge k (koszulDiff x (ξ k • u)) =
        ∑ j, B j k • koszulWedge k (koszulContr j u) := by
    simp only [decomp, Finset.smul_sum, cMul, wSum, wMul, ← Finset.sum_sub_distrib,
      smul_smul, ← hB, sub_smul]
  rw [expand, expand, dSum, lie, Finset.sum_smul, Finset.sum_comm (f :=
    fun j k => B j k • koszulWedge k (koszulContr j u)), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← corr, mul_smul, ← dW x (ξ k • u) k]
  abel

private lemma dh (q : ℕ) (hu : IsHomog (q+1) u) : IsHomog q (koszulDiff x u) := by
  intro s hs
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i ∈ s
  · simp [koszulContr, h]
  · have ne : (insert i s).card ≠ q+1 := by simp [Finset.card_insert_of_notMem h, hs]
    simp [koszulContr, h, hu _ ne]

private lemma lh (θ : D) (A : Fin c → Fin c → D) (q : ℕ)
    (hu : IsHomog q u) : IsHomog q (koszulLieLift θ A u) := by
  intro s hs
  unfold koszulLieLift
  rw [hu _ hs, smul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  unfold koszulWedge koszulContr
  split_ifs with hk hj
  · simp
  · have ne : (insert j (s.erase k)).card ≠ q := by
      rw [Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hk]
      have := Finset.card_pos.mpr (show s.Nonempty from ⟨k, hk⟩)
      omega
    simp [hu _ ne]
  · simp

section PBW
open Function
variable {B : Type} [AddCommGroup B] (w : KoszulChain c ((Fin c → ℕ) → B))
  {m : Fin c} {b : Fin c → ℕ}

private def First (m : Fin c) (s : Finset (Fin c)) (b : Fin c → ℕ) : Prop :=
  (m ∈ s ∨ b m ≠ 0) ∧ ∀ j, j < m → j ∉ s ∧ b j = 0

private lemma atFirst (h : First m s b) :
    pbwHomotopy w s b =
      if m ∈ s then w (s.erase m) (update b m (b m + 1)) else 0 := by
  unfold pbwHomotopy
  by_cases hm : m ∈ s
  · have hs : s.Nonempty := ⟨m, hm⟩
    have e : s.min' hs = m := by
      refine le_antisymm (Finset.min'_le s m hm) (le_of_not_gt ?_)
      exact fun lt => (h.2 _ lt).1 (Finset.min'_mem _ _)
    rw [dif_pos hs, e, if_pos hm, if_pos (fun j hj => (h.2 j hj).2)]
  · rw [if_neg hm]
    split_ifs with hs hz
    · have lt : m < s.min' hs := by
        rcases lt_trichotomy m (s.min' hs) with l | e | l
        · exact l
        · exact False.elim (hm (e.symm ▸ Finset.min'_mem _ _))
        · exact False.elim ((h.2 _ l).1 (Finset.min'_mem _ _))
      exact False.elim ((h.1.resolve_left hm) (hz m lt))
    all_goals rfl

private lemma signFirst (h : First m s b) :
    koszulSign m s = 1 := by
  have e : s.filter (· < m) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun j hj lt => (h.2 j lt).1 hj
  simp [koszulSign, e]

private def term (i : Fin c) (s : Finset (Fin c)) (b : Fin c → ℕ) : B :=
  pbwShift i (koszulContr i w s) b

private lemma termEq (hi : 0 < b i) (hs : i ∉ s) :
    term w i s b = koszulSign i s • w (insert i s) (update b i (b i - 1)) := by
  simp [term, pbwShift, koszulContr, hi, hs]

private lemma termZero (h : i ∈ s ∨ b i = 0) : term w i s b = 0 := by
  rcases h with h | h <;> simp [term, pbwShift, koszulContr, h]

private lemma firstStep (h : First m s b) (hi : m ≤ i) :
    First m (insert i s) (update b i (b i - 1)) := by
  constructor
  · rcases hi.eq_or_lt with e | lt
    · exact Or.inl (Finset.mem_insert.mpr (.inl e))
    · simp only [Finset.mem_insert, update_of_ne lt.ne]
      exact h.1.imp_left Or.inr
  · intro j hj
    have ne := (lt_of_lt_of_le hj hi).ne
    simpa [ne, update_of_ne ne] using h.2 j hj

private lemma diagonal (h : First m s b) :
    term (pbwHomotopy w) m s b +
      (if m ∈ s then term w m (s.erase m) (update b m (b m + 1)) else 0) = w s b := by
  by_cases hm : m ∈ s
  · rw [termZero _ (.inl hm), zero_add, if_pos hm, termEq _ (by simp) (by simp),
        signKeep hm le_rfl, signFirst h, one_smul, Finset.insert_erase hm]
    simp [update_idem]
  · have hp := Nat.pos_of_ne_zero (h.1.resolve_left hm)
    rw [if_neg hm, add_zero, termEq _ hp hm, signFirst h, one_smul,
        atFirst _ (firstStep h le_rfl), if_pos (Finset.mem_insert_self _ _),
        Finset.erase_insert hm]
    simp [update_idem, Nat.sub_add_cancel hp]

private lemma offDiag (h : First m s b) (ne : i ≠ m) :
    term (pbwHomotopy w) i s b +
      (if m ∈ s then term w i (s.erase m) (update b m (b m + 1)) else 0) = 0 := by
  by_cases skip : i ∈ s ∨ b i = 0
  · rw [termZero _ skip, zero_add]
    split
    · apply termZero
      simpa [ne, update_of_ne ne] using skip
    · rfl
  push Not at skip
  obtain ⟨hi, hp⟩ := skip
  have lt : m < i := lt_of_le_of_ne (le_of_not_gt (fun l => hp (h.2 i l).2)) ne.symm
  rw [termEq _ (Nat.pos_of_ne_zero hp) hi, atFirst _ (firstStep h lt.le)]
  by_cases hm : m ∈ s
  · have hi' : i ∉ s.erase m := by simp [hi]
    have pos : 0 < update b m (b m + 1) i := by
      rw [update_of_ne ne]
      exact Nat.pos_of_ne_zero hp
    rw [if_pos (Finset.mem_insert_of_mem hm), if_pos hm, termEq _ pos hi',
      Finset.erase_insert_of_ne ne, update_of_ne ne.symm, update_of_ne ne,
      update_comm ne, signDel hm lt, neg_smul, add_neg_cancel]
  · simp [hm, ne.symm]

private lemma contract (s : Finset (Fin c)) (b : Fin c → ℕ) (nz : s ≠ ∅ ∨ b ≠ 0) :
    pbwKoszulDiff (pbwHomotopy w) s b + pbwHomotopy (pbwKoszulDiff w) s b = w s b := by
  let t := Finset.univ.filter (fun i => i ∈ s ∨ b i ≠ 0)
  have mem (i : Fin c) : i ∈ t ↔ i ∈ s ∨ b i ≠ 0 := by simp [t]
  have ht : t.Nonempty := by
    rcases nz with hs | hb
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      exact ⟨i, (mem i).mpr (.inl hi)⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      exact ⟨i, (mem i).mpr (.inr hi)⟩
  let m := t.min' ht
  have h : First m s b := by
    refine ⟨(mem _).mp (Finset.min'_mem _ _), ?_⟩
    intro j lt
    have hj : j ∉ t := fun hj => lt.not_ge (Finset.min'_le _ _ hj)
    simpa [mem] using hj
  rw [atFirst _ h]
  have eq : (if m ∈ s then pbwKoszulDiff w (s.erase m) (update b m (b m + 1)) else 0) =
      ∑ i, if m ∈ s then term w i (s.erase m) (update b m (b m + 1)) else 0 := by
    by_cases hm : m ∈ s <;> simp [hm, pbwKoszulDiff, term]
  rw [eq]
  change (∑ i, term (pbwHomotopy w) i s b) + _ = _
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · exact diagonal w h
  · intro i _ ne
    exact offDiag w h ne

private lemma raiseDeg {q : ℕ} (hw : IsHomog q w) :
    IsHomog (q+1) (pbwHomotopy w) := by
  intro s hs
  funext b
  unfold pbwHomotopy
  split_ifs with h hz
  · have ne : (s.erase (s.min' h)).card ≠ q := by
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]
      have := Finset.card_pos.mpr h
      omega
    rw [hw _ ne]
    rfl
  all_goals rfl

private lemma boundary (hd : pbwKoszulDiff w = 0) (hz : w ∅ 0 = 0) :
    pbwKoszulDiff (pbwHomotopy w) = w := by
  funext s b
  by_cases nz : s ≠ ∅ ∨ b ≠ 0
  · have h := contract w s b nz
    rw [hd] at h
    simpa [pbwHomotopy] using h
  · push Not at nz
    obtain ⟨rfl, rfl⟩ := nz
    simp [pbwKoszulDiff, pbwShift, hz]

private lemma degreeZero (hw : IsHomog 0 w) : pbwKoszulDiff w = 0 := by
  funext s b
  apply Finset.sum_eq_zero
  intro i _
  have h : (insert i s).card ≠ 0 :=
    (Finset.card_pos.mpr (Finset.insert_nonempty _ _)).ne'
  simp [pbwShift, koszulContr, hw _ h]

end PBW

private lemma bimodule (a r : D) (v : KoszulChain c D)
    (ha : ∀ i, a * x i = x i * a) (s : Finset (Fin c)) :
    koszulDiff x (koszulMap (fun p => a * p * r) v) s =
      a * koszulDiff x v s * r := by
  unfold koszulDiff
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s
  · simp [koszulContr, h]
  simp only [koszulContr, h, ↓reduceIte, koszulMap, smul_eq_mul, mul_smul_comm,
    smul_mul_assoc, ← mul_assoc, ha]

private lemma pairing (v : KoszulChain c D) (m : M) (s : Finset (Fin c)) :
    koszulDiff x (koszulMap (fun p => p • m) v) s =
      koszulMap (fun p => p • m) (koszulDiff x v) s := by
  simp only [koszulDiff, koszulMap, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s
  · simp [koszulContr, h]
  simp only [koszulContr, h, ↓reduceIte, koszulMap, smul_eq_mul, mul_smul, smul_assoc]

private lemma signOne (s : Finset (Fin 1)) : koszulSign 0 s = 1 := by
  simp [koszulSign]

private lemma eulerComm (v : KoszulChain 1 (Polynomial ℤ)) :
    polyKoszulDiff (polyEulerLift v) = polyEulerLift (polyKoszulDiff v) := by
  funext s
  by_cases h : (0 : Fin 1) ∈ s <;>
    simp [polyKoszulDiff, polyEulerLift, polyEuler, koszulContr, koszulWedge,
      h, signOne, Finset.insert_erase, Polynomial.derivative_mul, add_comm]

private lemma eulerH (v : KoszulChain 1 (Polynomial ℤ)) (s : Finset (Fin 1)) :
    polyKoszulDiff (koszulWedge 0 (koszulMap Polynomial.derivative v)) s +
      koszulWedge 0 (koszulMap Polynomial.derivative (polyKoszulDiff v)) s =
    polyEulerLift v s := by
  by_cases h : (0 : Fin 1) ∈ s <;>
    simp [polyKoszulDiff, polyEulerLift, polyEuler, koszulContr, koszulWedge,
      koszulMap, h, signOne, Finset.insert_erase, Polynomial.derivative_mul, add_comm]

end KoszulProof

open KoszulProof

theorem OMA.solution : type_of% @OMA.S_mo_144020.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c D M _ _ _ x hx
    refine ⟨fun u => dSq x u hx, fun q u => dh x u q,
      fun j u s => congrFun (dW x u j) s, ?_,
      fun ξ B h u s => congrFun (nullH x u ξ B h) s⟩
    intro θ A ht ha
    refine ⟨fun q u => lh u θ A q, fun u => dLie x u θ A ht ha,
      fun f u s hf => congrFun (leib u θ A f hf) s, ?_⟩
    intro f u s
    simp only [koszulLieLift, smul_add, Finset.smul_sum, mul_smul]
  · intro c B _
    refine ⟨?_, ?_, ?_⟩
    · intro w s b h
      apply contract
      exact h.imp_right fun hb e => hb (Finsupp.ext fun i => congrFun e i)
    · intro q w hw hd
      exact ⟨raiseDeg w hw, boundary w hd (congrFun (hw ∅ (by simp)) 0)⟩
    · intro w hw
      constructor
      · intro hz
        exact ⟨pbwHomotopy w, raiseDeg w hw, boundary w (degreeZero w hw) hz⟩
      · rintro ⟨v, _, rfl⟩
        simp [pbwKoszulDiff, pbwShift]
  · intro c Y D M _ _ _ _ ι x hx
    refine ⟨fun q r v => bimodule x (ι q) r v (hx q), ?_⟩
    intro q r v m s
    exact ⟨mul_smul (v s) r m, mul_smul (ι q) (v s) m, pairing x v m s⟩
  · refine ⟨?_, eulerComm, eulerH⟩
    refine ⟨fun s => if s.card = 1 then 1 else 0, fun s hs => if_neg hs, ?_⟩
    intro e
    have h := congrFun e ∅
    simp [polyKoszulDiff, koszulMap, polyEuler, koszulContr, signOne] at h
    exact Polynomial.X_ne_zero h.symm
