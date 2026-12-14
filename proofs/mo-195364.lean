import OMAStatements.S_mo_195364
import Mathlib

open OMA.S_mo_195364 Polynomial

namespace SLPProof

lemma transport {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (k : ℕ) (x : R)
    (h : HasRingSLP k x) : HasRingSLP k (φ x) := by
  obtain ⟨v, h0, hx, step⟩ := h
  refine ⟨fun i => φ (v i), by simp [h0], by simp [hx], ?_⟩
  intro i
  obtain ⟨a, b, ha, hb, hop⟩ := step i
  refine ⟨a, b, ha, hb, ?_⟩
  rcases hop with e | e | e <;> simp [e]

lemma factorialRoot (m : ℕ) (f : Polynomial ℤ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ m → f.IsRoot (j : ℤ)) :
    (m.factorial : ℤ) ∣ f.eval 0 := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr (h (m+1) (by omega) le_rfl)
    have hg : ∀ j : ℕ, 1 ≤ j → j ≤ m → g.IsRoot (j : ℤ) := by
      intro j hj hjm
      have e := h j hj (by omega)
      simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C] at e
      exact (mul_eq_zero.mp e).resolve_left (by omega)
    obtain ⟨a, ha⟩ := ih g hg
    refine ⟨-a, ?_⟩
    rw [eval_mul, eval_sub, eval_X, eval_C, ha, Nat.factorial_succ, Nat.cast_mul]
    ring

lemma atZero (k : ℕ) (f : Polynomial ℤ) (h : HasPolySLP k f) :
    HasRingSLP (k+1) (f.eval 0) := by
  obtain ⟨v, h0, h1, hf, step⟩ := h
  refine ⟨fun i => (v i).eval 0, by simp [h0], by simp [hf], ?_⟩
  intro i
  induction i using Fin.cases with
  | zero =>
    refine ⟨0, 0, le_rfl, le_rfl, Or.inr (Or.inl ?_)⟩
    change (v 1).eval 0 = (v 0).eval 0 - (v 0).eval 0
    simp [h1]
  | succ i =>
    obtain ⟨a, b, ha, hb, hop⟩ := step i
    refine ⟨a, b, ha, hb, ?_⟩
    change (v ⟨i.val + 2, by omega⟩).eval 0 = _ ∨
      (v ⟨i.val + 2, by omega⟩).eval 0 = _ ∨ (v ⟨i.val + 2, by omega⟩).eval 0 = _
    rcases hop with e | e | e <;> simp [e]

lemma intSharp (k : ℕ) : HasRingSLP (k+1) ((2 : ℤ) ^ (2 ^ k)) := by
  refine ⟨fun i => if i.val = 0 then 1 else 2 ^ (2 ^ (i.val - 1)),
    by simp, by simp, ?_⟩
  intro i
  refine ⟨i.castSucc, i.castSucc, le_rfl, le_rfl, ?_⟩
  by_cases h : i.val = 0
  · left
    norm_num [h]
  · right
    right
    simp only [Fin.val_castSucc, Nat.succ_ne_zero, h, ↓reduceIte, Nat.add_sub_cancel]
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ i.val by omega), pow_succ]
    rw [pow_mul, sq]

lemma polySharp (k : ℕ) : HasPolySLP k (X ^ (2 ^ k)) := by
  refine ⟨fun i => if i.val = 0 then 1 else X ^ (2 ^ (i.val - 1)),
    by simp, by simp, by simp, ?_⟩
  intro i
  refine ⟨⟨i.val+1, by omega⟩, ⟨i.val+1, by omega⟩, le_rfl, le_rfl, Or.inr (Or.inr ?_)⟩
  simp [pow_succ (2 : ℕ) i.val, pow_mul, sq]

lemma intBound (k : ℕ) (n : ℤ) (h : HasRingSLP k n) : |n| ≤ (2 : ℤ) ^ (2 ^ k) := by
  obtain ⟨v, h0, rfl, step⟩ := h
  suffices H : ∀ t : ℕ, t ≤ k → ∀ j : Fin (k+1), j.val ≤ t →
      |v j| ≤ (2 : ℤ) ^ (2 ^ t) from H k le_rfl _ le_rfl
  intro t
  induction t with
  | zero =>
    intro _ j hj
    have e : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    norm_num [e, h0]
  | succ t ih =>
    intro ht j hj
    let B := (2 : ℤ) ^ (2 ^ t)
    have hB : 2 ≤ B := le_self_pow₀ (by norm_num) (by positivity)
    have hsum : B + B ≤ B * B := by nlinarith
    rw [pow_succ (2 : ℕ), pow_mul, sq]
    change |v j| ≤ B * B
    by_cases hjt : j.val ≤ t
    · exact (ih (by omega) j hjt).trans (by linarith)
    obtain ⟨a, b, ha, hb, hop⟩ := step ⟨t, ht⟩
    have A : |v a| ≤ B := ih (by omega) a ha
    have D : |v b| ≤ B := ih (by omega) b hb
    have e : j = ⟨t+1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e]
    rcases hop with op | op | op
    · rw [op]
      exact (abs_add_le _ _).trans ((add_le_add A D).trans hsum)
    · rw [op, sub_eq_add_neg]
      exact (abs_add_le _ _).trans ((add_le_add A (by rwa [abs_neg] : |-v b| ≤ B)).trans hsum)
    · rw [op, abs_mul]
      exact mul_le_mul A D (abs_nonneg _) (by linarith)

lemma polyBound (k : ℕ) (f : Polynomial ℤ) (h : HasPolySLP k f) :
    f.natDegree ≤ 2 ^ k := by
  obtain ⟨v, h0, h1, rfl, step⟩ := h
  suffices H : ∀ t : ℕ, t ≤ k → ∀ j : Fin (k+2), j.val ≤ t+1 →
      (v j).natDegree ≤ 2 ^ t from H k le_rfl _ le_rfl
  intro t
  induction t with
  | zero =>
    intro _ j hj
    have e : j = 0 ∨ j = 1 := by
      by_cases h : j.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by simp; omega))
    rcases e with rfl | rfl <;> simp [h0, h1]
  | succ t ih =>
    intro ht j hj
    rw [pow_succ]
    by_cases hjt : j.val ≤ t+1
    · have := ih (by omega) j hjt
      omega
    obtain ⟨a, b, ha, hb, hop⟩ := step ⟨t, ht⟩
    have A := ih (by omega) a ha
    have D := ih (by omega) b hb
    have e : j = ⟨t+2, by omega⟩ := Fin.ext (by simp; omega)
    rw [e]
    rcases hop with op | op | op
    · rw [op]
      exact (natDegree_add_le _ _).trans (by omega)
    · rw [op]
      exact (natDegree_sub_le _ _).trans (by omega)
    · rw [op]
      exact (natDegree_mul_le).trans (by omega)

end SLPProof

open SLPProof

theorem OMA.solution : type_of% @OMA.S_mo_195364.main := by
  refine ⟨?_, ?_, ?_, ⟨intBound, intSharp⟩, ⟨polyBound, polySharp⟩⟩
  · intro R S _ _ φ k x h
    exact transport φ k x h
  · intro k m N p M h hm hN hp hpm hpn hn
    have hdiv : p ∣ M.natAbs := by
      apply Int.natCast_dvd.mp
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (by omega) hpm)) hm
    have hg := Nat.gcd_dvd_right M.natAbs N
    refine ⟨transport (Int.castRingHom (ZMod N)) k M h,
      hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hN) (Nat.dvd_gcd hdiv hpn)),
      lt_of_le_of_ne (Nat.le_of_dvd hN hg) ?_, hg⟩
    intro he
    apply hn
    apply Int.natCast_dvd.mpr
    exact he ▸ Nat.gcd_dvd_left M.natAbs N
  · intro k m f h hf roots
    obtain ⟨a, ha⟩ := factorialRoot m f roots
    refine ⟨a, ?_, ha, ha ▸ atZero k f h⟩
    intro e
    simp [e] at ha
    exact hf ha
