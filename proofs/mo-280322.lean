import OMAStatements.S_mo_280322
import Mathlib

namespace OMA.S_mo_280322_aux
open OMA.S_mo_280322

def prodF (t : ℤ) : List Bool → ℚ
  | [] => 1
  | a :: s => (1 - 1 / ((t + stepSize a : ℤ) : ℚ) ^ 2) * prodF (t + stepSize a) s

lemma stepSize_cases (a : Bool) : stepSize a = 1 ∨ stepSize a = -1 := by
  cases a <;> simp [stepSize]

lemma variance_formula (q : ℚ) (s : List Bool) : ∀ (t c : ℤ), (s.length : ℤ) < t →
    average (fun r => (r - q) ^ 2) t c s =
      (fraction t c - q) ^ 2 + fraction t c * (1 - fraction t c) * (1 - prodF t s) := by
  induction s with
  | nil => intro t c _; simp [average, prodF]
  | cons a s ih =>
    intro t c hl
    simp only [List.length_cons] at hl
    have hs := stepSize_cases a
    have ht1 : (0:ℚ) < t := by
      have : (0:ℤ) < t := by omega
      exact_mod_cast this
    have h1 := ih (t + stepSize a) (c + stepSize a) (by rcases hs with h | h <;> omega)
    have h2 := ih (t + stepSize a) c (by rcases hs with h | h <;> omega)
    simp only [average, prodF]
    rw [h1, h2]
    rcases hs with h | h
    · simp only [fraction, h]
      push_cast
      have : (t:ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · simp only [fraction, h]
      push_cast
      have : (t:ℚ) + -1 ≠ 0 := by
        have : (1:ℤ) < t := by omega
        have : (1:ℚ) < t := by exact_mod_cast this
        linarith
      field_simp
      ring

def gg (T : ℤ) : ℚ := 1 - 1 / ((T : ℚ)) ^ 2

lemma gg_mono {T U : ℤ} (hT : 1 ≤ T) (hTU : T ≤ U) : gg T ≤ gg U := by
  unfold gg
  have h1 : (1:ℚ) ≤ T := by exact_mod_cast hT
  have h2 : (T:ℚ) ≤ U := by exact_mod_cast hTU
  have : 1 / (U:ℚ) ^ 2 ≤ 1 / (T:ℚ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) h2 2)
  linarith

lemma gg_nonneg {T : ℤ} (hT : 1 ≤ T) : 0 ≤ gg T := by
  unfold gg
  have h1 : (1:ℚ) ≤ T := by exact_mod_cast hT
  have : 1 / (T:ℚ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  linarith

lemma prodF_cons (t : ℤ) (a : Bool) (s : List Bool) :
    prodF t (a :: s) = gg (t + stepSize a) * prodF (t + stepSize a) s := by
  simp [prodF, gg]

lemma stepF : stepSize false = -1 := rfl
lemma stepT : stepSize true = 1 := rfl

lemma count_rep (r a : ℕ) : (List.replicate r false ++ List.replicate a true).count false = r := by
  simp [List.count_replicate]

lemma prodF_nonneg : ∀ (s : List Bool) (t : ℤ), ((s.count false : ℕ) : ℤ) < t → 0 ≤ prodF t s := by
  intro s
  induction s with
  | nil => intro t _; simp [prodF]
  | cons a s ih =>
    intro t ht
    rw [prodF_cons]
    cases a
    · rw [stepF]
      simp only [List.count_cons] at ht
      simp at ht
      have := ih (t + -1) (by omega)
      exact mul_nonneg (gg_nonneg (by omega)) this
    · rw [stepT]
      simp only [List.count_cons] at ht
      simp at ht
      have := ih (t + 1) (by omega)
      exact mul_nonneg (gg_nonneg (by omega)) this

lemma lemE : ∀ (r a : ℕ) (t : ℤ), (r : ℤ) < t →
    prodF t (List.replicate r false ++ List.replicate (a + 1) true) ≤
      prodF t (true :: (List.replicate r false ++ List.replicate a true)) := by
  intro r
  induction r with
  | zero => intro a t _; simp [List.replicate_succ]
  | succ r ih =>
    intro a t ht
    push_cast at ht
    have h1 := ih a (t - 1) (by omega)
    have hQ := prodF_nonneg (List.replicate r false ++ List.replicate a true) t
      (by rw [count_rep]; omega)
    have e1 : prodF (t - 1) (true :: (List.replicate r false ++ List.replicate a true))
        = gg t * prodF t (List.replicate r false ++ List.replicate a true) := by
      rw [prodF_cons, stepT]; congr 2 <;> ring
    have e2 : prodF t (true :: (List.replicate (r+1) false ++ List.replicate a true))
        = gg (t + 1) * (gg t * prodF t (List.replicate r false ++ List.replicate a true)) := by
      rw [prodF_cons, stepT, List.replicate_succ, List.cons_append, prodF_cons, stepF]
      congr 3 <;> ring
    have e3 : prodF t (List.replicate (r+1) false ++ List.replicate (a + 1) true)
        = gg (t - 1) * prodF (t - 1) (List.replicate r false ++ List.replicate (a + 1) true) := by
      rw [List.replicate_succ, List.cons_append, prodF_cons, stepF]; rfl
    rw [e2, e3]
    rw [e1] at h1
    have hg : gg (t - 1) ≤ gg (t + 1) := gg_mono (by omega) (by omega)
    have hg0 : 0 ≤ gg (t - 1) := gg_nonneg (by omega)
    have hg1 : 0 ≤ gg t := gg_nonneg (by omega)
    calc gg (t - 1) * prodF (t - 1) (List.replicate r false ++ List.replicate (a + 1) true)
        ≤ gg (t - 1) * (gg t * prodF t (List.replicate r false ++ List.replicate a true)) :=
          mul_le_mul_of_nonneg_left h1 hg0
      _ ≤ gg (t + 1) * (gg t * prodF t (List.replicate r false ++ List.replicate a true)) :=
          mul_le_mul_of_nonneg_right hg (mul_nonneg hg1 hQ)

lemma lemM : ∀ (s : List Bool) (t : ℤ), ((s.count false : ℕ) : ℤ) < t →
    prodF t (List.replicate (s.count false) false ++ List.replicate (s.count true) true) ≤ prodF t s := by
  intro s
  induction s with
  | nil => intro t _; simp [prodF]
  | cons x s ih =>
    intro t ht
    cases x
    · simp only [List.count_cons] at ht ⊢
      simp at ht ⊢
      rw [List.replicate_succ, List.cons_append, prodF_cons, prodF_cons, stepF]
      exact mul_le_mul_of_nonneg_left (ih (t + -1) (by omega)) (gg_nonneg (by omega))
    · simp only [List.count_cons] at ht ⊢
      simp at ht ⊢
      have h1 := lemE (s.count false) (s.count true) t (by omega)
      have h2 := ih (t + 1) (by omega)
      refine h1.trans ?_
      rw [prodF_cons, prodF_cons, stepT]
      exact mul_le_mul_of_nonneg_left h2 (gg_nonneg (by omega))

end OMA.S_mo_280322_aux

theorem OMA.solution : type_of% @OMA.S_mo_280322.main := by
  intro n c schedule hc hl dev
  have hn : (schedule.length : ℤ) < (n : ℤ) := by exact_mod_cast hl
  have hrf : (OMA.S_mo_280322.removalsFirst schedule).length = schedule.length := by
    simp [OMA.S_mo_280322.removalsFirst, List.length_replicate]
  have f1 := OMA.S_mo_280322_aux.variance_formula (OMA.S_mo_280322.fraction n c) schedule n c hn
  have f2 := OMA.S_mo_280322_aux.variance_formula (OMA.S_mo_280322.fraction n c)
    (OMA.S_mo_280322.removalsFirst schedule) n c (by rw [hrf]; exact hn)
  have hM := OMA.S_mo_280322_aux.lemM schedule n (by
    have : schedule.count false ≤ schedule.length := List.count_le_length
    omega)
  have hnpos : (0:ℚ) < n := by
    have : (0:ℤ) < n := by omega
    exact_mod_cast this
  have hp0 : 0 ≤ OMA.S_mo_280322.fraction n c := by
    unfold OMA.S_mo_280322.fraction; push_cast; positivity
  have hp1 : OMA.S_mo_280322.fraction n c ≤ 1 := by
    unfold OMA.S_mo_280322.fraction; push_cast
    rw [div_le_one hnpos]; exact_mod_cast hc
  show OMA.S_mo_280322.average (fun r => (r - OMA.S_mo_280322.fraction n c) ^ 2) n c schedule ≤ _
  rw [f1, f2]
  have hv : 0 ≤ OMA.S_mo_280322.fraction n c * (1 - OMA.S_mo_280322.fraction n c) :=
    mul_nonneg hp0 (by linarith)
  have := mul_le_mul_of_nonneg_left hM hv
  unfold OMA.S_mo_280322.removalsFirst
  nlinarith
