import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1

def erdos1052H3_breaks (l : List ℕ) : ℕ :=
  ((l.zip l.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length

lemma erdos1052H3_breaks_cons (p q : ℕ) (t : List ℕ) :
    erdos1052H3_breaks (p :: q :: t) =
      if p + 1 = 2 * q then erdos1052H3_breaks (q :: t)
      else erdos1052H3_breaks (q :: t) + 1 := by
  have hz : (p :: q :: t).zip (p :: q :: t).tail =
      (p, q) :: (q :: t).zip (q :: t).tail := by
    first
    | rfl
    | simp [List.zip, List.zipWith, List.tail]
  unfold erdos1052H3_breaks
  rw [hz]
  by_cases h : p + 1 = 2 * q <;> simp [h]

lemma erdos1052H3_single (P : ℕ → Prop) (p : ℕ) (hp : 0 < p ∧ P p) :
    p = 1 + 2 ^ (0 : ℕ) * (p - 1) ∧
      ∀ i : ℕ, i ≤ 0 → P (1 + 2 ^ i * (p - 1)) := by
  have hpos := hp.1
  have heq : p = 1 + 2 ^ (0 : ℕ) * (p - 1) := by
    simp only [pow_zero, one_mul]
    omega
  refine ⟨heq, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  rw [hi0, ← heq]
  exact hp.2

lemma erdos1052H3_run (P : ℕ → Prop) (A : ℕ)
    (hA : ∀ b k : ℕ, (∀ i < k, P (1 + 2 ^ i * b)) → k ≤ A)
    (t : List ℕ) :
    ∀ p : ℕ, (∀ x ∈ p :: t, 0 < x ∧ P x) →
      ∃ b k : ℕ, p = 1 + 2 ^ k * b ∧
        (∀ i ≤ k, P (1 + 2 ^ i * b)) ∧
        (p :: t).length ≤ k + 1 + erdos1052H3_breaks (p :: t) * A := by
  induction t with
  | nil =>
      intro p hp
      obtain ⟨heq, hrun⟩ := erdos1052H3_single P p (hp p (by simp))
      exact ⟨p - 1, 0, heq, hrun, by simp [erdos1052H3_breaks]⟩
  | cons q t ih =>
      intro p hp
      obtain ⟨b, k, hq, hrun, hlen⟩ :=
        ih q (fun x hx => hp x (List.mem_cons_of_mem p hx))
      have hc := erdos1052H3_breaks_cons p q t
      have hs : (p :: q :: t).length = (q :: t).length + 1 := by
        simp only [List.length_cons]
      by_cases h : p + 1 = 2 * q
      · have hpow : 2 ^ (k + 1) * b = 2 * (2 ^ k * b) := by
          rw [pow_succ]
          ring
        have heq : p = 1 + 2 ^ (k + 1) * b := by omega
        refine ⟨b, k + 1, heq, ?_, ?_⟩
        · intro i hi
          by_cases hik : i ≤ k
          · exact hrun i hik
          · have hieq : i = k + 1 := by omega
            rw [hieq, ← heq]
            exact (hp p (by simp)).2
        · rw [hs, hc, if_pos h]
          omega
      · obtain ⟨heq, hsingle⟩ := erdos1052H3_single P p (hp p (by simp))
        have hk : k + 1 ≤ A := hA b (k + 1) (fun i hi => hrun i (by omega))
        refine ⟨p - 1, 0, heq, hsingle, ?_⟩
        rw [hs, hc, if_neg h, Nat.add_mul, Nat.one_mul]
        omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1.H3 := by
  unfold H3
  intro P A hA l hl
  cases l with
  | nil => simp
  | cons p t =>
      obtain ⟨b, k, _, hrun, hlen⟩ := erdos1052H3_run P A hA t p hl
      have hk : k + 1 ≤ A := hA b (k + 1) (fun i hi => hrun i (by omega))
      change (p :: t).length ≤ (erdos1052H3_breaks (p :: t) + 1) * A
      rw [Nat.add_mul, Nat.one_mul]
      omega
