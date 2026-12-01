import OMAStatements.S_mo_498134
import Mathlib

namespace OMA.P498134

open OMA.S_mo_498134

lemma twice_inj {d n : ℕ} {a b : Exponent d n} (h : twice a = twice b) : a = b := by
  apply Subtype.ext
  funext i
  have := congrArg (fun x : Exponent d (2 * n) => (x.val i).val) h
  simp only [twice] at this
  apply Fin.ext
  omega

lemma evenCoeff_twice {d n : ℕ} (t : Exponent d n → ℝ) (a : Exponent d n) :
    evenCoeff t (twice a) = t a := by
  unfold evenCoeff
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (twice_inj h)
  · simp

lemma exists_twice {d n : ℕ} (c : Exponent d (2 * n)) (h : ∀ i, Even ((c.val i).val)) :
    ∃ a : Exponent d n, twice a = c := by
  refine ⟨⟨fun i => ⟨(c.val i).val / 2, ?_⟩, ?_⟩, ?_⟩
  · have := (c.val i).isLt
    omega
  · have h1 := c.property
    have h2 : ∑ i : Fin d, (c.val i).val = ∑ i : Fin d, 2 * ((c.val i).val / 2) := by
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨r, hr⟩ := h i
      omega
    rw [← Finset.mul_sum] at h2
    simp only
    omega
  · apply Subtype.ext
    funext i
    apply Fin.ext
    obtain ⟨r, hr⟩ := h i
    simp only [twice]
    omega

def sg (e : Bool) : ℝ := if e then -1 else 1

lemma sum_sg_pow (m : ℕ) : ∑ e : Bool, sg e ^ m = (-1) ^ m + 1 := by
  simp [Fintype.sum_bool, sg]

noncomputable def sgn {d n : ℕ} (ε : Fin d → Bool) (a : Exponent d n) : ℝ :=
  ∏ i, sg (ε i) ^ ((a.val i).val)

lemma sum_sgn {d : ℕ} (m : Fin d → ℕ) :
    ∑ ε : Fin d → Bool, ∏ i, sg (ε i) ^ (m i) = ∏ i, ((-1 : ℝ) ^ (m i) + 1) := by
  classical
  have := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset Bool))
    (fun i (e : Bool) => sg e ^ (m i))
  rw [Fintype.piFinset_univ] at this
  simp only [sum_sg_pow] at this
  exact this.symm

lemma isSOS_aux {d n : ℕ} (f : Exponent d n → ℝ) :
    IsSOS (fun a => squareCoeff f (twice a)) := by
  classical
  set r : ℝ := (Real.sqrt ((2 : ℝ) ^ d))⁻¹ with hr
  have hr2 : r ^ 2 = ((2 : ℝ) ^ d)⁻¹ := by
    rw [hr, inv_pow, Real.sq_sqrt (by positivity)]
  let G : (Fin d → Bool) → Exponent d n → ℝ := fun ε a => r * (sgn ε a * f a)
  have hterm : ∀ c : Exponent d (2 * n), ∀ a b : Exponent d n,
      ∑ ε : Fin d → Bool, (if addsTo a b c then G ε a * G ε b else 0) =
        if addsTo a b c then r ^ 2 * (∏ i, ((-1 : ℝ) ^ ((c.val i).val) + 1)) * (f a * f b) else 0 := by
    intro c a b
    by_cases h : addsTo a b c
    · simp only [h, if_true]
      have h1 : ∀ ε : Fin d → Bool, G ε a * G ε b =
          r ^ 2 * (∏ i, sg (ε i) ^ ((c.val i).val)) * (f a * f b) := by
        intro ε
        have : sgn ε a * sgn ε b = ∏ i, sg (ε i) ^ ((c.val i).val) := by
          unfold sgn
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          rw [← pow_add, h i]
        simp only [G]
        calc r * (sgn ε a * f a) * (r * (sgn ε b * f b))
            = r ^ 2 * (sgn ε a * sgn ε b) * (f a * f b) := by ring
          _ = _ := by rw [this]
      simp only [h1]
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sgn]
    · simp [h]
  have hsum : ∀ c : Exponent d (2 * n), ∑ ε : Fin d → Bool, squareCoeff (G ε) c =
      r ^ 2 * (∏ i, ((-1 : ℝ) ^ ((c.val i).val) + 1)) * squareCoeff f c := by
    intro c
    have : ∀ ε : Fin d → Bool, squareCoeff (G ε) c =
        ∑ a, ∑ b, if addsTo a b c then G ε a * G ε b else 0 := by
      intro ε; unfold squareCoeff; rfl
    simp only [this]
    calc ∑ ε : Fin d → Bool, ∑ a, ∑ b, (if addsTo a b c then G ε a * G ε b else 0)
        = ∑ a, ∑ ε : Fin d → Bool, ∑ b, (if addsTo a b c then G ε a * G ε b else 0) :=
          Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ ε : Fin d → Bool, (if addsTo a b c then G ε a * G ε b else 0) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ b, (if addsTo a b c then
            r ^ 2 * (∏ i, ((-1 : ℝ) ^ ((c.val i).val) + 1)) * (f a * f b) else 0) := by
          simp only [hterm]
      _ = r ^ 2 * (∏ i, ((-1 : ℝ) ^ ((c.val i).val) + 1)) * squareCoeff f c := by
          unfold squareCoeff
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          split_ifs <;> simp
  have key : ∀ c, evenCoeff (fun a => squareCoeff f (twice a)) c =
      ∑ ε : Fin d → Bool, squareCoeff (G ε) c := by
    intro c
    rw [hsum]
    by_cases hc : ∃ a, twice a = c
    · obtain ⟨a0, rfl⟩ := hc
      rw [evenCoeff_twice]
      have hE : (∏ i, ((-1 : ℝ) ^ (((twice a0).val i).val) + 1)) = 2 ^ d := by
        have : ∀ i, ((-1 : ℝ) ^ (((twice a0).val i).val) + 1) = 2 := by
          intro i
          simp only [twice]
          rw [pow_mul]
          norm_num
        simp [this]
      rw [hE, hr2]
      have : ((2 : ℝ) ^ d)⁻¹ * 2 ^ d = 1 := inv_mul_cancel₀ (by positivity)
      rw [this, one_mul]
    · have hE : (∏ i, ((-1 : ℝ) ^ ((c.val i).val) + 1)) = 0 := by
        by_cases hall : ∀ i, Even ((c.val i).val)
        · exact absurd (exists_twice c hall) hc
        · push_neg at hall
          obtain ⟨i, hi⟩ := hall
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          rw [(Nat.not_even_iff_odd.1 hi).neg_one_pow]
          norm_num
      rw [hE, mul_zero, zero_mul]
      unfold evenCoeff
      apply Finset.sum_eq_zero
      intro a _
      rw [if_neg (fun h => hc ⟨a, h⟩)]
  refine ⟨Fintype.card (Fin d → Bool), fun i => G ((Fintype.equivFin (Fin d → Bool)).symm i), fun c => ?_⟩
  rw [key c]
  exact (Equiv.sum_comp (Fintype.equivFin (Fin d → Bool)).symm (fun ε => squareCoeff (G ε) c)).symm

end OMA.P498134

theorem OMA.solution : type_of% @OMA.S_mo_498134.main := by
  intro d n q
  constructor
  · intro H f
    have := H (fun a => OMA.S_mo_498134.squareCoeff f (OMA.S_mo_498134.twice a))
      (OMA.P498134.isSOS_aux f)
    simpa using this
  · intro H t ht
    obtain ⟨k, g, hg⟩ := ht
    have h1 : ∀ a, t a = ∑ i, OMA.S_mo_498134.squareCoeff (g i) (OMA.S_mo_498134.twice a) := by
      intro a
      rw [← hg, OMA.P498134.evenCoeff_twice]
    calc (0 : ℝ) ≤ ∑ i, ∑ a, q a * OMA.S_mo_498134.squareCoeff (g i) (OMA.S_mo_498134.twice a) :=
          Finset.sum_nonneg fun i _ => H (g i)
      _ = ∑ a, q a * t a := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [h1 a, Finset.mul_sum]
