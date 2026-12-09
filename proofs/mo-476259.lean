import OMAStatements.S_mo_476259
import Mathlib

namespace OMA_Helpers
open Polynomial

def f (n j : ℕ) : ℤ := ∑ V ∈ (Finset.Icc 1 n).powersetCard j,
  ∏ v ∈ V with Even (V.filter (fun u => u < v)).card, (v : ℤ)

lemma key (n : ℕ) (V : Finset ℕ) (hV : V ⊆ Finset.Icc 1 n) :
    ∏ v ∈ (insert (n+1) V) with Even ((insert (n+1) V).filter (fun u => u < v)).card, (v:ℤ)
      = (if Even V.card then ((n+1:ℕ):ℤ) else 1) *
        ∏ v ∈ V with Even (V.filter (fun u => u < v)).card, (v:ℤ) := by
  have hn : n+1 ∉ V := fun h => by
    have := hV h
    simp at this
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_insert hn]
  have h1 : (insert (n+1) V).filter (fun u => u < n+1) = V := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h | h, h2⟩
      · omega
      · exact h
    · intro h
      have := hV h
      simp at this
      exact ⟨Or.inr h, by omega⟩
  have h2 : ∀ v ∈ V, (insert (n+1) V).filter (fun u => u < v) = V.filter (fun u => u < v) := by
    intro v hv
    have := hV hv
    simp at this
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h | h, h2⟩
      · omega
      · exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩
      exact ⟨Or.inr h, h2⟩
  have h3 : ∏ x ∈ V, (if Even ((insert (n+1) V).filter (fun u => u < x)).card then (x:ℤ) else 1)
      = ∏ x ∈ V, (if Even (V.filter (fun u => u < x)).card then (x:ℤ) else 1) :=
    Finset.prod_congr rfl (fun v hv => by rw [h2 v hv])
  rw [h1, h3]

lemma step (n j : ℕ) : f (n+1) (j+1) = f n (j+1) +
    (if Even j then ((n+1:ℕ):ℤ) else 1) * f n j := by
  unfold f
  have hI : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : n+1 ∉ Finset.Icc 1 n := by simp
  have hdisj : Disjoint ((Finset.Icc 1 n).powersetCard (j+1))
      (((Finset.Icc 1 n).powersetCard j).image (insert (n+1))) := by
    rw [Finset.disjoint_left]
    intro V h1 h2
    rw [Finset.mem_powersetCard] at h1
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 h2
    exact hn (h1.1 (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (insert (n+1)) (((Finset.Icc 1 n).powersetCard j : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro x hx y hy h
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hx hy
    have hxn : n+1 ∉ x := fun h' => hn (hx.1 h')
    have hyn : n+1 ∉ y := fun h' => hn (hy.1 h')
    have := congrArg (fun s => Finset.erase s (n+1)) h
    simpa [Finset.erase_insert hxn, Finset.erase_insert hyn] using this
  rw [hI, Finset.powersetCard_succ_insert hn, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro V hV
  rw [Finset.mem_powersetCard] at hV
  rw [key n V hV.1, hV.2]

lemma f_zero_right (n : ℕ) : f n 0 = 1 := by simp [f]

lemma f_zero_left (m : ℕ) : f 0 (m+1) = 0 := by
  unfold f
  have : (Finset.Icc 1 0).powersetCard (m+1) = ∅ := Finset.powersetCard_eq_empty.2 (by simp)
  rw [this]
  simp

lemma rec2 (n k : ℕ) : f (n+2) (2*k+2) = 2 * f (n+1) (2*k+2) - f n (2*k+2) + (n+1) * f n (2*k) := by
  have h1 : f (n+2) (2*k+2) = f (n+1) (2*k+2) +
      (if Even (2*k+1) then ((n+1+1:ℕ):ℤ) else 1) * f (n+1) (2*k+1) := step (n+1) (2*k+1)
  have h2 : f (n+1) (2*k+2) = f n (2*k+2) +
      (if Even (2*k+1) then ((n+1:ℕ):ℤ) else 1) * f n (2*k+1) := step n (2*k+1)
  have h3 : f (n+1) (2*k+1) = f n (2*k+1) +
      (if Even (2*k) then ((n+1:ℕ):ℤ) else 1) * f n (2*k) := step n (2*k)
  have e1 : ¬ Even (2*k+1) := Nat.not_even_two_mul_add_one k
  have e2 : Even (2*k) := even_two_mul k
  rw [if_neg e1] at h1 h2
  rw [if_pos e2] at h3
  push_cast at h3
  linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_476259.main := by
  intro G h0 h1 hrec n k
  open OMA_Helpers in
  have main : ∀ n, (∀ k, (G n).coeff k = f n (2*k)) ∧ (∀ k, (G (n+1)).coeff k = f (n+1) (2*k)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro k
        rw [h0, Polynomial.coeff_one]
        rcases k with _ | m
        · simp [f_zero_right]
        · have e : f 0 (2*(m+1)) = 0 := by
            rw [show 2*(m+1) = 2*m+1+1 by ring]
            exact f_zero_left _
          simp [e]
      · intro k
        rw [h1, Polynomial.coeff_one]
        rcases k with _ | m
        · simp [f_zero_right]
        · have e : f 1 (2*m+2) = 0 := by
            have := step 0 (2*m+1)
            rw [f_zero_left, f_zero_left] at this
            simpa using this
          simp [show 2*(m+1) = 2*m+2 by ring, e]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hr := hrec (n+1) (by omega)
      simp only [Nat.add_sub_cancel] at hr
      have hc : ((n+1:ℕ):Polynomial ℤ) = Polynomial.C ((n+1:ℕ):ℤ) := by simp
      have hG : G (n+2) = G (n+1) + G (n+1) - G n + Polynomial.C ((n+1:ℕ):ℤ) * (Polynomial.X * G n) := by
        rw [← hc]
        linear_combination hr
      intro k
      rw [show n + 1 + 1 = n + 2 by rfl, hG]
      rcases k with _ | k
      · simp [ih.1 0, ih.2 0, f_zero_right]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, ih.1, ih.2]
        rw [show 2 * (k+1) = 2*k+2 by ring, rec2]
        push_cast
        ring
  exact (main n).1 k
