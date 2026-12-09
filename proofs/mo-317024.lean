import OMAStatements.S_mo_317024
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_317024

instance (N : ℕ) (μ : Finset ℕ) : Decidable (IsMotif N μ) := by
  unfold IsMotif; infer_instance

def RD (N : ℕ) (μ ν : Finset ℕ) : Prop :=
  ∃ R ∈ μ.powerset, ν = (μ \ R) ∪ R.image (fun x => N - x)

instance (N : ℕ) (μ ν : Finset ℕ) : Decidable (RD N μ ν) := by
  unfold RD; infer_instance

lemma refl_iff (N : ℕ) (μ ν : Finset ℕ) : Reflects N μ ν ↔ RD N μ ν := by
  simp [Reflects, RD]

lemma en (N b a : ℕ) (h : b ≠ a) : energy N {b, a} = b * (N - b) + a * (N - a) := by
  unfold energy; rw [Finset.sum_pair h]

lemma mk (N : ℕ) (μ ν : Finset ℕ) (h1 : IsMotif N μ) (h2 : IsMotif N ν)
    (h3 : energy N μ = energy N ν) (h4 : ¬ RD N μ ν) (h5 : ¬ RD N ν μ) :
    ∃ e, Accidental N e :=
  ⟨energy N μ, μ, ν, h1, h2, rfl, h3.symm, fun h => h4 ((refl_iff _ _ _).1 h),
    fun h => h5 ((refl_iff _ _ _).1 h)⟩

lemma small6 : ∀ N, N ≤ 6 → ∀ μ ∈ (Finset.Icc 1 5).powerset, ∀ ν ∈ (Finset.Icc 1 5).powerset,
    IsMotif N μ → IsMotif N ν → energy N μ = energy N ν → RD N μ ν ∨ RD N ν μ := by
  decide +kernel

lemma smallc (N : ℕ) (h7 : 7 ≤ N) (h : N ≤ 17) : ∃ e, Accidental N e := by
  interval_cases N
  · exact mk 7 {1,6} {3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mk 8 {3,5} {1,4,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mk 9 {1,4} {2,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mk 10 {5} {1,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mk 11 {4} {1,9} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mk 12 {1,6} {2,9} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mk 13 {6} {1,3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mk 14 {6} {2,12} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mk 15 {1,7} {2,4} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mk 16 {7} {1,4} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mk 17 {2,8} {3,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma fam (N b c : ℕ) (h1 : 3*c+4 = N+b) (h2 : 1 ≤ b) (h3 : 2*c+7 ≤ N) :
    Accidental N (energy N {b, c+3}) := by
  refine ⟨{b,c+3}, {b+1,c}, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      omega
  · constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      omega
  · rw [en _ _ _ (by omega), en _ _ _ (by omega)]
    zify [show b ≤ N by omega, show c + 3 ≤ N by omega, show b + 1 ≤ N by omega,
      show c ≤ N by omega]
    have hN : (N:ℤ) = 3*c+4-b := by omega
    rw [hN]; ring
  · rintro ⟨R, hR, h⟩
    have hc : c ∈ ({b+1,c} : Finset ℕ) := by simp
    rw [h] at hc
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at hc
    rcases hc with ⟨hm, _⟩ | ⟨r, hr, hrc⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · have := hR hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
  · rintro ⟨R, hR, h⟩
    have hc : c + 3 ∈ ({b,c+3} : Finset ℕ) := by simp
    rw [h] at hc
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at hc
    rcases hc with ⟨hm, _⟩ | ⟨r, hr, hrc⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · have := hR hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega

lemma mono (N c c' b b' : ℕ) (h1 : 3*c+4 = N+b) (h2 : 3*c'+4 = N+b') (hb : 1 ≤ b)
    (hc : 2*c+7 ≤ N) (hc' : 2*c'+7 ≤ N) (hlt : c < c') :
    energy N {b, c+3} < energy N {b', c'+3} := by
  rw [en _ _ _ (by omega), en _ _ _ (by omega)]
  zify [show b ≤ N by omega, show c + 3 ≤ N by omega, show b' ≤ N by omega,
    show c' + 3 ≤ N by omega]
  have hb1 : (b:ℤ) = 3*c+4-N := by omega
  have hb2 : (b':ℤ) = 3*c'+4-N := by omega
  have hlt' : (c:ℤ) < c' := by exact_mod_cast hlt
  have a1 : (2*c+7:ℤ) ≤ N := by exact_mod_cast hc
  have a2 : (2*c'+7:ℤ) ≤ N := by exact_mod_cast hc'
  have hp : (0:ℤ) < 10*N-30-10*(c+c') := by linarith
  rw [hb1, hb2]
  nlinarith [mul_pos (sub_pos.2 hlt') hp]

lemma large (N : ℕ) (h : 18 ≤ N) : ∃ S : Finset ℕ, 1 ≤ S.card ∧ N/6-2 ≤ S.card ∧
    ∀ e ∈ S, Accidental N e := by
  have hinj : Set.InjOn (fun c => energy N {3*c+4-N, c+3})
      (Finset.Icc ((N-1)/3) ((N-7)/2) : Set ℕ) := by
    intro c hc c' hc' hcc
    simp only [Finset.coe_Icc, Set.mem_Icc] at hc hc'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have := mono N c c' (3*c+4-N) (3*c'+4-N) (by omega) (by omega) (by omega) (by omega)
        (by omega) hl
      exact absurd hcc (ne_of_lt this)
    · have := mono N c' c (3*c'+4-N) (3*c+4-N) (by omega) (by omega) (by omega) (by omega)
        (by omega) hl
      exact absurd hcc.symm (ne_of_lt this)
  refine ⟨(Finset.Icc ((N-1)/3) ((N-7)/2)).image (fun c => energy N {3*c+4-N, c+3}), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨c, hc, rfl⟩ := he
    rw [Finset.mem_Icc] at hc
    exact fam N (3*c+4-N) c (by omega) (by omega) (by omega)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_317024.main := by
  refine ⟨?_, ?_⟩
  · intro N hN e ⟨μ, ν, hμ, hν, he, he2, hn1, hn2⟩
    have s1 : μ ∈ (Finset.Icc 1 5).powerset := Finset.mem_powerset.2 (fun x hx => by
      have := hμ.1 x hx
      simp only [Finset.mem_Icc]; omega)
    have s2 : ν ∈ (Finset.Icc 1 5).powerset := Finset.mem_powerset.2 (fun x hx => by
      have := hν.1 x hx
      simp only [Finset.mem_Icc]; omega)
    rcases OMA_Helpers.small6 N hN μ s1 ν s2 hμ hν (he.trans he2.symm) with h | h
    · exact hn1 ((OMA_Helpers.refl_iff _ _ _).2 h)
    · exact hn2 ((OMA_Helpers.refl_iff _ _ _).2 h)
  · intro N hN
    by_cases h : N ≤ 17
    · obtain ⟨e, he⟩ := OMA_Helpers.smallc N hN h
      refine ⟨{e}, ?_, ?_, ?_⟩
      · rw [Finset.card_singleton]
      · rw [Finset.card_singleton]; omega
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx; exact he
    · exact OMA_Helpers.large N (by omega)
