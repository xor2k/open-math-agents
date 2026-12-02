import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R2
import Mathlib

/-! Rainbow colouring and minimum-degree core.

A uniformly random 3-colouring of the ground set makes a fixed triple of distinct points
rainbow (in the prescribed order) with probability 1/27, so some colouring keeps at least a
27th of the triples. Then repeatedly delete a vertex of too small degree together with its
triples. Each position's vertices have one colour, so the deleted vertices are distinct, at
most `n` in all, and each removes fewer than `δ n` triples. -/

namespace Core101

open Finset

section
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma count_col (a b d : α) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    (univ.filter (fun c : α → Fin 3 => c a = 0 ∧ c b = 1 ∧ c d = 2)).card
      = 3 ^ (Fintype.card α - 3) := by
  let t : α → Finset (Fin 3) := fun x =>
    if x = a then {0} else if x = b then {1} else if x = d then {2} else univ
  have h1 : (univ.filter (fun c : α → Fin 3 => c a = 0 ∧ c b = 1 ∧ c d = 2))
      = Fintype.piFinset t := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · rintro ⟨h1, h2, h3⟩ x
      by_cases hxa : x = a
      · subst hxa; simp [h1]
      by_cases hxb : x = b
      · subst hxb; simp [hxa, h2, hab.symm]
      by_cases hxd : x = d
      · subst hxd; simp [hxa, hxb, h3, had.symm, hbd.symm]
      simp [hxa, hxb, hxd]
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa using h a
      · simpa [hab.symm] using h b
      · simpa [had.symm, hbd.symm] using h d
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ x, (t x).card = if x ∈ ({a, b, d} : Finset α) then 1 else 3 := by
    intro x
    by_cases hxa : x = a
    · simp [t, hxa]
    by_cases hxb : x = b
    · simp [t, hxa, hxb, hab.symm]
    by_cases hxd : x = d
    · simp [t, hxa, hxb, hxd, had.symm, hbd.symm]
    simp [t, hxa, hxb, hxd]
  simp_rw [h2]
  rw [Finset.prod_ite]
  simp only [prod_const_one, one_mul, prod_const]
  congr 1
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
    card_univ]
  congr 1
  rw [card_insert_of_notMem (by simp [hab, had]), card_pair hbd]

lemma exists_col (F : Finset (α × α × α))
    (hF : ∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ c : α → Fin 3, F.card ≤ 27 * (F.filter
      (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨e0, he0⟩
  · exact ⟨fun _ => 0, by simp⟩
  have hn : 3 ≤ Fintype.card α := by
    obtain ⟨h1, h2, h3⟩ := hF e0 he0
    calc 3 = ({e0.1, e0.2.1, e0.2.2} : Finset α).card := by
          rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
      _ ≤ Fintype.card α := card_le_univ _
  have hsum : ∑ c : α → Fin 3, (F.filter
      (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card
      = F.card * 3 ^ (Fintype.card α - 3) := by
    simp_rw [card_filter]
    rw [Finset.sum_comm]
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨h1, h2, h3⟩ := hF e he
    rw [← count_col e.1 e.2.1 e.2.2 h1 h2 h3, card_filter]
    simp
  have hpow : (3 : ℕ) ^ Fintype.card α = 27 * 3 ^ (Fintype.card α - 3) := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = m + 3 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
    rw [hm]; simp [pow_add]; ring
  have hex := Finset.exists_le_of_sum_le (s := (univ : Finset (α → Fin 3)))
    (f := fun _ => F.card)
    (g := fun c => 27 * (F.filter
      (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card) univ_nonempty (by
      rw [← mul_sum, hsum]
      simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin]
      rw [hpow]; apply le_of_eq; ring)
  obtain ⟨c, -, hc⟩ := hex
  exact ⟨c, hc⟩

/-- the set of triples avoiding the deleted vertices `B` -/
def US (F : Finset (α × α × α)) (B : Finset α) : Finset (α × α × α) :=
  F.filter (fun e => e.1 ∉ B ∧ e.2.1 ∉ B ∧ e.2.2 ∉ B)

lemma step_aux (F : Finset (α × α × α)) (δ : ℝ) (B : Finset α) (x : α) (hx : x ∉ B)
    (p : α × α × α → α)
    (hsub : ∀ f ∈ F, (f.1 = x ∨ f.2.1 = x ∨ f.2.2 = x) → p f = x)
    (hdeg : (((US F B).filter (fun f => p f = x)).card : ℝ) < δ * Fintype.card α)
    (hδ : 0 ≤ δ) (n : ℝ) (hn : n = Fintype.card α)
    (hinv : (F.card : ℝ) - (US F B).card ≤ δ * n * B.card) :
    (F.card : ℝ) - (US F (insert x B)).card ≤ δ * n * (insert x B).card := by
  have hsubset : US F B ⊆ US F (insert x B) ∪ (US F B).filter (fun f => p f = x) := by
    intro f hf
    by_cases h : f ∈ US F (insert x B)
    · exact mem_union_left _ h
    · apply mem_union_right
      rw [mem_filter]
      refine ⟨hf, hsub f (mem_filter.mp hf).1 ?_⟩
      have hf' := mem_filter.mp hf
      by_contra hc
      push_neg at hc
      apply h
      simp only [US, mem_filter, mem_insert, not_or]
      exact ⟨hf'.1, ⟨hc.1, hf'.2.1⟩, ⟨hc.2.1, hf'.2.2.1⟩, ⟨hc.2.2, hf'.2.2.2⟩⟩
  have hc := (card_le_card hsubset).trans (card_union_le _ _)
  have hc' : ((US F B).card : ℝ) ≤ (US F (insert x B)).card +
      ((US F B).filter (fun f => p f = x)).card := by exact_mod_cast hc
  rw [card_insert_of_notMem hx]
  push_cast
  subst hn
  nlinarith


lemma core (δ : ℝ) (hδ : 0 ≤ δ) (F : Finset (α × α × α)) (c : α → Fin 3)
    (hc : ∀ e ∈ F, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) :
    ∃ B : Finset α, ((F.card : ℝ) - (US F B).card ≤ δ * Fintype.card α * B.card) ∧
      ∀ e ∈ US F B,
        δ * (Fintype.card α : ℝ) ≤ (((US F B).filter (fun f => f.1 = e.1)).card : ℝ) ∧
        δ * (Fintype.card α : ℝ) ≤ (((US F B).filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        δ * (Fintype.card α : ℝ) ≤ (((US F B).filter (fun f => f.2.2 = e.2.2)).card : ℝ) := by
  have key : ∀ k : ℕ, ∀ B : Finset α, Fintype.card α - B.card ≤ k →
      ((F.card : ℝ) - (US F B).card ≤ δ * Fintype.card α * B.card) →
      ∃ B : Finset α, ((F.card : ℝ) - (US F B).card ≤ δ * Fintype.card α * B.card) ∧
      ∀ e ∈ US F B,
        δ * (Fintype.card α : ℝ) ≤ (((US F B).filter (fun f => f.1 = e.1)).card : ℝ) ∧
        δ * (Fintype.card α : ℝ) ≤ (((US F B).filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        δ * (Fintype.card α : ℝ) ≤ (((US F B).filter (fun f => f.2.2 = e.2.2)).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro B hB hinv
      refine ⟨B, hinv, ?_⟩
      intro e he
      exfalso
      have hB' : B = univ := eq_univ_of_card B (by
        have := card_le_univ B; omega)
      have := (mem_filter.mp he).2.1
      simp [hB'] at this
    | succ k ih =>
      intro B hB hinv
      by_cases hgood : ∀ e ∈ US F B,
        δ * (Fintype.card α : ℝ) ≤ (((US F B).filter (fun f => f.1 = e.1)).card : ℝ) ∧
        δ * (Fintype.card α : ℝ) ≤ (((US F B).filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        δ * (Fintype.card α : ℝ) ≤ (((US F B).filter (fun f => f.2.2 = e.2.2)).card : ℝ)
      · exact ⟨B, hinv, hgood⟩
      push_neg at hgood
      obtain ⟨e, he, hlt⟩ := hgood
      have he' := mem_filter.mp he
      have hcard : (insert e.1 B).card ≤ 0 ∨ True := Or.inr trivial
      have step : ∃ x ∉ B, ((F.card : ℝ) - (US F (insert x B)).card ≤
          δ * Fintype.card α * (insert x B).card) := by
        by_cases h1 : δ * (Fintype.card α : ℝ) ≤ (((US F B).filter (fun f => f.1 = e.1)).card : ℝ)
        · by_cases h2 : δ * (Fintype.card α : ℝ) ≤
              (((US F B).filter (fun f => f.2.1 = e.2.1)).card : ℝ)
          · have h3 := hlt h1 h2
            refine ⟨e.2.2, he'.2.2.2, step_aux F δ B e.2.2 he'.2.2.2 (fun f => f.2.2) ?_ h3 hδ _ rfl hinv⟩
            intro f hf hx
            have := hc f hf; have := hc e he'.1
            rcases hx with hx | hx | hx
            · exfalso; have := congrArg c hx; simp_all
            · exfalso; have := congrArg c hx; simp_all
            · exact hx
          · push_neg at h2
            refine ⟨e.2.1, he'.2.2.1, step_aux F δ B e.2.1 he'.2.2.1 (fun f => f.2.1) ?_ h2 hδ _ rfl hinv⟩
            intro f hf hx
            have := hc f hf; have := hc e he'.1
            rcases hx with hx | hx | hx
            · exfalso; have := congrArg c hx; simp_all
            · exact hx
            · exfalso; have := congrArg c hx; simp_all
        · push_neg at h1
          refine ⟨e.1, he'.2.1, step_aux F δ B e.1 he'.2.1 (fun f => f.1) ?_ h1 hδ _ rfl hinv⟩
          intro f hf hx
          have := hc f hf; have := hc e he'.1
          rcases hx with hx | hx | hx
          · exact hx
          · exfalso; have := congrArg c hx; simp_all
          · exfalso; have := congrArg c hx; simp_all
      obtain ⟨x, hx, hinv'⟩ := step
      apply ih (insert x B) _ hinv'
      rw [card_insert_of_notMem hx]
      have : B.card < Fintype.card α := by
        by_contra hh
        have := card_le_univ B
        have hB' : B = univ := eq_univ_of_card B (by omega)
        subst hB'; exact hx (mem_univ _)
      omega
  exact key _ ∅ le_rfl (by simp [US])

end
end Core101

open Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R2.H1 := by
  intro η₁ hη S F hF hdist
  classical
  obtain ⟨c, hc⟩ := Core101.exists_col F hdist
  set F' := F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) with hF'
  have hF'c : ∀ e ∈ F', c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2 := fun e he => (mem_filter.mp he).2
  obtain ⟨B, hB, hdeg⟩ := Core101.core (η₁ / 54) (by positivity) F' c hF'c
  have hn : Fintype.card S = S.card := Fintype.card_coe S
  rw [hn] at hB hdeg
  have hBn : (B.card : ℝ) ≤ S.card := by
    have := card_le_univ B
    rw [hn] at this
    exact_mod_cast this
  have hc' : (F.card : ℝ) ≤ 27 * F'.card := by exact_mod_cast hc
  refine ⟨Core101.US F' B, ?_, ?_, ⟨c, ?_⟩, hdeg⟩
  · intro e he
    exact (mem_filter.mp (mem_filter.mp he).1).1
  · have h0 : (0 : ℝ) ≤ η₁ / 54 * S.card := by positivity
    have : η₁ / 54 * S.card * B.card ≤ η₁ / 54 * S.card * S.card :=
      mul_le_mul_of_nonneg_left hBn h0
    nlinarith
  · intro e he
    exact hF'c e (mem_filter.mp he).1
