import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H1_R1
open EuclideanGeometry MvPolynomial

lemma erdos101_pos_totalDegree_of_nonunit
    (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) (hn : ¬ IsUnit F) :
    0 < F.totalDegree := by
  by_contra h
  have hd : F.totalDegree = 0 := by omega
  have hconst : F = C (F.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : F.coeff 0 ≠ 0 := by
    intro hz
    exact hF (hconst.trans (by simp [hz]))
  apply hn
  rw [hconst]
  exact IsUnit.map (C : ℝ →+* MvPolynomial (Fin 2) ℝ) (isUnit_iff_ne_zero.mpr hc)

lemma erdos101_irreducible_cover
    (n : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) (hd : F.totalDegree ≤ n) :
    ∃ P : Finset (MvPolynomial (Fin 2) ℝ),
      P.card ≤ n ∧
      (∀ Q ∈ P, Irreducible Q ∧ Q.totalDegree ≤ n) ∧
      ∀ v : Fin 2 → ℝ, eval v F = 0 → ∃ Q ∈ P, eval v Q = 0 := by
  classical
  revert F
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hF hd
    by_cases hu : IsUnit F
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro v hv
      exact ((IsUnit.map (eval v) hu).ne_zero hv).elim
    rcases irreducible_or_factor hu with hI | ⟨G, H, hGu, hHu, rfl⟩
    · refine ⟨{F}, ?_, ?_, ?_⟩
      · rw [Finset.card_singleton]
        have hpos := erdos101_pos_totalDegree_of_nonunit F hF hu
        omega
      · intro Q hQ
        have hEq : Q = F := Finset.mem_singleton.mp hQ
        subst Q
        exact ⟨hI, hd⟩
      · intro v hv
        exact ⟨F, Finset.mem_singleton_self F, hv⟩
    · have hG : G ≠ 0 := by
        intro hz
        exact hF (by simp [hz])
      have hH : H ≠ 0 := by
        intro hz
        exact hF (by simp [hz])
      have hGp := erdos101_pos_totalDegree_of_nonunit G hG hGu
      have hHp := erdos101_pos_totalDegree_of_nonunit H hH hHu
      have hsum : G.totalDegree + H.totalDegree ≤ n := by
        simpa only [totalDegree_mul_of_isDomain hG hH] using hd
      obtain ⟨PG, hPG, hIG, hZG⟩ :=
        ih G.totalDegree (by omega) G hG le_rfl
      obtain ⟨PH, hPH, hIH, hZH⟩ :=
        ih H.totalDegree (by omega) H hH le_rfl
      refine ⟨PG ∪ PH, (Finset.card_union_le PG PH).trans (by omega), ?_, ?_⟩
      · intro Q hQ
        rcases Finset.mem_union.mp hQ with hQ | hQ
        · exact ⟨(hIG Q hQ).1, (hIG Q hQ).2.trans (by omega)⟩
        · exact ⟨(hIH Q hQ).1, (hIH Q hQ).2.trans (by omega)⟩
      · intro v hv
        rw [MvPolynomial.eval_mul] at hv
        rcases mul_eq_zero.mp hv with hv | hv
        · obtain ⟨Q, hQ, hz⟩ := hZG v hv
          exact ⟨Q, Finset.mem_union.mpr (Or.inl hQ), hz⟩
        · obtain ⟨Q, hQ, hz⟩ := hZH v hv
          exact ⟨Q, Finset.mem_union.mpr (Or.inr hQ), hz⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H1_R1.H1 := by
  classical
  unfold H1
  intro d S F hF hd hS A hA hmarks
  obtain ⟨P, hPcard, hPdeg, hPzero⟩ := erdos101_irreducible_cover d F hF hd
  have hex : ∀ L : ↥A, ∃ x : Fin 3 → ℝ²,
      Function.Injective x ∧ ∀ i, x i ∈ S ∧ x i ∈ L.val := by
    intro L
    have hc : Fintype.card (Fin 3) ≤ (S.filter (fun p => p ∈ L.val)).card := by
      simpa only [Fintype.card_fin] using hmarks L.val L.property
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hc
    refine ⟨e, e.injective, ?_⟩
    intro i
    have hi : e i ∈ S.filter (fun p => p ∈ L.val) := he ⟨i, rfl⟩
    exact Finset.mem_filter.mp hi
  choose x hxinj hxmem using hex
  have hlabels : ∀ (L : ↥A) (i : Fin 3), ∃ Q : ↥P,
      eval (fun j => x L i j) Q.val = 0 := by
    intro L i
    obtain ⟨Q, hQ, hz⟩ :=
      hPzero (fun j => x L i j) (hS (x L i) (hxmem L i).1)
    exact ⟨⟨Q, hQ⟩, hz⟩
  choose label hlabel using hlabels
  let fiber (Q : Fin 3 → ↥P) : Finset ↥A :=
    Finset.univ.filter (fun L => label L = Q)
  have huniv : (Finset.univ : Finset (Fin 3 → ↥P)).Nonempty := by
    obtain ⟨L, hL⟩ := hA
    exact ⟨label ⟨L, hL⟩, Finset.mem_univ _⟩
  obtain ⟨Q, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 3 → ↥P))
      (fun R => (fiber R).card) huniv
  have hcount : Fintype.card ↥A ≤ Fintype.card (Fin 3 → ↥P) * (fiber Q).card := by
    by_contra h
    have hlt : ∃ R : Fin 3 → ↥P, (fiber Q).card < (fiber R).card :=
      Fintype.exists_lt_card_fiber_of_mul_lt_card (f := label) (lt_of_not_ge h)
    obtain ⟨R, hR⟩ := hlt
    exact (not_lt_of_ge (hmax R (Finset.mem_univ R))) hR
  have hclasses : Fintype.card (Fin 3 → ↥P) ≤ (d + 1)^3 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_left (hPcard.trans (Nat.le_succ d)) 3
  let forget : ↥A ↪ AffineSubspace ℝ ℝ² := ⟨Subtype.val, Subtype.val_injective⟩
  let B := (fiber Q).map forget
  have hB : B ⊆ A := by
    intro M hM
    have hm : M ∈ (fiber Q).map forget := hM
    obtain ⟨L, _, hLM⟩ := Finset.mem_map.mp hm
    change L.val = M at hLM
    subst M
    exact L.property
  have hBcard : A.card ≤ (d + 1)^3 * B.card := by
    simpa only [B, Finset.card_map, Fintype.card_coe] using
      hcount.trans (Nat.mul_le_mul_right (fiber Q).card hclasses)
  refine ⟨fun i => (Q i).val, fun i => hPdeg (Q i).val (Q i).property,
    B, hB, hBcard, ?_⟩
  intro M hM
  have hm : M ∈ (fiber Q).map forget := hM
  obtain ⟨L, hL, hLM⟩ := Finset.mem_map.mp hm
  change L.val = M at hLM
  subst M
  have hLf : L ∈ Finset.univ.filter (fun K : ↥A => label K = Q) := hL
  have hEq : label L = Q := (Finset.mem_filter.mp hLf).2
  refine ⟨x L, hxinj L, ?_⟩
  intro i
  refine ⟨(hxmem L i).1, (hxmem L i).2, ?_⟩
  change eval (fun j => x L i j) (Q i).val = 0
  rw [← hEq]
  exact hlabel L i
