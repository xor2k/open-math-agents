import OMAStatements.S_mo_26294
import Mathlib

namespace OMA.P_mo_26294
open OMA.S_mo_26294

theorem pairZ2 {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V] (v : ι → V) {i j : ι}
    (hij : i ≠ j) : LinearIndepOn (ZMod 2) v {i, j} ↔ v i ≠ 0 ∧ v j ≠ 0 ∧ v i ≠ v j := by
  constructor
  · intro h
    have hi : v i ≠ 0 := h.ne_zero (by simp)
    have hj : v j ≠ 0 := h.ne_zero (by simp)
    refine ⟨hi, hj, ?_⟩
    have := (linearIndepOn_pair_iff v hij hi).mp h 1
    simpa using this
  · rintro ⟨hi, hj, hne⟩
    rw [linearIndepOn_pair_iff v hij hi]
    intro c
    have hc : c = 0 ∨ c = 1 := by fin_cases c; exacts [Or.inl rfl, Or.inr rfl]
    rcases hc with rfl | rfl
    · simpa using hj.symm
    · simpa using hne

theorem sae_iff {n : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (G : SimpleGraph (Fin n))
    (v : Fin n → V) :
    (∀ S ∈ singletonAndEdgeSets G, LinearIndepOn (ZMod 2) v S) ↔
      (∀ i, v i ≠ 0) ∧ ∀ i j, G.Adj i j → v i ≠ v j := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have := h {i} (Or.inl ⟨i, rfl⟩)
      exact (linearIndepOn_singleton_iff _).mp this
    · have := h {i, j} (Or.inr ⟨i, j, hij, rfl⟩)
      exact ((pairZ2 v hij.ne).mp this).2.2
  · rintro ⟨h1, h2⟩ S (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact (linearIndepOn_singleton_iff _).mpr (h1 i)
    · exact (pairZ2 v hij.ne).mpr ⟨h1 i, h1 j, h2 i j hij⟩

theorem col_iff {n : ℕ} (G : SimpleGraph (Fin n)) (T : Type) [Fintype T] :
    (∃ c : Fin n → T, ∀ i j, G.Adj i j → c i ≠ c j) ↔ G.Colorable (Fintype.card T) := by
  constructor
  · rintro ⟨c, hc⟩
    exact (SimpleGraph.Coloring.mk c (fun {i j} h => hc i j h)).colorable
  · rintro ⟨C⟩
    let e := (Fintype.equivFin T).symm
    refine ⟨fun i => e (C i), fun i j hij heq => ?_⟩
    exact C.valid hij (e.injective heq)

def vec {m : ℕ} (a b : Fin m) : Fin m → ZMod 2 :=
  fun j => (if a = j then 1 else 0) + (if b = j then 1 else 0)

theorem vec_eq_zero {m : ℕ} (a b : Fin m) : vec a b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrFun h a
    simp only [vec, Pi.zero_apply] at this
    by_contra hab
    rw [if_neg (Ne.symm hab)] at this
    exact absurd this (by decide)
  · rintro rfl
    funext j
    simp only [vec, Pi.zero_apply]
    split_ifs <;> decide

theorem vec_eq {m : ℕ} {a b c d : Fin m} (hab : a ≠ b) :
    vec a b = vec c d ↔ s(a, b) = s(c, d) := by
  constructor
  · intro h
    have hcd : c ≠ d := by
      intro hcd; rw [hcd, (vec_eq_zero d d).mpr rfl, vec_eq_zero] at h; exact hab h
    have ha := congrFun h a
    have hb := congrFun h b
    simp only [vec, if_neg hab, if_neg (Ne.symm hab)] at ha hb
    rw [Sym2.eq_iff]
    by_cases hac : c = a <;> by_cases had : d = a <;> by_cases hbc : c = b <;>
      by_cases hbd : d = b <;> simp_all
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · funext j; simp only [vec]; ring

theorem part1 (n r : ℕ) (B : Set (Set (Fin n))) : HasBinaryCover B r ↔
      ∃ K : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ K) ≤ r ∧
          ∀ S ∈ B, ∀ x ∈ K, (∀ i ∉ S, x i = 0) → x = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    let φ := Fintype.linearCombination (ZMod 2) v
    refine ⟨LinearMap.ker φ, ?_, ?_⟩
    · rw [(φ.quotKerEquivRange).finrank_eq]
      exact (Submodule.finrank_le _).trans (by simp)
    · intro S hS x hx hxS
      have h := linearIndepOn_iff.mp (hv S hS)
        ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin n)).symm x) ?_ ?_
      · funext i
        have := congrArg (fun l => l i) h
        simpa using this
      · rw [Finsupp.mem_supported']
        intro i hi
        simpa using hxS i hi
      · rw [Finsupp.linearCombination_eq_fintype_linearCombination_apply]
        exact hx
  · rintro ⟨K, hK, hS⟩
    have cnd : Module.rank (ZMod 2) ((Fin n → ZMod 2) ⧸ K) ≤ Cardinal.mk (Fin r) := by
      rw [← Module.finrank_eq_rank, Cardinal.mk_fin]
      exact_mod_cast hK
    obtain ⟨ψ, hψ⟩ := Module.Free.exists_linearMap_injective_of_linearIndependent_of_rank_le
      (Pi.basisFun (ZMod 2) (Fin r)).linearIndependent cnd
    refine ⟨fun i => ψ (K.mkQ (Pi.single i 1)), fun S hSB => ?_⟩
    show LinearIndepOn (ZMod 2) (fun i => ψ (K.mkQ (Pi.single i 1))) S
    rw [linearIndepOn_iff]
    intro l hl h0
    have e : Finsupp.linearCombination (ZMod 2) (fun i => ψ (K.mkQ (Pi.single i 1))) l
        = ψ (K.mkQ ⇑l) := by
      have h := Finsupp.linearCombination_eq_fintype_linearCombination_apply (ZMod 2)
        (fun i => ψ (K.mkQ (Pi.single i 1))) ⇑l
      rw [show (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin n)).symm ⇑l = l by
        ext; simp] at h
      rw [h, Fintype.linearCombination_apply]
      conv_rhs => rw [← Finset.univ_sum_single (⇑l)]
      simp only [map_sum]
      congr 1
      funext i
      rw [← map_smul, ← map_smul]
      congr 2
      funext j
      simp [Pi.single_apply]
    rw [e] at h0
    have h1 : K.mkQ ⇑l = 0 := hψ (by rw [h0, map_zero])
    have h2 : (⇑l) ∈ K := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1; exact h1
    have h3 := hS S hSB _ h2 (fun i hi => (Finsupp.mem_supported' _ _).mp hl i hi)
    ext i
    exact congrFun h3 i

end OMA.P_mo_26294

open OMA.S_mo_26294 OMA.P_mo_26294 in
theorem OMA.solution : type_of% @OMA.S_mo_26294.main := by
  refine ⟨part1, fun n r G => ⟨?_, ?_⟩⟩
  · have e1 : HasBinaryCover (singletonAndEdgeSets G) r ↔
        ∃ v : Fin n → Fin r → ZMod 2, (∀ i, v i ≠ 0) ∧ ∀ i j, G.Adj i j → v i ≠ v j :=
      exists_congr fun v => sae_iff G v
    have hcard : Fintype.card {w : Fin r → ZMod 2 // w ≠ 0} = 2 ^ r - 1 := by
      simp [Fintype.card_subtype_compl, ZMod.card]
    rw [e1, ← hcard, ← col_iff]
    constructor
    · rintro ⟨v, h1, h2⟩
      exact ⟨fun i => ⟨v i, h1 i⟩, fun i j hij heq => h2 i j hij (congrArg Subtype.val heq)⟩
    · rintro ⟨c, hc⟩
      exact ⟨fun i => (c i).1, fun i => (c i).2, fun i j hij heq => hc i j hij (Subtype.ext heq)⟩
  · have e1 : HasGraphicCover (singletonAndEdgeSets G) r ↔
        ∃ a b : Fin n → Fin (r + 1), (∀ i, vec (a i) (b i) ≠ 0) ∧
          ∀ i j, G.Adj i j → vec (a i) (b i) ≠ vec (a j) (b j) :=
      exists_congr fun a => exists_congr fun b => sae_iff G (fun i => vec (a i) (b i))
    have hcard : Fintype.card {z : Sym2 (Fin (r + 1)) // ¬ z.IsDiag} = (r + 1).choose 2 := by
      rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
    rw [e1, ← hcard, ← col_iff]
    constructor
    · rintro ⟨a, b, h1, h2⟩
      have hne : ∀ i, a i ≠ b i := fun i h => h1 i ((vec_eq_zero _ _).mpr h)
      refine ⟨fun i => ⟨s(a i, b i), by rw [Sym2.mk_isDiag_iff]; exact hne i⟩, ?_⟩
      intro i j hij heq
      apply h2 i j hij
      exact (vec_eq (hne i)).mpr (congrArg Subtype.val heq)
    · rintro ⟨c, hc⟩
      have hex : ∀ i, ∃ p : Fin (r + 1) × Fin (r + 1), s(p.1, p.2) = (c i).1 := by
        intro i
        induction (c i).1 using Sym2.ind with
        | h x y => exact ⟨(x, y), rfl⟩
      choose p hp using hex
      have hne : ∀ i, (p i).1 ≠ (p i).2 := by
        intro i h
        have := (c i).2
        rw [← hp i, Sym2.mk_isDiag_iff] at this
        exact this h
      refine ⟨fun i => (p i).1, fun i => (p i).2, fun i h => hne i ((vec_eq_zero _ _).mp h), ?_⟩
      intro i j hij heq
      apply hc i j hij
      apply Subtype.ext
      rw [← hp i, ← hp j]
      exact (vec_eq (hne i)).mp heq
