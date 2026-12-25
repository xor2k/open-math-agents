import OMAStatements.S_arxiv_2010_11135
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2010_11135

def Good {n p : ℕ} (D R : ShadowParams n p) : Prop :=
  ambientInvariant D = ambientInvariant R ∧ surfaceEuler D = surfaceEuler R ∧
  (∀ i, D.m i ≤ R.m i) ∧ (∀ i, D.c i ≤ R.c i) ∧ (∀ j, D.v j ≤ R.v j)

lemma sum_upd {n : ℕ} (v : Fin n → ℕ) (j : Fin n) :
    (∑ k, ((Function.update v j (v j + 1) k : ℕ) : ℤ)) = (∑ k, (v k : ℤ)) + 1 := by
  have h : ∀ k, ((Function.update v j (v j + 1) k : ℕ) : ℤ)
      = (v k : ℤ) + if k = j then 1 else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  simp [h, Finset.sum_add_distrib]

lemma le_upd {n : ℕ} (v : Fin n → ℕ) (j k : Fin n) :
    v k ≤ Function.update v j (v j + 1) k := by
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

lemma upd_le {n : ℕ} (v w : Fin n → ℕ) (j : Fin n) (h : ∀ k, v k ≤ w k) (hj : v j < w j)
    (k : Fin n) : Function.update v j (v j + 1) k ≤ w k := by
  by_cases hk : k = j
  · subst hk; simpa using hj
  · simpa [hk] using h k

lemma upd_bd {n : ℕ} (v : Fin n → ℕ) (j k : Fin n) :
    Function.update v j (v j + 1) k ≤ v k + 1 := by
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

lemma good_move {n p : ℕ} {D R : ShadowParams n p} (h : ForwardMove D R) : Good D R := by
  cases h with
  | coreStab i _ hg hm hb hc hv =>
    have := sum_upd D.m i
    simp only [Fin.sum_univ_three] at this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [ambientInvariant, hg, hm]; push_cast; linarith
    · simp only [surfaceEuler, hb, hc, hv]
    · intro k; rw [hm]; exact le_upd _ _ _
    · intro k; rw [hc]
    · intro k; rw [hv]
  | interiorPert i _ hg hm hb hc hv =>
    have := sum_upd D.c i
    simp only [Fin.sum_univ_three] at this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [ambientInvariant, hg, hm]
    · simp only [surfaceEuler, hb, hc, hv]; push_cast; linarith
    · intro k; rw [hm]
    · intro k; rw [hc]; exact le_upd _ _ _
    · intro k; rw [hv]
  | markovPert j _ hg hm hb hc hv =>
    have := sum_upd D.v j
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [ambientInvariant, hg, hm]
    · simp only [surfaceEuler, hb, hc, hv, this]; push_cast; linarith
    · intro k; rw [hm]
    · intro k; rw [hc]
    · intro k; rw [hv]; exact le_upd _ _ _

lemma good_reach {n p : ℕ} {D R : ShadowParams n p}
    (h : Relation.ReflTransGen ForwardMove D R) : Good D R := by
  induction h with
  | refl => exact ⟨rfl, rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
  | tail _ h2 ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    obtain ⟨a', b', c', d', e'⟩ := good_move h2
    exact ⟨a.trans a', b.trans b', fun i => (c i).trans (c' i), fun i => (d i).trans (d' i),
      fun i => (e i).trans (e' i)⟩

lemma good_le {n p : ℕ} {D R : ShadowParams n p} (h : Good D R) : D.g ≤ R.g ∧ D.b ≤ R.b := by
  obtain ⟨a, b, c, d, e⟩ := h
  have hs : (∑ k, (D.v k : ℤ)) ≤ ∑ k, (R.v k : ℤ) :=
    Finset.sum_le_sum fun k _ => by exact_mod_cast e k
  have := c 0; have := c 1; have := c 2
  have := d 0; have := d 1; have := d 2
  simp only [ambientInvariant, surfaceEuler] at a b
  constructor <;> omega

lemma step {n p : ℕ} (N : ℕ) (ih : ∀ (D R : ShadowParams n p), Good D R →
      R.g + R.b + 1 ≤ D.g + D.b + N → Relation.ReflTransGen ForwardMove D R)
      (D R : ShadowParams n p) (h : Good D R) (hN : R.g + R.b ≤ D.g + D.b + N) :
      Relation.ReflTransGen ForwardMove D R := by
  have key : ∀ D' : ShadowParams n p, ForwardMove D D' → D'.g + D'.b = D.g + D.b + 1 →
      (∀ i, D'.m i ≤ R.m i) → (∀ i, D'.c i ≤ R.c i) → (∀ i, D'.v i ≤ R.v i) →
      Relation.ReflTransGen ForwardMove D R := by
    intro D' hf hs h1 h2 h3
    have g' := good_move hf
    have hG : Good D' R := ⟨g'.1.symm.trans h.1, g'.2.1.symm.trans h.2.1, h1, h2, h3⟩
    exact Relation.ReflTransGen.head hf (ih D' R hG (by omega))
  obtain ⟨a, b, c, d, e⟩ := h
  by_cases h1 : ∃ i, D.m i < R.m i
  · obtain ⟨i, hi⟩ := h1
    exact key ⟨D.g + 1, Function.update D.m i (D.m i + 1), D.b, D.c, D.v,
      fun k => by have := upd_bd D.m i k; have := D.hm k; omega, D.hc⟩
      (.coreStab _ i _ rfl rfl rfl rfl rfl) (by dsimp only; omega) (upd_le _ _ _ c hi) d e
  by_cases h2 : ∃ i, D.c i < R.c i
  · obtain ⟨i, hi⟩ := h2
    exact key ⟨D.g, D.m, D.b + 1, Function.update D.c i (D.c i + 1), D.v, D.hm,
      fun k => by have := upd_bd D.c i k; have := D.hc k; omega⟩
      (.interiorPert _ i _ rfl rfl rfl rfl rfl) (by dsimp only; omega) c (upd_le _ _ _ d hi) e
  by_cases h3 : ∃ i, D.v i < R.v i
  · obtain ⟨i, hi⟩ := h3
    exact key ⟨D.g, D.m, D.b + 1, D.c, Function.update D.v i (D.v i + 1), D.hm,
      fun k => by have := D.hc k; omega⟩
      (.markovPert _ i _ rfl rfl rfl rfl rfl) (by dsimp only; omega) c d (upd_le _ _ _ e hi)
  push Not at h1 h2 h3
  have e1 : D.m = R.m := funext fun i => le_antisymm (c i) (h1 i)
  have e2 : D.c = R.c := funext fun i => le_antisymm (d i) (h2 i)
  have e3 : D.v = R.v := funext fun i => le_antisymm (e i) (h3 i)
  simp only [ambientInvariant, surfaceEuler, e1, e2, e3] at a b
  have e4 : D.g = R.g := by omega
  have e5 : D.b = R.b := by omega
  have : D = R := by
    cases D; cases R
    simp only at e1 e2 e3 e4 e5
    subst e1 e2 e3 e4 e5
    rfl
  rw [this]

lemma reach {n p : ℕ} (N : ℕ) : ∀ (D R : ShadowParams n p), Good D R →
    R.g + R.b ≤ D.g + D.b + N → Relation.ReflTransGen ForwardMove D R := by
  induction N with
  | zero => exact step 0 (fun D R h hh => by have := good_le h; omega)
  | succ N ih => exact step (N + 1) (fun D R h hh => ih D R h (by omega))

lemma good_iff {n p : ℕ} {D R : ShadowParams n p} :
    Relation.ReflTransGen ForwardMove D R ↔ Good D R :=
  ⟨good_reach, fun h => reach (R.g + R.b) D R h (by omega)⟩

lemma equiv_inv {n p : ℕ} {D R : ShadowParams n p} (h : MoveEquiv D R) :
    ambientInvariant D = ambientInvariant R ∧ surfaceEuler D = surfaceEuler R := by
  unfold MoveEquiv at h
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ h2 ih =>
    rcases h2 with h2 | h2
    · exact ⟨ih.1.trans (good_move h2).1, ih.2.trans (good_move h2).2.1⟩
    · exact ⟨ih.1.trans (good_move h2).1.symm, ih.2.trans (good_move h2).2.1.symm⟩

lemma fwd {n p : ℕ} {D R : ShadowParams n p} (h : Relation.ReflTransGen ForwardMove D R) :
    Relation.ReflTransGen ShadowMove D R ∧ Relation.ReflTransGen ShadowMove R D := by
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ h2 ih => exact ⟨ih.1.tail (Or.inl h2), Relation.ReflTransGen.head (Or.inr h2) ih.2⟩

lemma equiv_of_common {n p : ℕ} {D₁ D₂ D₃ : ShadowParams n p}
    (h1 : Relation.ReflTransGen ForwardMove D₁ D₃)
    (h2 : Relation.ReflTransGen ForwardMove D₂ D₃) : MoveEquiv D₁ D₂ :=
  (fwd h1).1.trans (fwd h2).2

lemma exists_join {n p : ℕ} (D₁ D₂ : ShadowParams n p)
    (ha : ambientInvariant D₁ = ambientInvariant D₂) (hb : surfaceEuler D₁ = surfaceEuler D₂) :
    ∃ D₃ : ShadowParams n p, Good D₁ D₃ ∧ Good D₂ D₃ ∧
      ∀ R, Good D₁ R → Good D₂ R → ParamLe D₃ R := by
  have hs : (∑ k, (D₁.v k : ℤ)) ≤ ∑ k, ((max (D₁.v k) (D₂.v k) : ℕ) : ℤ) :=
    Finset.sum_le_sum fun k _ => by exact_mod_cast le_max_left _ _
  obtain ⟨s, hs'⟩ := Int.le.dest hs
  let G := D₁.g + (max (D₁.m 0) (D₂.m 0) - D₁.m 0) + (max (D₁.m 1) (D₂.m 1) - D₁.m 1)
    + (max (D₁.m 2) (D₂.m 2) - D₁.m 2)
  let B := D₁.b + (max (D₁.c 0) (D₂.c 0) - D₁.c 0) + (max (D₁.c 1) (D₂.c 1) - D₁.c 1)
    + (max (D₁.c 2) (D₂.c 2) - D₁.c 2) + s
  let D₃ : ShadowParams n p := ⟨G, fun i => max (D₁.m i) (D₂.m i), B,
    fun i => max (D₁.c i) (D₂.c i), fun i => max (D₁.v i) (D₂.v i),
    by
      intro i
      have := D₁.hm i
      fin_cases i <;> simp only [G] <;> simp at this ⊢ <;> omega,
    by
      intro i
      have := D₁.hc i
      fin_cases i <;> simp only [B] <;> simp at this ⊢ <;> omega⟩
  have g1 : Good D₁ D₃ := by
    refine ⟨?_, ?_, fun i => le_max_left _ _, fun i => le_max_left _ _, fun i => le_max_left _ _⟩
    · simp only [ambientInvariant, D₃, G]; omega
    · simp only [surfaceEuler, D₃, B]; omega
  have g2 : Good D₂ D₃ := ⟨ha.symm.trans g1.1, hb.symm.trans g1.2.1,
    fun i => le_max_right _ _, fun i => le_max_right _ _, fun i => le_max_right _ _⟩
  refine ⟨D₃, g1, g2, fun R h1 h2 => ?_⟩
  have g3 : Good D₃ R := ⟨g1.1.symm.trans h1.1, g1.2.1.symm.trans h1.2.1,
    fun i => max_le (h1.2.2.1 i) (h2.2.2.1 i), fun i => max_le (h1.2.2.2.1 i) (h2.2.2.2.1 i),
    fun i => max_le (h1.2.2.2.2 i) (h2.2.2.2.2 i)⟩
  exact ⟨(good_le g3).1, g3.2.2.1, (good_le g3).2, g3.2.2.2.1, g3.2.2.2.2⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_11135.main := by
  intro n p D₁ D₂
  simp only [OMA_Helpers.good_iff]
  refine ⟨⟨OMA_Helpers.equiv_inv, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨D₃, h1, h2, _⟩ := OMA_Helpers.exists_join D₁ D₂ h.1 h.2
    exact OMA_Helpers.equiv_of_common (OMA_Helpers.good_iff.2 h1) (OMA_Helpers.good_iff.2 h2)
  · exact OMA_Helpers.exists_join D₁ D₂ (OMA_Helpers.equiv_inv h).1 (OMA_Helpers.equiv_inv h).2
  · obtain ⟨D₃, h1, h2, _⟩ := h
    exact OMA_Helpers.equiv_of_common (OMA_Helpers.good_iff.2 h1) (OMA_Helpers.good_iff.2 h2)
