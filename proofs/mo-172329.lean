import OMAStatements.S_mo_172329

namespace OMA.P_mo_172329

open OMA.S_mo_172329 Finset

/-! ### Counting -/

/-- The number of sequences of length less than m and parity i in a set of n elements. -/
def cnt (n i m : ℕ) : ℕ := ∑ j ∈ range m, if j % 2 = i then n.descFactorial j else 0

/-- The alternating sum. -/
def alt (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), (-1) ^ j * (n.descFactorial j : ℤ)

lemma alt_succ (n : ℕ) : alt (n + 1) = 1 - (n + 1) * alt n := by
  unfold alt
  rw [sum_range_succ', mul_sum]
  have : ∀ j ∈ range (n + 1), (-1 : ℤ) ^ (j + 1) * ((n + 1).descFactorial (j + 1) : ℤ) =
      -((n + 1) * ((-1) ^ j * (n.descFactorial j : ℤ))) := by
    intro j _
    rw [Nat.succ_descFactorial_succ]; push_cast; ring
  rw [sum_congr rfl this, sum_neg_distrib]
  simp; ring

lemma alt_sign (n : ℕ) : 0 < alt (2 * n) ∧ alt (2 * n + 3) < 0 := by
  have h0 : alt 0 = 1 := by simp [alt]
  have key : ∀ n : ℕ, 0 < alt (2 * n) ∧ alt (2 * n + 1) ≤ 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [h0], ?_⟩
      have := alt_succ 0
      simp only [mul_zero, zero_add] at this ⊢
      rw [this, h0]; norm_num
    | succ n ih =>
      have h1 := alt_succ (2 * n + 1)
      have h2 : 0 < alt (2 * n + 1 + 1) := by
        rw [h1]
        have : ((2 * n + 1 : ℕ) + 1 : ℤ) * alt (2 * n + 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) ih.2
        linarith
      refine ⟨h2, ?_⟩
      have h3 := alt_succ (2 * n + 1 + 1)
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, h3]
      have : (1 : ℤ) * 1 ≤ ((2 * n + 1 + 1 : ℕ) + 1 : ℤ) * alt (2 * n + 1 + 1) :=
        mul_le_mul (by push_cast; linarith) h2 (by norm_num) (by positivity)
      linarith
  refine ⟨(key n).1, ?_⟩
  have h3 := alt_succ (2 * (n + 1))
  rw [show 2 * n + 3 = 2 * (n + 1) + 1 by ring, h3]
  have : (3 : ℤ) * 1 ≤ ((2 * (n + 1) : ℕ) + 1 : ℤ) * alt (2 * (n + 1)) :=
    mul_le_mul (by push_cast; linarith) (key (n + 1)).1 (by norm_num) (by positivity)
  linarith

lemma alt_cnt (n : ℕ) : alt n = (cnt n 0 (n + 1) : ℤ) - cnt n 1 (n + 1) := by
  unfold alt cnt
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [(Nat.even_iff.2 h).neg_one_pow]; simp [h]
  · rw [(Nat.odd_iff.2 h).neg_one_pow]; simp [h]

section
variable {A : Type}

/-- Sequences with entries in E and parity i. -/
def SE (E : Finset A) (i : ℕ) : Set (Sq A) := {s | s.1 % 2 = i ∧ ∀ k, s.2 k ∈ E}

/-- They are in bijection with a finite type. -/
def toE (E : Finset A) (i : ℕ) (s : SE E i) : Σ j : {j : Fin (E.card + 1) // j.1 % 2 = i}, (Fin j.1.1 ↪ E) :=
  ⟨⟨⟨s.1.1, by
      have := Fintype.card_le_of_embedding (⟨fun k => (⟨s.1.2 k, s.2.2 k⟩ : E), fun k k' h =>
        s.1.2.injective (congrArg Subtype.val h)⟩ : Fin s.1.1 ↪ E)
      simp only [Fintype.card_fin, Fintype.card_coe] at this
      omega⟩, s.2.1⟩, ⟨fun k => ⟨s.1.2 k, s.2.2 k⟩, fun k k' h => s.1.2.injective (congrArg Subtype.val h)⟩⟩

def ofE (E : Finset A) (i : ℕ) (x : Σ j : {j : Fin (E.card + 1) // j.1 % 2 = i}, (Fin j.1.1 ↪ E)) : SE E i :=
  ⟨⟨x.1.1.1, x.2.trans (Function.Embedding.subtype _)⟩, x.1.2, fun k => (x.2 k).2⟩

def eqE (E : Finset A) (i : ℕ) : SE E i ≃ Σ j : {j : Fin (E.card + 1) // j.1 % 2 = i}, (Fin j.1.1 ↪ E) where
  toFun := toE E i
  invFun := ofE E i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma card_SE (E : Finset A) (i : ℕ) : Nat.card (SE E i) = cnt E.card i (E.card + 1) := by
  classical
  rw [Nat.card_congr (eqE E i), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  unfold cnt
  rw [← Finset.sum_subtype (univ.filter fun j : Fin (E.card + 1) => j.1 % 2 = i) (by simp)
    (fun j => E.card.descFactorial j.1), sum_filter,
    Finset.sum_range fun j => if j % 2 = i then E.card.descFactorial j else 0]

lemma finite_SE (E : Finset A) (i : ℕ) : Finite (SE E i) := Finite.of_equiv _ (eqE E i).symm

/-- A sequence fixed by all permutations which fix E has its entries in E. -/
lemma entries [Infinite A] (E : Finset A) (s : Sq A) (h : ∀ g : Equiv.Perm A, (∀ a ∈ E, g a = a) → act g s = s) :
    ∀ k, s.2 k ∈ E := by
  classical
  intro k
  by_contra hk
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (E ∪ {s.2 k})
  simp only [mem_union, mem_singleton, not_or] at hb
  have h1 := h (Equiv.swap (s.2 k) b) fun a ha => Equiv.swap_apply_of_ne_of_ne
    (by rintro rfl; exact hk ha) (by rintro rfl; exact hb.1 ha)
  have h2 : (s.2.trans (Equiv.swap (s.2 k) b).toEmbedding) = s.2 := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have h3 := DFunLike.congr_fun h2 k
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.swap_apply_left] at h3
  exact hb.2 h3

lemma act_fix (E : Finset A) (s : Sq A) (h : ∀ k, s.2 k ∈ E) (g : Equiv.Perm A) (hg : ∀ a ∈ E, g a = a) :
    act g s = s := by
  obtain ⟨n, s⟩ := s
  unfold act
  congr 1
  ext k
  exact hg _ (h k)

lemma no_inj [Infinite A] (i j : ℕ) (hE : ∀ E : Finset A, ∃ E', E ⊆ E' ∧
    cnt E'.card j (E'.card + 1) < cnt E'.card i (E'.card + 1)) : ¬ Le (S A i) (S A j) := by
  rintro ⟨f, ⟨E, hf⟩, h1, h2⟩
  obtain ⟨E', hEE, hlt⟩ := hE E
  have h3 : ∀ s ∈ SE E' i, f s ∈ SE E' j := by
    intro s hs
    refine ⟨h1 hs.1, entries E' _ fun g hg => ?_⟩
    rw [← hf g (fun a ha => hg a (hEE ha)) s hs.1, act_fix E' s hs.2 g hg]
  have := finite_SE E' j
  have h4 : Nat.card (SE E' i) ≤ Nat.card (SE E' j) :=
    Nat.card_le_card_of_injective (fun s => ⟨f s.1, h3 s.1 s.2⟩) fun s s' h =>
      Subtype.ext (h2 s.2.1 s'.2.1 (congrArg Subtype.val h))
  rw [card_SE, card_SE] at h4
  omega

lemma exists_card [Infinite A] (E : Finset A) (n : ℕ) (h : E.card ≤ n) : ∃ E', E ⊆ E' ∧ E'.card = n :=
  Infinite.exists_superset_card_eq E n h

lemma dfin [Infinite A] (X : Set (Sq A)) : DFin X := by
  rintro ⟨f, ⟨E, hE⟩, _, h2⟩
  have h3 : ∀ n, f n ∈ SE E 0 ∪ SE E 1 := by
    intro n
    have h4 := entries E (f n) fun g hg => hE g hg n
    rcases Nat.mod_two_eq_zero_or_one (f n).1 with h | h
    · exact Or.inl ⟨h, h4⟩
    · exact Or.inr ⟨h, h4⟩
  have h5 : (SE E 0 ∪ SE E 1).Finite := by
    have h0 := finite_SE E 0
    have h1 := finite_SE E 1
    exact (Set.toFinite _).union (Set.toFinite _)
  exact Set.infinite_of_injective_forall_mem h2 h3 h5

lemma inf_S [Infinite A] {i : ℕ} (hi : i < 2) : (S A i).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (⟨2 * n + i, (Fin.valEmbedding).trans (Infinite.natEmbedding A)⟩ : Sq A)) ?_ ?_
  · intro n m h
    have h1 : 2 * n + i = 2 * m + i := (Sigma.mk.inj_iff.1 h).1
    omega
  · intro n
    change (2 * n + i) % 2 = i
    omega

end

theorem main : ∀ (A : Type) [Infinite A],
    (∀ i < 2, DFin (S A i) ∧ (S A i).Infinite) ∧ ¬ Le (S A 0) (S A 1) ∧ ¬ Le (S A 1) (S A 0) := by
  intro A _
  refine ⟨fun i hi => ⟨dfin _, inf_S hi⟩, no_inj 0 1 fun E => ?_, no_inj 1 0 fun E => ?_⟩
  · obtain ⟨E', h1, h2⟩ := exists_card E (2 * E.card) (by omega)
    refine ⟨E', h1, ?_⟩
    have h3 := (alt_sign E.card).1
    rw [← h2, alt_cnt] at h3
    omega
  · obtain ⟨E', h1, h2⟩ := exists_card E (2 * E.card + 3) (by omega)
    refine ⟨E', h1, ?_⟩
    have h3 := (alt_sign E.card).2
    rw [← h2, alt_cnt] at h3
    omega

end OMA.P_mo_172329

theorem OMA.solution : type_of% @OMA.S_mo_172329.main := by
  exact OMA.P_mo_172329.main
