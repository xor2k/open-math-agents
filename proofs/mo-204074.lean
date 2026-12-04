import OMAStatements.S_mo_204074
import Mathlib
open OMA.S_mo_204074
open Matrix

lemma oma204074_admissible_compact (d : ℕ) (proper : Bool) :
    IsCompact {Q : Matrix (Fin d) (Fin d) ℝ | Admissible proper Q} := by
  let box := Set.univ.pi (fun _ : Fin d => Set.univ.pi (fun _ : Fin d => Set.Icc (-1 : ℝ) 1))
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hbox' : IsCompact (Matrix.of '' box) := hbox.image (by fun_prop)
  have horth : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | Q * Qᵀ = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hdet : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | Q.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  refine hbox'.of_isClosed_subset ?_ ?_
  · cases proper
    · simpa [Admissible, Matrix.mem_orthogonalGroup_iff] using horth
    · have hboth : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | Q * Qᵀ = 1 ∧ Q.det = 1} :=
        horth.inter hdet
      simpa [Admissible, Matrix.mem_orthogonalGroup_iff] using hboth
  · intro Q hQ
    refine ⟨fun i j => Q i j, ?_, rfl⟩
    intro i hi j hj
    change -1 ≤ Q i j ∧ Q i j ≤ 1
    have hmul := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ.1
    have hsum : ∑ k : Fin d, Q i k * Q i k = 1 := by
      simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) hmul
    have hle : Q i j * Q i j ≤ ∑ k : Fin d, Q i k * Q i k :=
      Finset.single_le_sum (fun k _ => mul_self_nonneg (Q i k)) (Finset.mem_univ j)
    rw [hsum] at hle
    constructor
    · nlinarith [sq_nonneg (Q i j + 1)]
    · nlinarith [sq_nonneg (Q i j - 1)]

lemma oma204074_orbit_compact {n d : ℕ} (proper : Bool) (A : Config n d) :
    IsCompact {B : Config n d | Equivalent proper A B} := by
  let f (p : Equiv.Perm (Fin n)) (Q : Matrix (Fin d) (Fin d) ℝ) : Config n d :=
    fun i => Q *ᵥ A (p i)
  let s : Set (Matrix (Fin d) (Fin d) ℝ) := {Q | Admissible proper Q}
  have h : {B : Config n d | Equivalent proper A B} = ⋃ p, f p '' s := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨Q, p, hQ, hB⟩
      exact ⟨p, Q, hQ, (funext hB).symm⟩
    · rintro ⟨p, Q, hQ, rfl⟩
      exact ⟨Q, p, hQ, fun _ => rfl⟩
  rw [h]
  apply isCompact_iUnion
  intro p
  apply (oma204074_admissible_compact d proper).image
  dsimp [f]
  fun_prop

lemma oma204074_refl {n d : ℕ} (proper : Bool) (A : Config n d) :
    Equivalent proper A A := by
  refine ⟨1, Equiv.refl _, ⟨(Matrix.orthogonalGroup (Fin d) ℝ).one_mem, ?_⟩, ?_⟩
  · intro _
    exact Matrix.det_one
  · intro i
    exact (Matrix.one_mulVec (A i)).symm

lemma oma204074_symm {n d : ℕ} {proper : Bool} {A B : Config n d}
    (h : Equivalent proper A B) : Equivalent proper B A := by
  rcases h with ⟨Q, p, ⟨hQ, hdet⟩, hB⟩
  have hinv := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  refine ⟨Qᵀ, p.symm, ⟨?_, ?_⟩, ?_⟩
  · apply (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr
    simpa only [Matrix.transpose_transpose] using hinv
  · intro hp
    rw [Matrix.det_transpose, hdet hp]
  · intro i
    rw [hB, p.apply_symm_apply, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

lemma oma204074_trans {n d : ℕ} {proper : Bool} {A B C : Config n d}
    (h : Equivalent proper A B) (k : Equivalent proper B C) : Equivalent proper A C := by
  rcases h with ⟨Q, p, ⟨hQ, hQdet⟩, hB⟩
  rcases k with ⟨R, q, ⟨hR, hRdet⟩, hC⟩
  refine ⟨R * Q, q.trans p, ⟨(Matrix.orthogonalGroup (Fin d) ℝ).mul_mem hR hQ, ?_⟩, ?_⟩
  · intro hp
    rw [Matrix.det_mul, hRdet hp, hQdet hp, mul_one]
  · intro i
    rw [hC, hB, Matrix.mulVec_mulVec, Equiv.trans_apply]

lemma oma204074_finite_min {X I : Type*} [TopologicalSpace X] [LinearOrder I]
    (f : X → I → ℝ) (hf : ∀ i, Continuous fun x => f x i) (t : Finset I) :
    ∀ s : Set X, IsCompact s → s.Nonempty →
    ∃ x ∈ s, ∀ y ∈ s, ∀ i ∈ t, (∀ j ∈ t, j < i → f y j = f x j) →
      f x i ≤ f y i := by
  classical
  induction t using Finset.induction_on_min with
  | empty =>
      intro s hs hne
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, fun _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | insert a t ha ih =>
      intro s hs hne
      obtain ⟨z, hz, hmin⟩ := hs.exists_isMinOn hne (hf a).continuousOn
      let u := s ∩ {y | f y a = f z a}
      have hu : IsCompact u := hs.inter_right (isClosed_eq (hf a) continuous_const)
      obtain ⟨x, hx, hxmin⟩ := ih u hu ⟨z, hz, rfl⟩
      refine ⟨x, hx.1, ?_⟩
      intro y hy i hi heq
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hx.2.trans_le (hmin hy)
      · have hyu : y ∈ u := ⟨hy, (heq a (Finset.mem_insert_self a t) (ha i hi)).trans hx.2⟩
        exact hxmin y hyu i hi (fun j hj => heq j (Finset.mem_insert_of_mem hj))

lemma oma204074_orbit_min {n d : ℕ} (proper : Bool) (A : Config n d) :
    ∃ X, Equivalent proper A X ∧ ∀ B, Equivalent proper A B → ¬ Earlier B X := by
  have hc (i : Fin (n * d)) : Continuous fun X : Config n d => coordinates X i := by
    unfold coordinates
    fun_prop
  obtain ⟨X, hX, hmin⟩ := oma204074_finite_min coordinates hc Finset.univ
    {B | Equivalent proper A B} (oma204074_orbit_compact proper A) ⟨A, oma204074_refl proper A⟩
  refine ⟨X, hX, ?_⟩
  intro B hB h
  change ∃ i, (∀ j, j < i → coordinates B j = coordinates X j) ∧
    coordinates B i < coordinates X i at h
  obtain ⟨i, heq, hlt⟩ := h
  exact (not_lt_of_ge (hmin B hB i (Finset.mem_univ i) (fun j _ => heq j))) hlt

lemma oma204074_coordinates_injective {n d : ℕ} :
    Function.Injective (coordinates (n := n) (d := d)) := by
  intro A B h
  funext i j
  simpa [coordinates] using congrFun h (finProdFinEquiv (i, j))

theorem OMA.solution : type_of% @OMA.S_mo_204074.main := by
  classical
  intro n d proper
  choose N hN hmin using (fun A : Config n d => oma204074_orbit_min proper A)
  have hequiv (A B : Config n d) : N A = N B ↔ Equivalent proper A B := by
    constructor
    · intro h
      exact oma204074_trans (hN A) (oma204074_symm (h ▸ hN B))
    · intro h
      have hBA := oma204074_symm h
      have h₁ : ¬ Earlier (N B) (N A) := hmin A (N B) (oma204074_trans h (hN B))
      have h₂ : ¬ Earlier (N A) (N B) := hmin B (N A) (oma204074_trans hBA (hN A))
      have heq : toLex (coordinates (N A)) = toLex (coordinates (N B)) :=
        le_antisymm (le_of_not_gt h₁) (le_of_not_gt h₂)
      exact oma204074_coordinates_injective (congrArg ofLex heq)
  exact ⟨N, hN, hmin, hequiv, fun A => (hequiv (N A) A).mpr (oma204074_symm (hN A))⟩
