import OMAStatements.S_mo_41520

open scoped BigOperators

namespace OMA.S_mo_41520

private lemma spin_true : spin true = 1 := rfl
private lemma spin_false : spin false = -1 := rfl

private lemma energy_disjoint {V W : Type*} (E : Finset (V × V)) (F : Finset (W × W))
    (s : V ⊕ W → Bool) :
    energy (disjoint E F) s = energy E (s ∘ Sum.inl) + energy F (s ∘ Sum.inr) := by
  classical
  unfold energy disjoint
  have hdisj : Disjoint
      (E.map ((Function.Embedding.inl : V ↪ V ⊕ W).prodMap Function.Embedding.inl))
      (F.map ((Function.Embedding.inr : W ↪ V ⊕ W).prodMap Function.Embedding.inr)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, _, h⟩
    cases h
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

private lemma magnetization_sum {V W : Type*} [Fintype V] [Fintype W] (s : V ⊕ W → Bool) :
    magnetization s = magnetization (s ∘ Sum.inl) + magnetization (s ∘ Sum.inr) := by
  unfold magnetization
  exact Fintype.sum_sum_type _

private lemma partition_disjoint {V W : Type*} [Fintype V] [Fintype W]
    (E : Finset (V × V)) (F : Finset (W × W)) (J h : ℝ) :
    partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  unfold partition
  let e : (V ⊕ W → Bool) ≃ (V → Bool) × (W → Bool) :=
    ⟨fun s => (s ∘ Sum.inl, s ∘ Sum.inr),
     fun p => Sum.elim p.1 p.2,
     fun s => by ext x; cases x <;> rfl,
     fun p => by ext x <;> rfl⟩
  convert (Fintype.sum_equiv e _ (fun p => Real.exp (J * energy E p.1 + h * magnetization p.1) *
      Real.exp (J * energy F p.2 + h * magnetization p.2)) ?_).trans ?_
  · intro s
    change Real.exp (J * energy (disjoint E F) s + h * magnetization s) =
      Real.exp (J * energy E (s ∘ Sum.inl) + h * magnetization (s ∘ Sum.inl)) *
        Real.exp (J * energy F (s ∘ Sum.inr) + h * magnetization (s ∘ Sum.inr))
    rw [energy_disjoint, magnetization_sum, ← Real.exp_add]
    congr 1
    ring
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma partition_empty_unit (J h : ℝ) :
    partition (∅ : Finset (Unit × Unit)) J h = Real.exp h + Real.exp (-h) := by
  classical
  unfold partition
  let e : (Unit → Bool) ≃ Bool := Equiv.funUnique Unit Bool
  convert (Fintype.sum_equiv e _ (fun b => Real.exp (h * spin b)) ?_).trans ?_
  · intro s
    have hm : magnetization s = spin (s ()) := by
      unfold magnetization
      simp
    have he : energy (∅ : Finset (Unit × Unit)) s = 0 := by
      unfold energy
      simp
    simp [e, hm, he]
  · simp [spin_true, spin_false]

private lemma partition_oneEdge_bool (J : ℝ) :
    partition ({(false, true)} : Finset (Bool × Bool)) J 0 =
      2 * Real.exp J + 2 * Real.exp (-J) := by
  classical
  unfold partition
  let e : (Bool → Bool) ≃ Bool × Bool :=
    ⟨fun s => (s false, s true),
     fun p b => if b then p.2 else p.1,
     fun s => by ext b; cases b <;> rfl,
     fun p => by ext <;> rfl⟩
  convert (Fintype.sum_equiv e _ (fun p => Real.exp (J * (spin p.1 * spin p.2))) ?_).trans ?_
  · intro s
    have he : energy ({(false, true)} : Finset (Bool × Bool)) s =
        spin (s false) * spin (s true) := by
      unfold energy
      simp
    simp [e, he]
  · rw [Fintype.sum_prod_type]
    simp [spin_true, spin_false]
    ring

private lemma differentiable_partition_h {V : Type*} [Fintype V]
    (E : Finset (V × V)) (J : ℝ) :
    Differentiable ℝ (partition E J) := by
  unfold partition
  exact Differentiable.fun_sum fun s _ => by fun_prop

private lemma differentiable_partition_J {V : Type*} [Fintype V]
    (E : Finset (V × V)) (h : ℝ) :
    Differentiable ℝ (fun J => partition E J h) := by
  unfold partition
  exact Differentiable.fun_sum fun s _ => by fun_prop

private lemma hasDerivAt_exp_sum (x : ℝ) :
    HasDerivAt (fun t => Real.exp t + Real.exp (-t)) (Real.exp x - Real.exp (-x)) x := by
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  simpa [sub_eq_add_neg] using h1.fun_add h2

private lemma hasDerivAt_two_exp_sum (x : ℝ) :
    HasDerivAt (fun t => 2 * Real.exp t + 2 * Real.exp (-t))
      (2 * Real.exp x - 2 * Real.exp (-x)) x := by
  have h := (hasDerivAt_exp_sum x).const_mul 2
  simpa [mul_add, mul_sub] using h

end OMA.S_mo_41520

theorem OMA.solution : type_of% @OMA.S_mo_41520.main := by
  intro V _ E
  refine ⟨?_, ?_, ?_⟩
  · intro J h hh
    have hfun : OMA.S_mo_41520.partition (OMA.S_mo_41520.isolated E) J =
        fun t => OMA.S_mo_41520.partition E J t * (Real.exp t + Real.exp (-t)) := by
      ext t
      unfold OMA.S_mo_41520.isolated
      rw [OMA.S_mo_41520.partition_disjoint, OMA.S_mo_41520.partition_empty_unit]
    rw [hfun]
    have hd1 : HasDerivAt (OMA.S_mo_41520.partition E J)
        (deriv (OMA.S_mo_41520.partition E J) h) h :=
      (OMA.S_mo_41520.differentiable_partition_h E J h).hasDerivAt
    have hd2 : HasDerivAt (fun t => Real.exp t + Real.exp (-t))
        (Real.exp h - Real.exp (-h)) h :=
      OMA.S_mo_41520.hasDerivAt_exp_sum h
    have hd := (hd1.fun_mul hd2).deriv
    rw [hd]
    have hne : Real.exp h - Real.exp (-h) ≠ 0 := by
      intro heq
      have h1 : Real.exp h = Real.exp (-h) := sub_eq_zero.mp heq
      have h2 : h = -h := Real.exp_injective h1
      apply hh
      linarith
    rw [eq_div_iff hne]
    ring
  · intro J hJ
    have hfun : (fun x => OMA.S_mo_41520.partition (OMA.S_mo_41520.oneEdge E) x 0) =
        fun x => OMA.S_mo_41520.partition E x 0 * (2 * Real.exp x + 2 * Real.exp (-x)) := by
      ext x
      unfold OMA.S_mo_41520.oneEdge
      rw [OMA.S_mo_41520.partition_disjoint, OMA.S_mo_41520.partition_oneEdge_bool]
    rw [hfun]
    have hd1 : HasDerivAt (fun x => OMA.S_mo_41520.partition E x 0)
        (deriv (fun x => OMA.S_mo_41520.partition E x 0) J) J :=
      (OMA.S_mo_41520.differentiable_partition_J E 0 J).hasDerivAt
    have hd2 : HasDerivAt (fun x => 2 * Real.exp x + 2 * Real.exp (-x))
        (2 * Real.exp J - 2 * Real.exp (-J)) J :=
      OMA.S_mo_41520.hasDerivAt_two_exp_sum J
    have hd := (hd1.fun_mul hd2).deriv
    rw [hd]
    have hne : 2 * Real.exp J - 2 * Real.exp (-J) ≠ 0 := by
      intro heq
      have h1 : Real.exp J = Real.exp (-J) := by linarith
      have h2 : J = -J := Real.exp_injective h1
      apply hJ
      linarith
    rw [eq_div_iff hne]
    ring
  · unfold OMA.S_mo_41520.partition
    simp [Fintype.card_bool]
