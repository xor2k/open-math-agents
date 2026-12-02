import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1
import Mathlib

open OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

/-- On a set of prime cardinality, a permutation of that order is a single full cycle. -/
private theorem fullCycleOfPrimeOrder {V : Type} [Fintype V] [DecidableEq V]
    {f : Equiv.Perm V} (hp : (Fintype.card V).Prime) (hf : orderOf f = Fintype.card V) :
    f.IsCycleOn ((Finset.univ : Finset V) : Set V) := by
  have hcycle := Equiv.Perm.isCycle_of_prime_order'' hp hf
  have hsupport : f.support = Finset.univ :=
    Finset.eq_univ_of_card _ (hcycle.orderOf.symm.trans hf)
  simpa only [← hsupport, Equiv.Perm.coe_support_eq_set_support] using hcycle.isCycleOn

theorem OMA.solution : OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H1 := by
  classical
  intro V _ _ G hsize hp hc htrans
  obtain ⟨u⟩ := hc.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne u
  obtain ⟨q⟩ := hc.preconnected u w
  obtain ⟨v, huv⟩ := exists_adj_of_walk q hw.symm

  -- Orbit–stabilizer and Cauchy's theorem give an automorphism of prime order.
  let : Finite (G ≃g G) := DFunLike.finite _
  let : Fintype (G ≃g G) := Fintype.ofFinite _
  let : Fintype (MulAction.orbit (G ≃g G) u) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer (G ≃g G) u) := Fintype.ofFinite _
  have horbit : MulAction.orbit (G ≃g G) u = Set.univ :=
    (MulAction.isPretransitive_iff_orbit_eq_univ u).mp ⟨htrans⟩
  have hcard : Fintype.card (MulAction.orbit (G ≃g G) u) = Fintype.card V :=
    Fintype.card_congr ((Equiv.setCongr horbit).trans (Equiv.Set.univ V))
  have hdvd : Fintype.card V ∣ Fintype.card (G ≃g G) := by
    rw [← hcard, ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G ≃g G) u]
    exact dvd_mul_right _ _
  have : Fact (Fintype.card V).Prime := ⟨hp⟩
  obtain ⟨f, hf⟩ := exists_prime_orderOf_dvd_card (Fintype.card V) hdvd

  let toPerm : (G ≃g G) →* Equiv.Perm V :=
    { toFun := RelIso.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hfPerm : orderOf (toPerm f) = Fintype.card V :=
    (orderOf_injective toPerm RelIso.toEquiv_injective f).trans hf

  -- Choose a power taking u to its neighbor v. This power still has full order.
  obtain ⟨k, _, hk⟩ := (fullCycleOfPrimeOrder hp hfPerm).exists_pow_eq
    (Finset.mem_univ u) (Finset.mem_univ v)
  let g := f ^ k
  let σ := toPerm g
  have hσu : σ u = v := by
    simpa only [σ, g, map_pow] using hk
  have hσorder : orderOf σ = Fintype.card V := by
    apply orderOf_eq_prime
    · dsimp only [σ, g]
      rw [map_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← hfPerm, pow_orderOf_eq_one, one_pow]
    · intro he
      rw [he, Equiv.Perm.one_apply] at hσu
      exact huv.ne hσu

  -- Read the orbit as a walk, omitting the closing edge.
  let vertices : Fin (Fintype.card V) → V := fun i => (σ ^ (i : ℕ)) u
  have hcycle := fullCycleOfPrimeOrder hp hσorder
  have hinj : Function.Injective vertices := by
    intro i j hij
    have hmod := (hcycle.pow_apply_eq_pow_apply (Finset.mem_univ u)).mp hij
    exact Fin.ext (by
      simpa only [Nat.ModEq, Finset.card_univ, Nat.mod_eq_of_lt i.isLt,
        Nat.mod_eq_of_lt j.isLt] using hmod)
  have hsurj : Function.Surjective vertices := by
    intro x
    obtain ⟨i, hi, hx⟩ := hcycle.exists_pow_eq (Finset.mem_univ u) (Finset.mem_univ x)
    exact ⟨⟨i, by simpa only [Finset.card_univ] using hi⟩, hx⟩
  have hchain : (List.ofFn vertices).IsChain G.Adj := by
    rw [List.isChain_ofFn]
    intro i _
    change G.Adj ((σ ^ i) u) ((σ ^ (i + 1)) u)
    rw [pow_succ, Equiv.Perm.mul_apply, hσu]
    dsimp only [σ]
    rw [← map_pow]
    exact (SimpleGraph.Iso.map_adj_iff (g ^ i)).mpr huv
  have hne : List.ofFn vertices ≠ [] :=
    mt List.ofFn_eq_nil_iff.mp hp.ne_zero
  let p := SimpleGraph.Walk.ofSupport _ hne hchain
  have hsupport : p.support = List.ofFn vertices := SimpleGraph.Walk.support_ofSupport hne hchain
  refine ⟨_, _, p, SimpleGraph.Walk.IsPath.isHamiltonian_of_mem (.mk' ?_) ?_⟩
  · rw [hsupport, List.nodup_ofFn]
    exact hinj
  · intro x
    rw [hsupport, List.mem_ofFn]
    exact hsurj x
