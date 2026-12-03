import OMAReductions.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1
import Mathlib

open SimpleGraph
open OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1

-- adapted from `pow_smul_injOn` in LovaszConjecture.lovasz_conjecture.R1.lean
private lemma prime_orbit_injective {M V : Type} [Group M] [MulAction M V]
    (g : M) (hp : (orderOf g).Prime) (v : V) (hv : g • v ≠ v) :
    Function.Injective (fun i : Fin (orderOf g) => g ^ (i : ℕ) • v) := by
  have no_repeat (i j : Fin (orderOf g)) (hij : i < j)
      (h : g ^ (i : ℕ) • v = g ^ (j : ℕ) • v) : False := by
    let k := (j : ℕ) - (i : ℕ)
    have hkpos : 0 < k := Nat.sub_pos_of_lt hij
    have hklt : k < orderOf g := (Nat.sub_le (j : ℕ) (i : ℕ)).trans_lt j.isLt
    have hfix : g ^ k • v = v := by
      apply smul_left_cancel (g ^ (i : ℕ))
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hij.le, ← h]
    have hfixPow (m : ℕ) : (g ^ k) ^ m • v = v := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, mul_smul, hfix, ih]
    have hcop : k.Coprime (orderOf g) :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hkpos hklt)).symm
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
    exact hv (hm ▸ hfixPow m)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (no_repeat i j hij h).elim
  · exact hij
  · exact (no_repeat j i hij h.symm).elim

-- adapted from `exists_aut_orderOf` in LovaszConjecture.lovasz_conjecture.R1.lean
private lemma exists_prime_order_aut {V : Type} [Fintype V] (G : SimpleGraph V)
    (hp : (Fintype.card V).Prime)
    (ht : ∀ u v : V, ∃ e : G ≃g G, e u = v) :
    ∃ σ : G ≃g G, orderOf σ = Fintype.card V := by
  let : Finite (G ≃g G) :=
    Finite.of_injective (fun e : G ≃g G => e.toEquiv)
      (fun _ _ h => RelIso.ext (fun x => congrArg (fun e : V ≃ V => e x) h))
  let : MulAction.IsPretransitive (G ≃g G) V := ⟨ht⟩
  let : Fact (Fintype.card V).Prime := ⟨hp⟩
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hp.pos
  apply exists_prime_orderOf_dvd_card'
  rw [← Nat.card_eq_fintype_card, ← MulAction.index_stabilizer_of_transitive (G ≃g G) v]
  exact Subgroup.index_dvd_card _

-- adapted from `turner` in LovaszConjecture.lovasz_conjecture.R1.lean
theorem OMA.solution : OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1.H1 := by
  intro V _ _ G _ hp hc ht
  classical
  obtain ⟨σ, hσ⟩ := exists_prime_order_aut G hp ht
  have hσne : σ ≠ 1 := by
    intro h
    exact hp.ne_one (hσ.symm.trans (h ▸ orderOf_one))
  obtain ⟨v, hv⟩ : ∃ v : V, σ • v ≠ v := by
    by_contra! h
    exact hσne (RelIso.ext h)
  have orbit_bijective (g : G ≃g G) (hg : orderOf g = Fintype.card V) (hmoves : g • v ≠ v) :
      Function.Bijective (fun i : Fin (orderOf g) => g ^ (i : ℕ) • v) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨prime_orbit_injective g (hg ▸ hp) v hmoves, by simpa using hg⟩
  obtain ⟨p⟩ := hc v (σ • v)
  obtain ⟨w, hw⟩ := exists_adj_of_walk p hv.symm
  obtain ⟨i, hi⟩ := (orbit_bijective σ hσ hv).surjective w
  have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun hi0 =>
    hw.ne (by simpa [hi0] using hi))
  let τ := σ ^ (i : ℕ)
  have hτ : orderOf τ = Fintype.card V := by
    change orderOf (σ ^ (i : ℕ)) = Fintype.card V
    rw [Nat.Coprime.orderOf_pow, hσ]
    exact ((hσ ▸ hp : (orderOf σ).Prime).coprime_iff_not_dvd).mpr
      (Nat.not_dvd_of_pos_of_lt hpos i.isLt)
  have hτv : τ • v = w := hi
  have hτne : τ • v ≠ v := hτv ▸ hw.ne.symm
  let f : Fin (orderOf τ) → V := fun k => τ ^ (k : ℕ) • v
  have hf : Function.Bijective f := orbit_bijective τ hτ hτne
  have hchain : (List.ofFn f).IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro k hk
    change G.Adj (τ ^ k • v) (τ ^ (k + 1) • v)
    rw [pow_succ, mul_smul, hτv]
    exact (τ ^ k).map_adj_iff.mpr hw
  have hne : List.ofFn f ≠ [] := by
    intro h
    simpa [hτ, hp.ne_zero] using congrArg List.length h
  let q := Walk.ofSupport (List.ofFn f) hne hchain
  refine ⟨_, _, q, fun x => ?_⟩
  change (Walk.ofSupport (List.ofFn f) hne hchain).support.count x = 1
  rw [Walk.support_ofSupport]
  exact List.count_eq_one_of_mem (List.nodup_ofFn_ofInjective hf.injective)
    ((List.mem_ofFn' f x).mpr (hf.surjective x))
