import OMAStatements.S_mo_462715

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_462715.main := by
  classical
  intro p n _ _ E _ i π hi hexact hp s γ hs hγ
  -- Each cyclic coordinate lifts because its chosen generator is killed by p.
  -- The lifts add to a section because the group is abelian.
  -- adapted from `evalPairHom` in Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H3.R1.H1.lean
  let lift (j : Fin n) : E := s (Pi.single j 1)
  let t (x : Fin n → ZMod p) : E := ∑ j : Fin n, (x j).val • lift j
  have ht_add (x y : Fin n → ZMod p) : t (x + y) = t x + t y := by
    unfold t
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (x j + y j).val • lift j = (x j).val • lift j + (y j).val • lift j
    rw [ZMod.val_add, ← nsmul_eq_mod_nsmul _ (hp (lift j)), add_nsmul]
  have ht (x : Fin n → ZMod p) : π (t x) = x := by
    unfold t
    rw [map_sum, ← Finset.univ_sum_single x]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_nsmul, show π (lift j) = Pi.single j 1 from hs _, ← Pi.single_nsmul]
    simp [nsmul_eq_mul]
  -- The difference of the two sections takes values in the kernel.
  have hb (x : Fin n → ZMod p) : ∃ a : ZMod p, i a = s x - t x := by
    apply AddMonoidHom.mem_range.mp
    rw [hexact, AddMonoidHom.mem_ker, map_sub, hs, ht, sub_self]
  choose b hb using hb
  refine ⟨b, fun x y => hi ?_⟩
  rw [hγ, map_sub, map_add, hb, hb, hb, ht_add]
  abel
