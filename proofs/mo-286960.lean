import OMAStatements.S_mo_286960

open Matrix OMA.S_mo_286960

namespace OMA

private theorem bit_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
  decide

private theorem scalarMatrix_det_ne_zero {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) {r : F} (hr : r ≠ 0) :
    (scalarMatrix b r).det ≠ 0 := by
  have h : scalarMatrix b r * scalarMatrix b r⁻¹ = 1 := by
    rw [scalarMatrix, scalarMatrix, ← LinearMap.toMatrix_comp, ← LinearMap.mulLeft_mul,
      mul_inv_cancel₀ hr, LinearMap.mulLeft_one, LinearMap.toMatrix_id]
  intro hd
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, hd, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

/-- Elementary reduction expresses every invertible binary matrix as a product of gates. -/
private theorem exists_gate_product {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : M.det ≠ 0) : ∃ l : List (Gate n), (l.map gateMatrix).prod = M := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun A => ∃ l : List (Gate n), (l.map gateMatrix).prod = A) M hM ?_ ?_ ?_
  · intro d hd
    have h : d = 1 := by
      funext i
      change d i = 1
      rcases bit_eq_zero_or_one (d i) with hi | hi
      · exact False.elim (hd (Matrix.det_diagonal.trans (Finset.prod_eq_zero (Finset.mem_univ i) hi)))
      · exact hi
    exact ⟨[], by simp [h]⟩
  · intro t
    rcases bit_eq_zero_or_one t.c with hc | hc
    · exact ⟨[], by simp [Matrix.TransvectionStruct.toMatrix, hc]⟩
    · exact ⟨[⟨(t.i, t.j), t.hij⟩], by simp [gateMatrix, Matrix.TransvectionStruct.toMatrix, hc]⟩
  · rintro A B _ _ ⟨l, hl⟩ ⟨m, hm⟩
    exact ⟨l ++ m, by simp [hl, hm]⟩

-- adapted from `exists_trace_minimizer` in proofs/OeisA287616.conjecture.R1.H1.R1.H1.lean
private theorem exists_shortest_gate_product {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hex : ∃ l : List (Gate n), (l.map gateMatrix).prod = M) :
    ∃ l : List (Gate n), (l.map gateMatrix).prod = M ∧
      ∀ m : List (Gate n), (m.map gateMatrix).prod = M → l.length ≤ m.length := by
  classical
  obtain ⟨w, hw⟩ := hex
  have h : ∃ k : ℕ, ∃ l : List (Gate n), (l.map gateMatrix).prod = M ∧ l.length = k :=
    ⟨w.length, w, hw, rfl⟩
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec h
  exact ⟨l, hl, fun m hm => hlen.le.trans (Nat.find_min' h ⟨m, hm, rfl⟩)⟩

/-- Equal suffix products allow the intervening gates to be removed. -/
private theorem shortest_length_lt {n : ℕ} (l : List (Gate n))
    (hmin : ∀ m : List (Gate n), (m.map gateMatrix).prod = (l.map gateMatrix).prod →
      l.length ≤ m.length) : l.length < 2 ^ (n * n) := by
  let suffixProduct (i : Fin (l.length + 1)) := ((l.drop i.val).map gateMatrix).prod
  have hstep (i j : Fin (l.length + 1)) (hij : i < j) (heq : suffixProduct i = suffixProduct j) :
      False := by
    have hprod : (((l.take i.val) ++ (l.drop j.val)).map gateMatrix).prod =
        (l.map gateMatrix).prod := by
      calc
        _ = (((l.take i.val) ++ (l.drop i.val)).map gateMatrix).prod := by
          simp only [List.map_append, List.prod_append]
          exact congrArg (fun A => ((l.take i.val).map gateMatrix).prod * A) heq.symm
        _ = _ := by rw [List.take_append_drop]
    have hlen := hmin _ hprod
    simp only [List.length_append, List.length_take, List.length_drop] at hlen
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val < j.val := hij
    omega
  have hinj : Function.Injective suffixProduct := by
    intro i j heq
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hstep i j hij heq).elim
    · exact hij
    · exact (hstep j i hij heq.symm).elim
  have hcard := Fintype.card_le_of_injective suffixProduct hinj
  change Fintype.card (Fin (l.length + 1)) ≤ Fintype.card (Fin n → Fin n → ZMod 2) at hcard
  simpa only [Fintype.card_fin, Fintype.card_fun, ZMod.card, ← pow_mul, Nat.lt_iff_add_one_le]
    using hcard

private theorem product_column_eq_one_column {n : ℕ} (l : List (Gate n)) (j : Fin n)
    (hj : ∀ g ∈ l, j ≠ g.val.2) (i : Fin n) :
    (l.map gateMatrix).prod i j = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l g ih =>
    rw [List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [gateMatrix, Matrix.mul_transvection_apply_of_ne _ _ _ _ (hj g (by simp))]
    exact ih (fun g hg => hj g (by simp [hg]))

/-- A missing source would leave its basis vector fixed. -/
private theorem nonidentity_length_ge {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) {r : F} (hr : r ≠ 1)
    (l : List (Gate n)) (hl : (l.map gateMatrix).prod = scalarMatrix b r) : n ≤ l.length := by
  classical
  have hsource : Function.Surjective (fun k : Fin l.length => (l.get k).val.2) := by
    intro j
    by_contra! hj
    have hcol := product_column_eq_one_column l j (fun g hg => by
      obtain ⟨k, rfl⟩ := List.get_of_mem hg
      exact Ne.symm (hj k))
    have hfixed : r * b j = b j := by
      apply b.repr.injective
      apply Finsupp.ext
      intro i
      specialize hcol i
      rw [hl, scalarMatrix, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply] at hcol
      rw [Module.Basis.repr_self_apply]
      simpa only [Matrix.one_apply, eq_comm] using hcol
    exact hr (mul_right_cancel₀ (b.ne_zero j) (hfixed.trans (one_mul (b j)).symm))
  simpa using Fintype.card_le_of_surjective _ hsource

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_286960.main := by
  intro n F _ _ b r hr
  obtain ⟨l, hl, hmin⟩ := exists_shortest_gate_product
    (exists_gate_product _ (scalarMatrix_det_ne_zero b hr))
  refine ⟨l, hl, shortest_length_lt l ?_, hmin, fun h => nonidentity_length_ge b h l hl⟩
  intro m hm
  exact hmin m (hm.trans hl)
