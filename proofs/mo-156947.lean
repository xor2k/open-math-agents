import OMAStatements.S_mo_156947

open OMA.S_mo_156947

namespace OMA.Mo156947

private theorem run_count {α : Type} (test : α → Bool) (xs : List α) :
    (run test xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [run, List.length_cons, ih]

private theorem run_accepts {α : Type} (test : α → Bool) (xs : List α) :
    (run test xs).1 = true ↔ ∀ a ∈ xs, test a = true := by
  induction xs with
  | nil => simp [run]
  | cons a xs ih => simp [run, ih]

private theorem vertex_test (n : ℕ) (G : SimpleGraph (Fin n))
    (ask : Fin n → Fin n → Bool) (hask : ∀ v w, ask v w = true ↔ RootIso G v w) :
    (vtAlg ask).2 = n - 1 ∧ ((vtAlg ask).1 = true ↔ ∀ v w, RootIso G v w) := by
  cases n with
  | zero =>
    refine ⟨rfl, ⟨fun _ v => Fin.elim0 v, fun _ => rfl⟩⟩
  | succ k =>
    rw [vtAlg, run_count, List.length_finRange, Nat.succ_sub_one, run_accepts]
    refine ⟨rfl, ?_⟩
    constructor
    · intro h
      have fromRoot (v : Fin (k + 1)) : RootIso G 0 v := by
        refine Fin.cases ⟨SimpleGraph.Iso.refl, rfl⟩ (fun i => ?_) v
        exact (hask 0 i.succ).mp (h i (List.mem_finRange i))
      intro v w
      obtain ⟨f, hf⟩ := fromRoot v
      obtain ⟨g, hg⟩ := fromRoot w
      refine ⟨f.symm.trans g, ?_⟩
      change g (f.symm v) = w
      rw [← hf, RelIso.symm_apply_apply, hg]
    · intro h i _
      exact (hask 0 i.succ).mpr (h 0 i.succ)

private theorem product_length {α β : Type} (xs : List α) (ys : List β) :
    (xs.product ys).length = xs.length * ys.length := List.length_product xs ys

private theorem certificate_lengths {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (C : Cert n) :
    (words C).length = 1 + n + n * n ∧ (verify G C).2 = 2 * n + 2 * n ^ 3 := by
  constructor
  · simp only [words, List.length_cons, List.length_append, List.length_ofFn,
      List.length_map, product_length, List.length_finRange]
    omega
  · simp only [verify, run_count, program, List.length_append, List.length_map,
      product_length, List.length_finRange]
    ring

private theorem mem_program {n : ℕ} (op : Op n) : op ∈ program n := by
  rcases op with a | (a | (⟨a, b, c⟩ | ⟨a, b, c⟩)) <;>
    simp [program, List.mem_map]

private theorem verify_accepts {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (C : Cert n) :
    (verify G C).1 = true ↔
      (∀ a, C.2.2 C.1 a = a ∧ C.2.2 a C.1 = a) ∧
      (∀ a, C.2.2 (C.2.1 a) a = C.1 ∧ C.2.2 a (C.2.1 a) = C.1) ∧
      (∀ a b c, C.2.2 (C.2.2 a b) c = C.2.2 a (C.2.2 b c)) ∧
      (∀ a b c, G.Adj (C.2.2 a b) (C.2.2 a c) ↔ G.Adj b c) := by
  rw [verify, run_accepts]
  constructor
  · intro h
    have all (op : Op n) := h op (mem_program op)
    exact ⟨fun a => of_decide_eq_true (all (.inl a)),
      fun a => of_decide_eq_true (all (.inr (.inl a))),
      fun a b c => of_decide_eq_true (all (.inr (.inr (.inl (a, b, c))))),
      fun a b c => of_decide_eq_true (all (.inr (.inr (.inr (a, b, c)))))⟩
  · rintro ⟨hOne, hInv, hAssoc, hAdj⟩ op _
    rcases op with a | (a | (⟨a, b, c⟩ | ⟨a, b, c⟩))
    · exact decide_eq_true (hOne a)
    · exact decide_eq_true (hInv a)
    · exact decide_eq_true (hAssoc a b c)
    · exact decide_eq_true (hAdj a b c)

private theorem cayley_of_left_invariant {V : Type} [Group V] (G : SimpleGraph V)
    (hLeft : ∀ a b c : V, G.Adj (a * b) (a * c) ↔ G.Adj b c) : IsCayley G := by
  have hAdj (x y : V) : G.Adj x y ↔ G.Adj 1 (x⁻¹ * y) := by
    simpa only [inv_mul_cancel] using (hLeft x⁻¹ x y).symm
  refine ⟨V, inferInstance, Equiv.refl V, G.neighborSet 1, ?_⟩
  change (¬ G.Adj 1 1) ∧ (∀ a : V, G.Adj 1 a ↔ G.Adj 1 a⁻¹) ∧
    ∀ x y : V, G.Adj x y ↔ G.Adj 1 (x⁻¹ * y)
  refine ⟨G.irrefl, fun a => ?_, hAdj⟩
  simpa only [mul_one] using (G.adj_comm 1 a).trans (hAdj a 1)

private theorem cayley_iff_certificate {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : IsCayley G ↔ ∃ C : Cert n, (verify G C).1 = true := by
  constructor
  · rintro ⟨K, groupK, f, S, _, _, hAdj⟩
    let : Group K := groupK
    let e := f.symm 1
    let inv (a : Fin n) := f.symm (f a)⁻¹
    let m (a b : Fin n) := f.symm (f a * f b)
    have he : f e = 1 := f.apply_symm_apply _
    have hi (a : Fin n) : f (inv a) = (f a)⁻¹ := f.apply_symm_apply _
    have hm (a b : Fin n) : f (m a b) = f a * f b := f.apply_symm_apply _
    refine ⟨⟨e, inv, m⟩, (verify_accepts G _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro a
      constructor <;> apply f.injective <;> simp only [hm, he, one_mul, mul_one]
    · intro a
      constructor <;> apply f.injective <;>
        simp only [hm, hi, he, inv_mul_cancel, mul_inv_cancel]
    · intro a b c
      apply f.injective
      simp only [hm, mul_assoc]
    · intro a b c
      simp only [hAdj, hm, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · rintro ⟨C, hC⟩
    obtain ⟨hOne, hInv, hAssoc, hAdj⟩ := (verify_accepts G C).mp hC
    let groupFin := @Group.ofLeftAxioms (Fin n) ⟨C.2.2⟩ ⟨C.2.1⟩ ⟨C.1⟩
      hAssoc (fun a => (hOne a).1) (fun a => (hInv a).1)
    exact @cayley_of_left_invariant (Fin n) groupFin G hAdj

end OMA.Mo156947

open OMA.Mo156947 in
theorem OMA.solution : type_of% @OMA.S_mo_156947.main := by
  refine ⟨vertex_test, ?_⟩
  intro n G _
  exact ⟨certificate_lengths G, cayley_iff_certificate G⟩
