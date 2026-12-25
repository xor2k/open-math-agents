import OMAStatements.S_mo_258507
import Mathlib

namespace OMA258507

open OMA.S_mo_258507

lemma coeff_prod_one_add {R : Type u} [CommRing R] {ι : Type u} [DecidableEq ι]
    (s : Finset ι) (d : ι → R) :
    ∀ k : ℕ, (∏ i ∈ s, (1 + Polynomial.C (d i) * Polynomial.X)).coeff k =
      ∑ t ∈ s.powersetCard k, ∏ i ∈ t, d i := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ n =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha]
    cases k with
    | zero =>
      simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    | succ n =>
      have hmul : ((1 + Polynomial.C (d a) * Polynomial.X) *
          ∏ i ∈ s, (1 + Polynomial.C (d i) * Polynomial.X)).coeff (n + 1) =
          (∏ i ∈ s, (1 + Polynomial.C (d i) * Polynomial.X)).coeff (n + 1) +
          d a * (∏ i ∈ s, (1 + Polynomial.C (d i) * Polynomial.X)).coeff n := by
        rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      rw [hmul, ih (n + 1), ih n, Finset.powersetCard_succ_insert ha,
        Finset.sum_union]
      · congr 1
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hna : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
          rw [Finset.prod_insert hna]
        · intro t₁ ht₁ t₂ ht₂ heq
          have h1 : a ∉ t₁ := fun h => ha ((Finset.mem_powersetCard.mp ht₁).1 h)
          have h2 : a ∉ t₂ := fun h => ha ((Finset.mem_powersetCard.mp ht₂).1 h)
          have := congrArg (fun u => u.erase a) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))

lemma part1 (R : Type u) [CommRing R] (ι ι₂ : Type u)
    [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix ι ι R) (B : Matrix ι₂ ι₂ R) (g : Matrix.GeneralLinearGroup ι R)
    (d : ι → R) (a : R) :
    chernWeilPoly (g.val * A * (g⁻¹).val) = chernWeilPoly A ∧
    chernWeilClass A 0 = 1 ∧
    (∀ k : ℕ, Fintype.card ι < k → chernWeilClass A k = 0) ∧
    chernWeilPoly (Matrix.fromBlocks A 0 0 B) = chernWeilPoly A * chernWeilPoly B ∧
    (∀ k : ℕ, chernWeilClass (Matrix.fromBlocks A 0 0 B) k =
      ∑ i ∈ Finset.range (k + 1), chernWeilClass A i * chernWeilClass B (k - i)) ∧
    (∀ k : ℕ, chernWeilClass (Matrix.diagonal d) k =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, d i) ∧
    chernWeilClass (fun (_ _ : PUnit.{u + 1}) => a) 0 = 1 ∧
    chernWeilClass (fun (_ _ : PUnit.{u + 1}) => a) 1 = a ∧
    (∀ k : ℕ, 2 ≤ k → chernWeilClass (fun (_ _ : PUnit.{u + 1}) => a) k = 0) := by
  let gP : Matrix ι ι (Polynomial R) := g.val.map Polynomial.C
  let giP : Matrix ι ι (Polynomial R) := (g⁻¹).val.map Polynomial.C
  have hg_mul : gP * giP = 1 := by
    have h : g.val * (g⁻¹).val = 1 := g.mul_inv
    rw [← Matrix.map_mul, h]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hgi_mul : giP * gP = 1 := by
    have h : (g⁻¹).val * g.val = 1 := g.inv_mul
    rw [← Matrix.map_mul, h]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hconj : chernWeilPoly (g.val * A * (g⁻¹).val) = chernWeilPoly A := by
    unfold chernWeilPoly
    have hmat : (1 : Matrix ι ι (Polynomial R)) +
        (Polynomial.X : Polynomial R) • (g.val * A * (g⁻¹).val).map Polynomial.C =
        gP * ((1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C) * giP := by
      rw [Matrix.map_mul, Matrix.map_mul]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hg_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hg_mul,
      Matrix.det_one, one_mul]
  have hc0 : chernWeilClass A 0 = 1 := by
    unfold chernWeilClass chernWeilPoly
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hev := (Polynomial.evalRingHom (0 : R)).map_det
      ((1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C)
    change (Polynomial.evalRingHom (0 : R))
      (((1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C).det) = 1
    rw [hev]
    have hmat : (Polynomial.evalRingHom 0).mapMatrix
        ((1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C) =
        (1 : Matrix ι ι R) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [hmat, Matrix.det_one]
  have hdeg : ∀ k : ℕ, Fintype.card ι < k → chernWeilClass A k = 0 := by
    intro k hk
    unfold chernWeilClass chernWeilPoly
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Matrix.det_apply]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (by omega : 0 < k)).mpr ?_
    intro σ _
    have hterm : (Equiv.Perm.sign σ • ∏ i : ι,
        ((1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C) (σ i) i).natDegree
        ≤ Fintype.card ι := by
      calc _ ≤ (∏ i : ι,
            ((1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C) (σ i) i).natDegree := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        _ ≤ ∑ i : ι,
            (((1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C) (σ i) i).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => by
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · by_cases h : σ i = i <;> simp [h]
            · change (Polynomial.X * Polynomial.C (A (σ i) i)).natDegree ≤ 1
              calc _ ≤ (Polynomial.X : Polynomial R).natDegree +
                      (Polynomial.C (A (σ i) i)).natDegree := Polynomial.natDegree_mul_le
                _ ≤ 1 + 0 := add_le_add Polynomial.natDegree_X_le (Polynomial.natDegree_C _).le
                _ = 1 := rfl
        _ = Fintype.card ι := by simp
    exact lt_of_le_of_lt hterm hk
  have hblocks : chernWeilPoly (Matrix.fromBlocks A 0 0 B) = chernWeilPoly A * chernWeilPoly B := by
    unfold chernWeilPoly
    have hmat : (1 : Matrix (ι ⊕ ι₂) (ι ⊕ ι₂) (Polynomial R)) +
        (Polynomial.X : Polynomial R) • (Matrix.fromBlocks A 0 0 B).map Polynomial.C =
        Matrix.fromBlocks
          ((1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C) 0 0
          ((1 : Matrix ι₂ ι₂ (Polynomial R)) + (Polynomial.X : Polynomial R) • B.map Polynomial.C) := by
      ext i j
      cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂]
  have hwhit : ∀ k : ℕ, chernWeilClass (Matrix.fromBlocks A 0 0 B) k =
      ∑ i ∈ Finset.range (k + 1), chernWeilClass A i * chernWeilClass B (k - i) := by
    intro k
    unfold chernWeilClass
    rw [hblocks, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (chernWeilPoly A).coeff i * (chernWeilPoly B).coeff j) k]
  have hdiag : ∀ k : ℕ, chernWeilClass (Matrix.diagonal d) k =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, d i := by
    intro k
    unfold chernWeilClass chernWeilPoly
    have hmat : (1 : Matrix ι ι (Polynomial R)) +
        (Polynomial.X : Polynomial R) • (Matrix.diagonal d).map Polynomial.C =
        Matrix.diagonal fun i => 1 + Polynomial.C (d i) * Polynomial.X := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul]
        rw [mul_comm]
      · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, Matrix.map_apply,
          Matrix.diagonal_apply_ne _ hij, smul_eq_mul, map_zero, mul_zero, add_zero]
    rw [hmat, Matrix.det_diagonal, coeff_prod_one_add]
  have hline_poly : chernWeilPoly (fun (_ _ : PUnit.{u + 1}) => a) = 1 + Polynomial.C a * Polynomial.X := by
    unfold chernWeilPoly
    rw [Matrix.det_unique]
    change (1 : Polynomial R) + Polynomial.X * Polynomial.C a = 1 + Polynomial.C a * Polynomial.X
    ring
  refine ⟨hconj, hc0, hdeg, hblocks, hwhit, hdiag, ?_, ?_, ?_⟩
  · unfold chernWeilClass; rw [hline_poly, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X]; simp
  · unfold chernWeilClass; rw [hline_poly, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X]; simp
  · intro k hk
    unfold chernWeilClass; rw [hline_poly, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega]

lemma poly_eq_of_deg_le_one {R : Type u} [CommRing R] (p q : Polynomial R)
    (h0 : p.coeff 0 = q.coeff 0) (h1 : p.coeff 1 = q.coeff 1)
    (hp : ∀ k : ℕ, 1 < k → p.coeff k = 0) (hq : ∀ k : ℕ, 1 < k → q.coeff k = 0) :
    p = q := by
  ext k
  cases k with
  | zero => exact h0
  | succ n =>
    cases n with
    | zero => exact h1
    | succ m => rw [hp (m + 2) (by omega), hq (m + 2) (by omega)]

lemma part2 (Ctx : BundleCtx.{u}) (Coh₁ Coh₂ : Ctx.Obj → Type u)
    [∀ X, CommRing (Coh₁ X)] [∀ X, CommRing (Coh₂ X)]
    (pull₁ : ∀ {X Y}, Ctx.Hom X Y → Coh₁ Y →+* Coh₁ X)
    (pull₂ : ∀ {X Y}, Ctx.Hom X Y → Coh₂ Y →+* Coh₂ X)
    (T₁ : ChernTheory Ctx Coh₁ pull₁) (T₂ : ChernTheory Ctx Coh₂ pull₂)
    (cyc : ∀ X, Coh₁ X →+* Coh₂ X)
    (hsplit : IsSplitFor Ctx Coh₂ pull₂)
    (hnat : ∀ {X Y} (f : Ctx.Hom X Y) (x : Coh₁ Y), cyc X (pull₁ f x) = pull₂ f (cyc Y x))
    (hline : ∀ {X} (L : Ctx.Bun X), Ctx.isLine L → cyc X ((T₁.c L).coeff 1) = (T₂.c L).coeff 1)
    (X : Ctx.Obj) (E : Ctx.Bun X) (k : ℕ) :
    cyc X ((T₁.c E).coeff k) = (T₂.c E).coeff k := by
  have hfilt : ∀ {Y : Ctx.Obj} {F : Ctx.Bun Y}, HasLineFiltration Ctx F →
      (T₁.c F).map (cyc Y) = T₂.c F := by
    intro Y F hf
    induction hf with
    | zero => rw [T₁.c_zero_obj, T₂.c_zero_obj, Polynomial.map_one]
    | line L hL =>
      apply poly_eq_of_deg_le_one
      · rw [Polynomial.coeff_map, T₁.c_coeff_zero, T₂.c_coeff_zero, map_one]
      · rw [Polynomial.coeff_map, hline L hL]
      · intro m hm
        rw [Polynomial.coeff_map, T₁.c_coeff_gt_rank L m (by rw [Ctx.rank_line L hL]; exact hm), map_zero]
      · intro m hm
        exact T₂.c_coeff_gt_rank L m (by rw [Ctx.rank_line L hL]; exact hm)
    | ext E' F' E'' hex _ _ ih1 ih2 =>
      rw [T₁.c_exact E' F' E'' hex, T₂.c_exact E' F' E'' hex, Polynomial.map_mul, ih1, ih2]
  obtain ⟨Y, f, hfinj, hF⟩ := hsplit X E
  apply hfinj
  have hlhs : pull₂ f (cyc X ((T₁.c E).coeff k)) = ((T₁.c (Ctx.pull f E)).map (cyc Y)).coeff k := by
    rw [← hnat f, Polynomial.coeff_map, T₁.c_pull, Polynomial.coeff_map]
  have hrhs : pull₂ f ((T₂.c E).coeff k) = (T₂.c (Ctx.pull f E)).coeff k := by
    rw [T₂.c_pull, Polynomial.coeff_map]
  rw [hlhs, hrhs, hfilt hF]

lemma part4 :
    ¬ Function.Injective toyCycleMap ∧
    ¬ Function.Surjective toyCycleMap ∧
    ∃ (T₁ T₂ : ChernTheory toyCtx (fun _ => TrivSqZeroExt ℤ ℤ) (fun _ => RingHom.id _)),
      (∀ (L : toyCtx.Bun PUnit.unit), toyCtx.isLine L →
        toyCycleMap ((T₁.c L).coeff 1) = (T₂.c L).coeff 1) ∧
      (∃ L : toyCtx.Bun PUnit.unit, toyCtx.isLine L ∧
        (T₁.c L).coeff 1 ≠ (T₂.c L).coeff 1) ∧
      (∀ (E : toyCtx.Bun PUnit.unit) (k : ℕ),
        toyCycleMap ((T₁.c E).coeff k) = (T₂.c E).coeff k) := by
  have hninj : ¬ Function.Injective toyCycleMap := by
    intro h
    have heq : toyCycleMap (TrivSqZeroExt.inr 1) = toyCycleMap 0 := by
      apply TrivSqZeroExt.ext
      · change (0 : ℤ) = 0; rfl
      · change (0 : ℤ) = 0; rfl
    have := congrArg TrivSqZeroExt.snd (h heq)
    norm_num at this
  have hnsurj : ¬ Function.Surjective toyCycleMap := by
    intro h
    obtain ⟨x, hx⟩ := h (TrivSqZeroExt.inr 1)
    have h2 : (0 : ℤ) = 1 := congrArg TrivSqZeroExt.snd hx
    norm_num at h2
  let prodChern (φ : ℤ × ℤ → TrivSqZeroExt ℤ ℤ) (E : List (ℤ × ℤ)) :
      Polynomial (TrivSqZeroExt ℤ ℤ) :=
    (E.map fun p => 1 + Polynomial.C (φ p) * Polynomial.X).prod
  have hcoeff0 : ∀ (φ : ℤ × ℤ → TrivSqZeroExt ℤ ℤ) (E : List (ℤ × ℤ)),
      (prodChern φ E).coeff 0 = 1 := by
    intro φ E
    induction E with
    | nil => simp [prodChern]
    | cons p ps ih =>
      simp only [prodChern, List.map_cons, List.prod_cons]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]
      change (1 + Polynomial.C (φ p) * Polynomial.X).eval 0 *
        Polynomial.eval 0 (prodChern φ ps) = 1
      rw [show Polynomial.eval 0 (prodChern φ ps) = (prodChern φ ps).coeff 0 from
        (Polynomial.coeff_zero_eq_eval_zero _).symm, ih]; simp
  have hcoeff_gt : ∀ (φ : ℤ × ℤ → TrivSqZeroExt ℤ ℤ) (E : List (ℤ × ℤ)) (k : ℕ),
      E.length < k → (prodChern φ E).coeff k = 0 := by
    intro φ E k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg_le : ∀ qs : List (ℤ × ℤ), (prodChern φ qs).natDegree ≤ qs.length := by
      intro qs
      induction qs with
      | nil => simp [prodChern]
      | cons q qs' ihq =>
        simp only [prodChern, List.map_cons, List.prod_cons, List.length_cons] at *
        have h1 : (1 + Polynomial.C (φ q) * Polynomial.X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans Polynomial.natDegree_mul_le (by simp)
        calc ((1 + Polynomial.C (φ q) * Polynomial.X) * prodChern φ qs').natDegree
            ≤ (1 + Polynomial.C (φ q) * Polynomial.X).natDegree + (prodChern φ qs').natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 1 + qs'.length := add_le_add h1 ihq
          _ = qs'.length + 1 := add_comm _ _
    exact lt_of_le_of_lt (hdeg_le E) hk
  let mkTheory (φ : ℤ × ℤ → TrivSqZeroExt ℤ ℤ) :
      ChernTheory toyCtx (fun _ => TrivSqZeroExt ℤ ℤ) (fun _ => RingHom.id _) :=
    { c := prodChern φ
      c_zero_obj := fun _ => rfl
      c_coeff_zero := fun E => hcoeff0 φ E
      c_coeff_gt_rank := fun E k hk => hcoeff_gt φ E k hk
      c_pull := fun _ _ => by dsimp [toyCtx]; simp [Polynomial.map_id]
      c_exact := fun {X} E' E E'' hex => by
        dsimp only [toyCtx] at E' E E'' hex ⊢
        change prodChern φ E = prodChern φ E' * prodChern φ E''
        rw [hex]; simp [prodChern, List.map_append, List.prod_append] }
  let T₁ := mkTheory fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  let T₂ := mkTheory fun p => TrivSqZeroExt.inl p.1
  have hline : ∀ (L : toyCtx.Bun PUnit.unit), toyCtx.isLine L →
      toyCycleMap ((T₁.c L).coeff 1) = (T₂.c L).coeff 1 := by
    intro L hL
    cases L with
    | nil => simp [toyCtx] at hL
    | cons p ps =>
      cases ps with
      | nil =>
        have h1 : (T₁.c (X := PUnit.unit) [p]).coeff 1 = TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2 := by
          change ((1 + Polynomial.C (TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2) *
            Polynomial.X) * 1).coeff 1 = _
          simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
        have h2 : (T₂.c (X := PUnit.unit) [p]).coeff 1 = TrivSqZeroExt.inl p.1 := by
          change ((1 + Polynomial.C (TrivSqZeroExt.inl p.1) *
            Polynomial.X) * 1).coeff 1 = _
          simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
        rw [h1, h2]
        apply TrivSqZeroExt.ext
        · change (TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2).fst = (TrivSqZeroExt.inl p.1).fst
          simp
        · change (0 : ℤ) = 0
          rfl
      | cons _ _ => simp [toyCtx] at hL
  have hdiff : ∃ L : toyCtx.Bun PUnit.unit, toyCtx.isLine L ∧
      (T₁.c L).coeff 1 ≠ (T₂.c L).coeff 1 := by
    refine ⟨[(0, 1)], rfl, fun h => ?_⟩
    have := congrArg TrivSqZeroExt.snd h
    simp [T₁, T₂, mkTheory, prodChern, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X] at this
  have hcompat : ∀ (E : toyCtx.Bun PUnit.unit) (k : ℕ),
      toyCycleMap ((T₁.c E).coeff k) = (T₂.c E).coeff k := by
    intro E k
    have hsplit : IsSplitFor toyCtx (fun _ => TrivSqZeroExt ℤ ℤ) (fun _ => RingHom.id _) := by
      intro X F
      refine ⟨PUnit.unit, PUnit.unit, Function.injective_id, ?_⟩
      change HasLineFiltration toyCtx F
      induction F with
      | nil => exact HasLineFiltration.zero
      | cons p ps ih =>
        exact HasLineFiltration.ext (Ctx := toyCtx) (X := PUnit.unit) [p] (p :: ps) ps rfl
          (HasLineFiltration.line (Ctx := toyCtx) [p] rfl) ih
    exact part2 toyCtx _ _ _ _ T₁ T₂ (fun _ => toyCycleMap) hsplit
      (fun _ _ => rfl) (fun L hL => hline L hL) PUnit.unit E k
  exact ⟨hninj, hnsurj, T₁, T₂, hline, hdiff, hcompat⟩

end OMA258507

theorem OMA.solution : type_of% @OMA.S_mo_258507.main := by
  refine ⟨OMA258507.part1, OMA258507.part2, ?_, OMA258507.part4⟩
  intro Ctx Coh _ pull T₁ T₂ hsplit hline X E k
  exact OMA258507.part2 Ctx Coh Coh pull pull T₁ T₂ (fun _ => RingHom.id _) hsplit
    (fun _ _ => rfl) hline X E k
