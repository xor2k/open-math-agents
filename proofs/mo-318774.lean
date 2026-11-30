import OMAStatements.S_mo_318774

/-!
Closed formulas for the second moments `E[R i * R j]` of ranks under the Plackett-Luce
model for every finite number of items `n` and positive weights `w`.

Each rank `R i` is expanded as `1 + ∑ k ≠ i, 1[k before i]`, reducing `E[R i * R j]`
to marginal precedence probabilities involving two, three, or four items. These marginal
probabilities satisfy the Luce choice axioms and are proved by induction on `n` via
decomposing permutations of `Fin (m + 1)` into the first drawn item and a permutation
of the remaining `m` items.
-/

namespace MO318774Proof

open OMA.S_mo_318774

/-- Permutation of `Fin (m + 1)` mapping `0 ↦ a` and `k.succ ↦ a.succAbove k`. -/
noncomputable def shiftPerm {m : ℕ} (a : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cases a a.succAbove) (by
    refine (Finite.injective_iff_bijective).mp ?_
    intro x y hxy
    refine Fin.cases (fun y hxy => ?_) (fun x' y hxy => ?_) x y hxy
    · refine Fin.cases (fun _ => rfl) (fun y' hxy => ?_) y hxy
      exact absurd hxy.symm (Fin.succAbove_ne a y')
    · refine Fin.cases (fun hxy => ?_) (fun y' hxy => ?_) y hxy
      · exact absurd hxy (Fin.succAbove_ne a x')
      · exact congrArg Fin.succ (Fin.succAbove_right_injective hxy))

lemma shiftPerm_zero {m : ℕ} (a : Fin (m + 1)) : shiftPerm a 0 = a := by
  simp [shiftPerm]

lemma shiftPerm_succ {m : ℕ} (a : Fin (m + 1)) (k : Fin m) :
    shiftPerm a k.succ = a.succAbove k := by
  simp [shiftPerm]

lemma shiftPerm_symm_self {m : ℕ} (a : Fin (m + 1)) : (shiftPerm a).symm a = 0 := by
  rw [Equiv.symm_apply_eq, shiftPerm_zero]

lemma shiftPerm_symm_succAbove {m : ℕ} (a : Fin (m + 1)) (k : Fin m) :
    (shiftPerm a).symm (a.succAbove k) = k.succ := by
  rw [Equiv.symm_apply_eq, shiftPerm_succ]

lemma exists_succAbove_of_ne {m : ℕ} {a x : Fin (m + 1)} (h : x ≠ a) :
    ∃ k : Fin m, a.succAbove k = x := by
  set t := (shiftPerm a).symm x
  have ht0 : t ≠ 0 := by
    intro ht
    apply h
    have hx : x = shiftPerm a t := (Equiv.apply_symm_apply (shiftPerm a) x).symm
    rw [hx, ht, shiftPerm_zero]
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr ht0
  refine ⟨k, ?_⟩
  rw [← shiftPerm_succ a k, hk]
  exact Equiv.apply_symm_apply (shiftPerm a) x

/-- Lift a permutation of `Fin m` to `Fin (m + 1)` fixing `0`. -/
def liftPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun k => (τ k).succ)
  invFun := Fin.cases 0 (fun k => (τ.symm k).succ)
  left_inv := by
    intro x
    refine Fin.cases ?_ ?_ x <;> simp
  right_inv := by
    intro x
    refine Fin.cases ?_ ?_ x <;> simp

lemma liftPerm_zero {m : ℕ} (τ : Equiv.Perm (Fin m)) : liftPerm τ 0 = 0 := rfl

lemma liftPerm_succ {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : Fin m) :
    liftPerm τ k.succ = (τ k).succ := by
  simp [liftPerm]

lemma liftPerm_symm_zero {m : ℕ} (τ : Equiv.Perm (Fin m)) : (liftPerm τ).symm 0 = 0 := rfl

lemma liftPerm_symm_succ {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : Fin m) :
    (liftPerm τ).symm k.succ = (τ.symm k).succ := by
  simp [liftPerm]

/-- Prepend item `a` before permutation `τ` of the remaining `m` items. -/
noncomputable def consPerm {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (liftPerm τ).trans (shiftPerm a)

lemma consPerm_zero {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    consPerm a τ 0 = a := by
  simp [consPerm, liftPerm_zero, shiftPerm_zero]

lemma consPerm_succ {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (k : Fin m) :
    consPerm a τ k.succ = a.succAbove (τ k) := by
  simp [consPerm, liftPerm_succ, shiftPerm_succ]

lemma consPerm_symm_self {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    (consPerm a τ).symm a = 0 := by
  simp [consPerm, shiftPerm_symm_self, liftPerm_symm_zero]

lemma consPerm_symm_succAbove {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (x : Fin m) :
    (consPerm a τ).symm (a.succAbove x) = (τ.symm x).succ := by
  simp [consPerm, shiftPerm_symm_succAbove, liftPerm_symm_succ]

/-- Equivalence `Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1))`. -/
noncomputable def consPermEquiv {m : ℕ} :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun p => consPerm p.1 p.2) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨a₁, τ₁⟩ ⟨a₂, τ₂⟩ h
      have ha : a₁ = a₂ := by
        have h0 := congrArg (fun σ => σ 0) h
        simpa [consPerm_zero] using h0
      subst ha
      have hτ : liftPerm τ₁ = liftPerm τ₂ := by
        refine Equiv.ext fun x => ?_
        have hx := congrArg (fun σ => (shiftPerm a₁).symm (σ x)) h
        simpa [consPerm] using hx
      have hτ' : τ₁ = τ₂ := by
        refine Equiv.ext fun k => ?_
        have hk := congrArg (fun σ => σ k.succ) hτ
        simp only [liftPerm_succ] at hk
        exact Fin.succ_injective _ hk
      subst hτ'
      rfl
    · simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Nat.factorial_succ])

lemma sum_perm_succ {m : ℕ} (f : Equiv.Perm (Fin (m + 1)) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), f σ =
      ∑ a : Fin (m + 1), ∑ τ : Equiv.Perm (Fin m), f (consPerm a τ) := by
  rw [← Equiv.sum_comp consPermEquiv f, Fintype.sum_prod_type]
  rfl

lemma finset_Ici_succ {m : ℕ} (r : Fin m) :
    Finset.Ici r.succ = (Finset.Ici r).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
  ext x
  refine Fin.cases ?_ ?_ x
  · simp
  · intro y
    simp [Fin.succ_le_succ_iff]

lemma prob_consPerm {m : ℕ} (w : Fin (m + 1) → ℝ) (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    prob w (consPerm a τ) = (w a / ∑ x : Fin (m + 1), w x) * prob (w ∘ a.succAbove) τ := by
  unfold prob
  rw [Fin.prod_univ_succ]
  congr 1
  · have hIci : Finset.Ici (0 : Fin (m + 1)) = Finset.univ := by
      ext x
      simp
    rw [consPerm_zero, hIci]
    congr 1
    exact Equiv.sum_comp (consPerm a τ) w
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [consPerm_succ, finset_Ici_succ r, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Function.comp_apply, consPerm_succ]

lemma sum_compl_step {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)} {C : ℝ}
    (hW : ∑ x : Fin n, w x ≠ 0) (hWS : ∑ x ∈ S, w x ≠ 0) :
    C / (∑ x : Fin n, w x) +
        ∑ a ∈ Sᶜ, (w a / ∑ x : Fin n, w x) * (C / ∑ x ∈ S, w x) =
      C / ∑ x ∈ S, w x := by
  rw [← Finset.sum_mul, ← Finset.sum_div]
  have hcompl : ∑ a ∈ Sᶜ, w a = (∑ x : Fin n, w x) - ∑ x ∈ S, w x := by
    have h := Finset.sum_add_sum_compl S w
    linarith
  rw [hcompl]
  field_simp
  ring

/-- Precedence indicator: `1` if item `k` is drawn strictly before item `i`, else `0`. -/
def ind {n : ℕ} (σ : Equiv.Perm (Fin n)) (k i : Fin n) : ℝ :=
  if σ.symm k < σ.symm i then 1 else 0

lemma sum_prob : ∀ {n : ℕ} (w : Fin n → ℝ), (∀ i, 0 < w i) →
    ∑ σ : Equiv.Perm (Fin n), prob w σ = 1
  | 0, w, hw => by
    simp [prob]
  | m + 1, w, hw => by
    rw [sum_perm_succ]
    have hsum_pos : 0 < ∑ x : Fin (m + 1), w x :=
      Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty
    have hinner : ∀ a : Fin (m + 1),
        ∑ τ : Equiv.Perm (Fin m), prob w (consPerm a τ) = w a / ∑ x : Fin (m + 1), w x := by
      intro a
      simp_rw [prob_consPerm, ← Finset.mul_sum]
      rw [sum_prob (w ∘ a.succAbove) (fun x => hw (a.succAbove x)), mul_one]
    simp_rw [hinner, ← Finset.sum_div]
    exact div_self hsum_pos.ne'

lemma sum_prob_ind : ∀ {n : ℕ} (w : Fin n → ℝ), (∀ i, 0 < w i) →
    ∀ {k i : Fin n}, k ≠ i →
      ∑ σ : Equiv.Perm (Fin n), prob w σ * ind σ k i = w k / (w i + w k)
  | 0, w, hw, k, i, _ => k.elim0
  | m + 1, w, hw, k, i, hki => by
    have hW : ∑ x : Fin (m + 1), w x ≠ 0 :=
      (Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty).ne'
    have hS_pos : w i + w k ≠ 0 := by linarith [hw i, hw k]
    have hik : i ≠ k := hki.symm
    rw [sum_perm_succ]
    have hterm : ∀ a : Fin (m + 1),
        ∑ τ : Equiv.Perm (Fin m), prob w (consPerm a τ) * ind (consPerm a τ) k i =
          (w a / ∑ x : Fin (m + 1), w x) *
            ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * ind (consPerm a τ) k i := by
      intro a
      simp_rw [prob_consPerm, mul_assoc, ← Finset.mul_sum]
    simp_rw [hterm]
    rw [← Finset.sum_add_sum_compl ({i, k} : Finset (Fin (m + 1)))]
    have hpair : ∑ a ∈ ({i, k} : Finset (Fin (m + 1))),
        (w a / ∑ x : Fin (m + 1), w x) *
          ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * ind (consPerm a τ) k i =
        w k / ∑ x : Fin (m + 1), w x := by
      rw [Finset.sum_pair hik]
      have hi : ∀ τ : Equiv.Perm (Fin m), ind (consPerm i τ) k i = 0 := by
        intro τ
        simp [ind, consPerm_symm_self]
      obtain ⟨i', hi'⟩ := exists_succAbove_of_ne hki.symm
      have hk : ∀ τ : Equiv.Perm (Fin m), ind (consPerm k τ) k i = 1 := by
        intro τ
        rw [← hi']
        simp [ind, consPerm_symm_self, consPerm_symm_succAbove, Fin.succ_pos]
      simp_rw [hi, hk, mul_zero, Finset.sum_const_zero, mul_zero, zero_add, mul_one]
      rw [sum_prob (w ∘ k.succAbove) (fun x => hw (k.succAbove x)), mul_one]
    have hcompl : ∑ a ∈ ({i, k} : Finset (Fin (m + 1)))ᶜ,
        (w a / ∑ x : Fin (m + 1), w x) *
          ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * ind (consPerm a τ) k i =
        ∑ a ∈ ({i, k} : Finset (Fin (m + 1)))ᶜ,
          (w a / ∑ x : Fin (m + 1), w x) * (w k / (w i + w k)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      obtain ⟨hai, hak⟩ := ha
      obtain ⟨i', hi'⟩ := exists_succAbove_of_ne (Ne.symm hai)
      obtain ⟨k', hk'⟩ := exists_succAbove_of_ne (Ne.symm hak)
      have hk'i' : k' ≠ i' := by
        intro heq
        apply hki
        rw [← hk', ← hi', heq]
      have hind : ∀ τ : Equiv.Perm (Fin m), ind (consPerm a τ) k i = ind τ k' i' := by
        intro τ
        rw [← hk', ← hi']
        simp [ind, consPerm_symm_succAbove, Fin.succ_lt_succ_iff]
      simp_rw [hind]
      rw [sum_prob_ind (w ∘ a.succAbove) (fun x => hw (a.succAbove x)) hk'i']
      simp [Function.comp_apply, hi', hk']
    rw [hpair, hcompl]
    have hsumS : ∑ x ∈ ({i, k} : Finset (Fin (m + 1))), w x = w i + w k := Finset.sum_pair hik
    have hstep := sum_compl_step (S := ({i, k} : Finset (Fin (m + 1)))) (C := w k) hW (by rw [hsumS]; exact hS_pos)
    rwa [hsumS] at hstep

lemma sum_prob_ind_first3 : ∀ {n : ℕ} (w : Fin n → ℝ), (∀ i, 0 < w i) →
    ∀ {i j k : Fin n}, i ≠ j → i ≠ k → j ≠ k →
      ∑ σ : Equiv.Perm (Fin n), prob w σ * (ind σ k i * ind σ k j) = w k / (w i + w j + w k)
  | 0, w, hw, i, j, k, _, _, _ => i.elim0
  | m + 1, w, hw, i, j, k, hij, hik, hjk => by
    have hW : ∑ x : Fin (m + 1), w x ≠ 0 :=
      (Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty).ne'
    have hS_pos : w i + w j + w k ≠ 0 := by linarith [hw i, hw j, hw k]
    rw [sum_perm_succ]
    have hterm : ∀ a : Fin (m + 1),
        ∑ τ : Equiv.Perm (Fin m), prob w (consPerm a τ) * (ind (consPerm a τ) k i * ind (consPerm a τ) k j) =
          (w a / ∑ x : Fin (m + 1), w x) *
            ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * (ind (consPerm a τ) k i * ind (consPerm a τ) k j) := by
      intro a
      simp_rw [prob_consPerm, mul_assoc, ← Finset.mul_sum]
    simp_rw [hterm]
    rw [← Finset.sum_add_sum_compl ({i, j, k} : Finset (Fin (m + 1)))]
    have hi_notin : i ∉ ({j, k} : Finset (Fin (m + 1))) := by simp [hij, hik]
    have hsumS : ∑ x ∈ ({i, j, k} : Finset (Fin (m + 1))), w x = w i + w j + w k := by
      rw [Finset.sum_insert hi_notin, Finset.sum_pair hjk]
      ring
    have hS : ∑ a ∈ ({i, j, k} : Finset (Fin (m + 1))),
        (w a / ∑ x : Fin (m + 1), w x) *
          ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * (ind (consPerm a τ) k i * ind (consPerm a τ) k j) =
        w k / ∑ x : Fin (m + 1), w x := by
      rw [Finset.sum_insert hi_notin, Finset.sum_pair hjk]
      have hi0 : ∀ τ : Equiv.Perm (Fin m), ind (consPerm i τ) k i = 0 := by
        intro τ; simp [ind, consPerm_symm_self]
      have hj0 : ∀ τ : Equiv.Perm (Fin m), ind (consPerm j τ) k j = 0 := by
        intro τ; simp [ind, consPerm_symm_self]
      obtain ⟨i', hi'⟩ := exists_succAbove_of_ne hik
      obtain ⟨j', hj'⟩ := exists_succAbove_of_ne hjk
      have hk1 : ∀ τ : Equiv.Perm (Fin m), ind (consPerm k τ) k i * ind (consPerm k τ) k j = 1 := by
        intro τ
        rw [← hi', ← hj']
        simp [ind, consPerm_symm_self, consPerm_symm_succAbove, Fin.succ_pos]
      simp_rw [hi0, zero_mul, mul_zero, Finset.sum_const_zero, mul_zero, zero_add]
      simp_rw [hj0, mul_zero, Finset.sum_const_zero, mul_zero, zero_add]
      simp_rw [hk1, mul_one]
      rw [sum_prob (w ∘ k.succAbove) (fun x => hw (k.succAbove x)), mul_one]
    have hcompl : ∑ a ∈ ({i, j, k} : Finset (Fin (m + 1)))ᶜ,
        (w a / ∑ x : Fin (m + 1), w x) *
          ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * (ind (consPerm a τ) k i * ind (consPerm a τ) k j) =
        ∑ a ∈ ({i, j, k} : Finset (Fin (m + 1)))ᶜ,
          (w a / ∑ x : Fin (m + 1), w x) * (w k / (w i + w j + w k)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      obtain ⟨hai, haj, hak⟩ := ha
      obtain ⟨i', hi'⟩ := exists_succAbove_of_ne (Ne.symm hai)
      obtain ⟨j', hj'⟩ := exists_succAbove_of_ne (Ne.symm haj)
      obtain ⟨k', hk'⟩ := exists_succAbove_of_ne (Ne.symm hak)
      have hi'j' : i' ≠ j' := fun h => hij (by rw [← hi', ← hj', h])
      have hi'k' : i' ≠ k' := fun h => hik (by rw [← hi', ← hk', h])
      have hj'k' : j' ≠ k' := fun h => hjk (by rw [← hj', ← hk', h])
      have hind : ∀ τ : Equiv.Perm (Fin m),
          ind (consPerm a τ) k i * ind (consPerm a τ) k j = ind τ k' i' * ind τ k' j' := by
        intro τ
        rw [← hi', ← hj', ← hk']
        simp [ind, consPerm_symm_succAbove, Fin.succ_lt_succ_iff]
      simp_rw [hind]
      rw [sum_prob_ind_first3 (w ∘ a.succAbove) (fun x => hw (a.succAbove x)) hi'j' hi'k' hj'k']
      simp [Function.comp_apply, hi', hj', hk']
    rw [hS, hcompl]
    have hstep := sum_compl_step (S := ({i, j, k} : Finset (Fin (m + 1)))) (C := w k) hW (by rw [hsumS]; exact hS_pos)
    rwa [hsumS] at hstep

lemma sum_prob_ind_two_lt_one : ∀ {n : ℕ} (w : Fin n → ℝ), (∀ i, 0 < w i) →
    ∀ {i k l : Fin n}, i ≠ k → i ≠ l → k ≠ l →
      ∑ σ : Equiv.Perm (Fin n), prob w σ * (ind σ k i * ind σ l i) =
        w k * w l / (w i + w k + w l) * (1 / (w i + w k) + 1 / (w i + w l))
  | 0, w, hw, i, k, l, _, _, _ => i.elim0
  | m + 1, w, hw, i, k, l, hik, hil, hkl => by
    have hW : ∑ x : Fin (m + 1), w x ≠ 0 :=
      (Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty).ne'
    have hS_pos : w i + w k + w l ≠ 0 := by linarith [hw i, hw k, hw l]
    have hik_pos : w i + w k ≠ 0 := by linarith [hw i, hw k]
    have hil_pos : w i + w l ≠ 0 := by linarith [hw i, hw l]
    rw [sum_perm_succ]
    have hterm : ∀ a : Fin (m + 1),
        ∑ τ : Equiv.Perm (Fin m), prob w (consPerm a τ) * (ind (consPerm a τ) k i * ind (consPerm a τ) l i) =
          (w a / ∑ x : Fin (m + 1), w x) *
            ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * (ind (consPerm a τ) k i * ind (consPerm a τ) l i) := by
      intro a
      simp_rw [prob_consPerm, mul_assoc, ← Finset.mul_sum]
    simp_rw [hterm]
    rw [← Finset.sum_add_sum_compl ({i, k, l} : Finset (Fin (m + 1)))]
    have hi_notin : i ∉ ({k, l} : Finset (Fin (m + 1))) := by simp [hik, hil]
    have hsumS : ∑ x ∈ ({i, k, l} : Finset (Fin (m + 1))), w x = w i + w k + w l := by
      rw [Finset.sum_insert hi_notin, Finset.sum_pair hkl]
      ring
    set C := w k * w l * (1 / (w i + w k) + 1 / (w i + w l))
    have hS : ∑ a ∈ ({i, k, l} : Finset (Fin (m + 1))),
        (w a / ∑ x : Fin (m + 1), w x) *
          ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * (ind (consPerm a τ) k i * ind (consPerm a τ) l i) =
        C / ∑ x : Fin (m + 1), w x := by
      rw [Finset.sum_insert hi_notin, Finset.sum_pair hkl]
      have hi0 : ∀ τ : Equiv.Perm (Fin m), ind (consPerm i τ) k i = 0 := by
        intro τ; simp [ind, consPerm_symm_self]
      obtain ⟨ik', hik'⟩ := exists_succAbove_of_ne hik
      obtain ⟨lk', hlk'⟩ := exists_succAbove_of_ne hkl.symm
      have hlk'_ne : lk' ≠ ik' := fun h => hil (by rw [← hlk', ← hik', h])
      have hk_term : ∑ τ : Equiv.Perm (Fin m),
          prob (w ∘ k.succAbove) τ * (ind (consPerm k τ) k i * ind (consPerm k τ) l i) =
            w l / (w i + w l) := by
        have hind : ∀ τ : Equiv.Perm (Fin m),
            ind (consPerm k τ) k i * ind (consPerm k τ) l i = ind τ lk' ik' := by
          intro τ
          rw [← hik', ← hlk']
          simp [ind, consPerm_symm_self, consPerm_symm_succAbove, Fin.succ_pos, Fin.succ_lt_succ_iff]
        simp_rw [hind]
        rw [sum_prob_ind (w ∘ k.succAbove) (fun x => hw (k.succAbove x)) hlk'_ne]
        simp [Function.comp_apply, hik', hlk']
      obtain ⟨il', hil'⟩ := exists_succAbove_of_ne hil
      obtain ⟨kl', hkl'⟩ := exists_succAbove_of_ne hkl
      have hkl'_ne : kl' ≠ il' := fun h => hik (by rw [← hkl', ← hil', h])
      have hl_term : ∑ τ : Equiv.Perm (Fin m),
          prob (w ∘ l.succAbove) τ * (ind (consPerm l τ) k i * ind (consPerm l τ) l i) =
            w k / (w i + w k) := by
        have hind : ∀ τ : Equiv.Perm (Fin m),
            ind (consPerm l τ) k i * ind (consPerm l τ) l i = ind τ kl' il' := by
          intro τ
          rw [← hil', ← hkl']
          simp [ind, consPerm_symm_self, consPerm_symm_succAbove, Fin.succ_pos, Fin.succ_lt_succ_iff]
        simp_rw [hind]
        rw [sum_prob_ind (w ∘ l.succAbove) (fun x => hw (l.succAbove x)) hkl'_ne]
        simp [Function.comp_apply, hil', hkl']
      simp_rw [hi0, zero_mul, mul_zero, Finset.sum_const_zero, mul_zero, zero_add]
      rw [hk_term, hl_term]
      dsimp only [C]
      field_simp
      ring
    have hcompl : ∑ a ∈ ({i, k, l} : Finset (Fin (m + 1)))ᶜ,
        (w a / ∑ x : Fin (m + 1), w x) *
          ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * (ind (consPerm a τ) k i * ind (consPerm a τ) l i) =
        ∑ a ∈ ({i, k, l} : Finset (Fin (m + 1)))ᶜ,
          (w a / ∑ x : Fin (m + 1), w x) * (C / (w i + w k + w l)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      obtain ⟨hai, hak, hal⟩ := ha
      obtain ⟨i', hi'⟩ := exists_succAbove_of_ne (Ne.symm hai)
      obtain ⟨k', hk'⟩ := exists_succAbove_of_ne (Ne.symm hak)
      obtain ⟨l', hl'⟩ := exists_succAbove_of_ne (Ne.symm hal)
      have hi'k' : i' ≠ k' := fun h => hik (by rw [← hi', ← hk', h])
      have hi'l' : i' ≠ l' := fun h => hil (by rw [← hi', ← hl', h])
      have hk'l' : k' ≠ l' := fun h => hkl (by rw [← hk', ← hl', h])
      have hind : ∀ τ : Equiv.Perm (Fin m),
          ind (consPerm a τ) k i * ind (consPerm a τ) l i = ind τ k' i' * ind τ l' i' := by
        intro τ
        rw [← hi', ← hk', ← hl']
        simp [ind, consPerm_symm_succAbove, Fin.succ_lt_succ_iff]
      simp_rw [hind]
      rw [sum_prob_ind_two_lt_one (w ∘ a.succAbove) (fun x => hw (a.succAbove x)) hi'k' hi'l' hk'l']
      simp only [Function.comp_apply, hi', hk', hl', C]
      ring
    rw [hS, hcompl]
    have hstep := sum_compl_step (S := ({i, k, l} : Finset (Fin (m + 1)))) (C := C) hW (by rw [hsumS]; exact hS_pos)
    rw [hsumS] at hstep
    rw [hstep]
    dsimp only [C]
    ring

lemma sum_prob_ind_two_pairs : ∀ {n : ℕ} (w : Fin n → ℝ), (∀ i, 0 < w i) →
    ∀ {i j k l : Fin n}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ∑ σ : Equiv.Perm (Fin n), prob w σ * (ind σ k i * ind σ l j) =
        w k * w l / (w i + w j + w k + w l) * (1 / (w i + w k) + 1 / (w j + w l))
  | 0, w, hw, i, j, k, l, _, _, _, _, _, _ => i.elim0
  | m + 1, w, hw, i, j, k, l, hij, hik, hil, hjk, hjl, hkl => by
    have hW : ∑ x : Fin (m + 1), w x ≠ 0 :=
      (Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty).ne'
    have hS_pos : w i + w j + w k + w l ≠ 0 := by linarith [hw i, hw j, hw k, hw l]
    have hik_pos : w i + w k ≠ 0 := by linarith [hw i, hw k]
    have hjl_pos : w j + w l ≠ 0 := by linarith [hw j, hw l]
    rw [sum_perm_succ]
    have hterm : ∀ a : Fin (m + 1),
        ∑ τ : Equiv.Perm (Fin m), prob w (consPerm a τ) * (ind (consPerm a τ) k i * ind (consPerm a τ) l j) =
          (w a / ∑ x : Fin (m + 1), w x) *
            ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * (ind (consPerm a τ) k i * ind (consPerm a τ) l j) := by
      intro a
      simp_rw [prob_consPerm, mul_assoc, ← Finset.mul_sum]
    simp_rw [hterm]
    rw [← Finset.sum_add_sum_compl ({i, j, k, l} : Finset (Fin (m + 1)))]
    have hi_notin : i ∉ ({j, k, l} : Finset (Fin (m + 1))) := by simp [hij, hik, hil]
    have hj_notin : j ∉ ({k, l} : Finset (Fin (m + 1))) := by simp [hjk, hjl]
    have hsumS : ∑ x ∈ ({i, j, k, l} : Finset (Fin (m + 1))), w x = w i + w j + w k + w l := by
      rw [Finset.sum_insert hi_notin, Finset.sum_insert hj_notin, Finset.sum_pair hkl]
      ring
    set C := w k * w l * (1 / (w i + w k) + 1 / (w j + w l))
    have hS : ∑ a ∈ ({i, j, k, l} : Finset (Fin (m + 1))),
        (w a / ∑ x : Fin (m + 1), w x) *
          ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * (ind (consPerm a τ) k i * ind (consPerm a τ) l j) =
        C / ∑ x : Fin (m + 1), w x := by
      rw [Finset.sum_insert hi_notin, Finset.sum_insert hj_notin, Finset.sum_pair hkl]
      have hi0 : ∀ τ : Equiv.Perm (Fin m), ind (consPerm i τ) k i = 0 := by
        intro τ; simp [ind, consPerm_symm_self]
      have hj0 : ∀ τ : Equiv.Perm (Fin m), ind (consPerm j τ) l j = 0 := by
        intro τ; simp [ind, consPerm_symm_self]
      obtain ⟨jk', hjk'⟩ := exists_succAbove_of_ne hjk
      obtain ⟨lk', hlk'⟩ := exists_succAbove_of_ne hkl.symm
      have hlk'_ne : lk' ≠ jk' := fun h => hjl (by rw [← hlk', ← hjk', h])
      have hk_term : ∑ τ : Equiv.Perm (Fin m),
          prob (w ∘ k.succAbove) τ * (ind (consPerm k τ) k i * ind (consPerm k τ) l j) =
            w l / (w j + w l) := by
        obtain ⟨ik', hik'⟩ := exists_succAbove_of_ne hik
        have hind : ∀ τ : Equiv.Perm (Fin m),
            ind (consPerm k τ) k i * ind (consPerm k τ) l j = ind τ lk' jk' := by
          intro τ
          rw [← hik', ← hjk', ← hlk']
          simp [ind, consPerm_symm_self, consPerm_symm_succAbove, Fin.succ_pos, Fin.succ_lt_succ_iff]
        simp_rw [hind]
        rw [sum_prob_ind (w ∘ k.succAbove) (fun x => hw (k.succAbove x)) hlk'_ne]
        simp [Function.comp_apply, hjk', hlk']
      obtain ⟨il', hil'⟩ := exists_succAbove_of_ne hil
      obtain ⟨kl', hkl'⟩ := exists_succAbove_of_ne hkl
      have hkl'_ne : kl' ≠ il' := fun h => hik (by rw [← hkl', ← hil', h])
      have hl_term : ∑ τ : Equiv.Perm (Fin m),
          prob (w ∘ l.succAbove) τ * (ind (consPerm l τ) k i * ind (consPerm l τ) l j) =
            w k / (w i + w k) := by
        obtain ⟨jl', hjl'⟩ := exists_succAbove_of_ne hjl
        have hind : ∀ τ : Equiv.Perm (Fin m),
            ind (consPerm l τ) k i * ind (consPerm l τ) l j = ind τ kl' il' := by
          intro τ
          rw [← hil', ← hjl', ← hkl']
          simp [ind, consPerm_symm_self, consPerm_symm_succAbove, Fin.succ_pos, Fin.succ_lt_succ_iff]
        simp_rw [hind]
        rw [sum_prob_ind (w ∘ l.succAbove) (fun x => hw (l.succAbove x)) hkl'_ne]
        simp [Function.comp_apply, hil', hkl']
      simp_rw [hi0, zero_mul, mul_zero, Finset.sum_const_zero, mul_zero, zero_add]
      simp_rw [hj0, mul_zero, Finset.sum_const_zero, mul_zero, zero_add]
      rw [hk_term, hl_term]
      dsimp only [C]
      field_simp
      ring
    have hcompl : ∑ a ∈ ({i, j, k, l} : Finset (Fin (m + 1)))ᶜ,
        (w a / ∑ x : Fin (m + 1), w x) *
          ∑ τ : Equiv.Perm (Fin m), prob (w ∘ a.succAbove) τ * (ind (consPerm a τ) k i * ind (consPerm a τ) l j) =
        ∑ a ∈ ({i, j, k, l} : Finset (Fin (m + 1)))ᶜ,
          (w a / ∑ x : Fin (m + 1), w x) * (C / (w i + w j + w k + w l)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      obtain ⟨hai, haj, hak, hal⟩ := ha
      obtain ⟨i', hi'⟩ := exists_succAbove_of_ne (Ne.symm hai)
      obtain ⟨j', hj'⟩ := exists_succAbove_of_ne (Ne.symm haj)
      obtain ⟨k', hk'⟩ := exists_succAbove_of_ne (Ne.symm hak)
      obtain ⟨l', hl'⟩ := exists_succAbove_of_ne (Ne.symm hal)
      have hi'j' : i' ≠ j' := fun h => hij (by rw [← hi', ← hj', h])
      have hi'k' : i' ≠ k' := fun h => hik (by rw [← hi', ← hk', h])
      have hi'l' : i' ≠ l' := fun h => hil (by rw [← hi', ← hl', h])
      have hj'k' : j' ≠ k' := fun h => hjk (by rw [← hj', ← hk', h])
      have hj'l' : j' ≠ l' := fun h => hjl (by rw [← hj', ← hl', h])
      have hk'l' : k' ≠ l' := fun h => hkl (by rw [← hk', ← hl', h])
      have hind : ∀ τ : Equiv.Perm (Fin m),
          ind (consPerm a τ) k i * ind (consPerm a τ) l j = ind τ k' i' * ind τ l' j' := by
        intro τ
        rw [← hi', ← hj', ← hk', ← hl']
        simp [ind, consPerm_symm_succAbove, Fin.succ_lt_succ_iff]
      simp_rw [hind]
      rw [sum_prob_ind_two_pairs (w ∘ a.succAbove) (fun x => hw (a.succAbove x))
        hi'j' hi'k' hi'l' hj'k' hj'l' hk'l']
      simp only [Function.comp_apply, hi', hj', hk', hl', C]
      ring
    rw [hS, hcompl]
    have hstep := sum_compl_step (S := ({i, j, k, l} : Finset (Fin (m + 1)))) (C := C) hW (by rw [hsumS]; exact hS_pos)
    rw [hsumS] at hstep
    rw [hstep]
    dsimp only [C]
    ring

lemma rank_eq_one_add_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (rank σ i : ℝ) = 1 + ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i := by
  have hcard : (({i}ᶜ : Finset (Fin n)).filter (fun k => σ.symm k < σ.symm i)).card =
      (σ.symm i : ℕ) := by
    rw [← Fin.card_Iio (σ.symm i)]
    refine Finset.card_bij (fun k _ => σ.symm k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton] at hk
      simpa [Finset.mem_Iio] using hk.2
    · intro k₁ _ k₂ _ h
      exact σ.symm.injective h
    · intro m hm
      rw [Finset.mem_Iio] at hm
      refine ⟨σ m, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, Equiv.symm_apply_apply]
      refine ⟨fun h => ?_, hm⟩
      rw [← h, Equiv.symm_apply_apply] at hm
      exact lt_irrefl _ hm
  have hsum : ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i =
      ((({i}ᶜ : Finset (Fin n)).filter (fun k => σ.symm k < σ.symm i)).card : ℝ) := by
    simp [ind, Finset.sum_boole]
  rw [hsum, hcard]
  simp [rank, add_comm]

lemma ind_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) (k i : Fin n) :
    ind σ k i * ind σ k i = ind σ k i := by
  unfold ind
  split_ifs <;> ring

lemma ind_antisymm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ind σ j i * ind σ i j = 0 := by
  unfold ind
  split_ifs with h1 h2
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · ring
  · ring
  · ring

lemma ind_three_identity {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j k : Fin n} (hij : i ≠ j) :
    ind σ j i * ind σ k j + ind σ k i * ind σ i j + ind σ k i * ind σ k j =
      2 * (ind σ k i * ind σ k j) := by
  unfold ind
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with h_ij | h_eq | h_ji
  · have h_n_ji : ¬ (σ.symm j < σ.symm i) := not_lt.mpr h_ij.le
    simp only [h_ij, h_n_ji, ↓reduceIte, zero_mul, mul_one, zero_add]
    by_cases hki : σ.symm k < σ.symm i
    · have hkj : σ.symm k < σ.symm j := lt_trans hki h_ij
      simp [hki, hkj]; ring
    · simp [hki]
  · exact absurd (σ.symm.injective h_eq) hij
  · have h_n_ij : ¬ (σ.symm i < σ.symm j) := not_lt.mpr h_ji.le
    simp only [h_ji, h_n_ij, ↓reduceIte, one_mul, mul_zero, add_zero]
    by_cases hkj : σ.symm k < σ.symm j
    · have hki : σ.symm k < σ.symm i := lt_trans hkj h_ji
      simp [hki, hkj]; ring
    · simp [hkj]

lemma rank_sq_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (rank σ i : ℝ) * (rank σ i : ℝ) =
      1 + 3 * ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i +
        ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, k}ᶜ : Finset (Fin n)),
          ind σ k i * ind σ l i := by
  rw [rank_eq_one_add_sum]
  set S1 := ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i
  have hprod : (1 + S1) * (1 + S1) = 1 + 2 * S1 + S1 * S1 := by ring
  rw [hprod]
  have hS1sq : S1 * S1 =
      ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i +
        ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, k}ᶜ : Finset (Fin n)),
          ind σ k i * ind σ l i := by
    dsimp only [S1]
    rw [Finset.sum_mul]
    have hsplit : ∀ k ∈ ({i}ᶜ : Finset (Fin n)),
        ind σ k i * ∑ l ∈ ({i}ᶜ : Finset (Fin n)), ind σ l i =
          ind σ k i + ∑ l ∈ ({i, k}ᶜ : Finset (Fin n)), ind σ k i * ind σ l i := by
      intro k hk
      rw [Finset.mul_sum]
      rw [← Finset.add_sum_erase ({i}ᶜ : Finset (Fin n)) (fun l => ind σ k i * ind σ l i) hk]
      rw [ind_sq]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert,
        not_or, ne_eq]
      tauto
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  rw [hS1sq]
  ring

lemma rank_mul_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (rank σ i : ℝ) * (rank σ j : ℝ) =
      1 + ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i +
        ∑ k ∈ ({j}ᶜ : Finset (Fin n)), ind σ k j +
        2 * ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ind σ k i * ind σ k j +
        ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, j, k}ᶜ : Finset (Fin n)),
          ind σ k i * ind σ l j := by
  rw [rank_eq_one_add_sum, rank_eq_one_add_sum]
  set Si := ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i
  set Sj := ∑ l ∈ ({j}ᶜ : Finset (Fin n)), ind σ l j
  have hprod : (1 + Si) * (1 + Sj) = 1 + Si + Sj + Si * Sj := by ring
  rw [hprod]
  have hj_mem : j ∈ ({i}ᶜ : Finset (Fin n)) := by simp [hij.symm]
  have hi_mem : i ∈ ({j}ᶜ : Finset (Fin n)) := by simp [hij]
  have hSi_erase : ({i}ᶜ : Finset (Fin n)).erase j = ({i, j}ᶜ : Finset (Fin n)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert,
      not_or, ne_eq]
    tauto
  have hSj_erase : ({j}ᶜ : Finset (Fin n)).erase i = ({i, j}ᶜ : Finset (Fin n)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert,
      not_or, ne_eq]
  have hSiSj : Si * Sj =
      2 * ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ind σ k i * ind σ k j +
        ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, j, k}ᶜ : Finset (Fin n)),
          ind σ k i * ind σ l j := by
    dsimp only [Si, Sj]
    rw [Finset.sum_mul]
    rw [← Finset.add_sum_erase ({i}ᶜ : Finset (Fin n)) _ hj_mem, hSi_erase]
    have hj_row : ind σ j i * ∑ l ∈ ({j}ᶜ : Finset (Fin n)), ind σ l j =
        ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ind σ j i * ind σ k j := by
      rw [Finset.mul_sum]
      rw [← Finset.add_sum_erase ({j}ᶜ : Finset (Fin n)) _ hi_mem, hSj_erase]
      rw [ind_antisymm_mul, zero_add]
    have hrest_row : ∀ k ∈ ({i, j}ᶜ : Finset (Fin n)),
        ind σ k i * ∑ l ∈ ({j}ᶜ : Finset (Fin n)), ind σ l j =
          ind σ k i * ind σ i j + ind σ k i * ind σ k j +
            ∑ l ∈ ({i, j, k}ᶜ : Finset (Fin n)), ind σ k i * ind σ l j := by
      intro k hk
      have hk_mem_ij : k ∈ ({i, j}ᶜ : Finset (Fin n)) := hk
      rw [Finset.mul_sum]
      rw [← Finset.add_sum_erase ({j}ᶜ : Finset (Fin n)) _ hi_mem, hSj_erase]
      rw [← Finset.add_sum_erase ({i, j}ᶜ : Finset (Fin n)) _ hk_mem_ij]
      have h_erase_k : (({i, j}ᶜ : Finset (Fin n)).erase k) = ({i, j, k}ᶜ : Finset (Fin n)) := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
          not_or, ne_eq]
        tauto
      rw [h_erase_k]
      ring
    rw [hj_row, Finset.sum_congr rfl hrest_row]
    simp_rw [Finset.sum_add_distrib]
    have hcombine : (∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ind σ j i * ind σ k j) +
        ((∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ind σ k i * ind σ i j) +
          ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ind σ k i * ind σ k j) =
        2 * ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ind σ k i * ind σ k j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ind_three_identity σ hij]
      ring
    linarith
  rw [hSiSj]
  ring

end MO318774Proof

open OMA.S_mo_318774 MO318774Proof

theorem OMA.solution : type_of% @OMA.S_mo_318774.main := by
  intro n w hw
  constructor
  · intro i
    have hexp : secondMoment w i i =
        1 + ∑ σ : Equiv.Perm (Fin n), prob w σ * (3 * ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i) +
          ∑ σ : Equiv.Perm (Fin n), prob w σ *
            ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, k}ᶜ : Finset (Fin n)),
              ind σ k i * ind σ l i := by
      unfold secondMoment
      simp_rw [rank_sq_eq, mul_add, Finset.sum_add_distrib, mul_one, sum_prob w hw]
    rw [hexp]
    have h1 : ∑ σ : Equiv.Perm (Fin n), prob w σ * (3 * ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i) =
        3 * ∑ k ∈ ({i}ᶜ : Finset (Fin n)), w k / (w i + w k) := by
      simp_rw [mul_left_comm (prob w _) 3, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_compl, Finset.mem_singleton] at hk
      exact sum_prob_ind w hw hk
    have h2 : ∑ σ : Equiv.Perm (Fin n), prob w σ *
          ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, k}ᶜ : Finset (Fin n)),
            ind σ k i * ind σ l i =
        ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, k}ᶜ : Finset (Fin n)),
          w k * w l / (w i + w k + w l) * (1 / (w i + w k) + 1 / (w i + w l)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
      exact sum_prob_ind_two_lt_one w hw (Ne.symm hk) (Ne.symm hl.1) (Ne.symm hl.2)
    rw [h1, h2]
  · intro i j hij
    have hexp : secondMoment w i j =
        1 + (∑ σ : Equiv.Perm (Fin n), prob w σ * ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i) +
          (∑ σ : Equiv.Perm (Fin n), prob w σ * ∑ k ∈ ({j}ᶜ : Finset (Fin n)), ind σ k j) +
          (∑ σ : Equiv.Perm (Fin n), prob w σ *
            (2 * ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ind σ k i * ind σ k j)) +
          (∑ σ : Equiv.Perm (Fin n), prob w σ *
            ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, j, k}ᶜ : Finset (Fin n)),
              ind σ k i * ind σ l j) := by
      unfold secondMoment
      simp_rw [rank_mul_eq _ hij, mul_add, Finset.sum_add_distrib, mul_one, sum_prob w hw]
    rw [hexp]
    have h1 : ∑ σ : Equiv.Perm (Fin n), prob w σ * ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ind σ k i =
        ∑ k ∈ ({i}ᶜ : Finset (Fin n)), w k / (w i + w k) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_compl, Finset.mem_singleton] at hk
      exact sum_prob_ind w hw hk
    have h2 : ∑ σ : Equiv.Perm (Fin n), prob w σ * ∑ k ∈ ({j}ᶜ : Finset (Fin n)), ind σ k j =
        ∑ k ∈ ({j}ᶜ : Finset (Fin n)), w k / (w j + w k) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_compl, Finset.mem_singleton] at hk
      exact sum_prob_ind w hw hk
    have h3 : ∑ σ : Equiv.Perm (Fin n), prob w σ *
          (2 * ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ind σ k i * ind σ k j) =
        2 * ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), w k / (w i + w j + w k) := by
      simp_rw [mul_left_comm (prob w _) 2, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact sum_prob_ind_first3 w hw hij (Ne.symm hk.1) (Ne.symm hk.2)
    have h4 : ∑ σ : Equiv.Perm (Fin n), prob w σ *
          ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, j, k}ᶜ : Finset (Fin n)),
            ind σ k i * ind σ l j =
        ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, j, k}ᶜ : Finset (Fin n)),
          w k * w l / (w i + w j + w k + w l) * (1 / (w i + w k) + 1 / (w j + w l)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
      exact sum_prob_ind_two_pairs w hw hij (Ne.symm hk.1) (Ne.symm hl.1)
        (Ne.symm hk.2) (Ne.symm hl.2.1) (Ne.symm hl.2.2)
    rw [h1, h2, h3, h4]
