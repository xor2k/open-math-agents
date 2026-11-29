import OMAStatements.S_mo_471913
import Mathlib

namespace OMA.P471913

open OMA.S_mo_471913 Equiv

abbrev G := Perm (Fin 3)

noncomputable abbrev o (g : G) : A 3 := MonoidAlgebra.of ℂ G g

def T0 : StdTableau 3 where
  pos := ![(0, 0), (0, 1), (1, 0)]
  inj := by decide
  lower := by
    rintro a b hba ⟨k, rfl⟩
    rw [Prod.le_def] at hba
    obtain ⟨b1, b2⟩ := b
    simp only at hba
    fin_cases k
    · refine ⟨0, ?_⟩; simp at hba ⊢; omega
    · simp at hba
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hba.2 with h | h
      · exact ⟨0, by simp; omega⟩
      · exact ⟨1, by simp; omega⟩
    · simp at hba
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hba.1 with h | h
      · exact ⟨0, by simp; omega⟩
      · exact ⟨2, by simp; omega⟩
  row_incr := by decide
  col_incr := by decide

theorem perm_eq_iff (σ τ : G) : σ = τ ↔ σ 0 = τ 0 ∧ σ 1 = τ 1 ∧ σ 2 = τ 2 := by
  rw [Equiv.ext_iff]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ k; fin_cases k <;> assumption

theorem forall3 (p : Fin 3 → Prop) : (∀ k, p k) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ k; fin_cases k <;> assumption

theorem distinct (σ : G) : σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 2 :=
  ⟨fun h => by simpa using σ.injective h, fun h => by simpa using σ.injective h,
    fun h => by simpa using σ.injective h⟩

open Classical in
theorem rowF : (Finset.univ.filter (· ∈ rowStab T0)) = ({1, swap 0 1} : Finset G) := by
  have H : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (((T0.pos a).1 = (T0.pos 0).1 ∧ (T0.pos b).1 = (T0.pos 1).1 ∧ (T0.pos c).1 = (T0.pos 2).1) ↔
        ((a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 0 ∧ c = 2))) := by
    simp only [T0]; decide
  ext σ
  obtain ⟨d1, d2, d3⟩ := distinct σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, rowStab, Set.mem_ofPred_eq, forall3, perm_eq_iff, H _ _ _ d1 d2 d3]
  simp [swap_apply_of_ne_of_ne]

open Classical in
theorem colF : (Finset.univ.filter (· ∈ colStab T0)) = ({1, swap 0 2} : Finset G) := by
  have H : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (((T0.pos a).2 = (T0.pos 0).2 ∧ (T0.pos b).2 = (T0.pos 1).2 ∧ (T0.pos c).2 = (T0.pos 2).2) ↔
        ((a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0))) := by
    simp only [T0]; decide
  ext σ
  obtain ⟨d1, d2, d3⟩ := distinct σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, colStab, Set.mem_ofPred_eq, forall3, perm_eq_iff, H _ _ _ d1 d2 d3]
  simp [swap_apply_of_ne_of_ne]

theorem x_eq : xT T0 = o 1 + o (swap 0 1) + o (swap 0 2) + o (swap 0 1 * swap 0 2) := by
  unfold xT plus
  rw [rowF, colF]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp only [o, mul_add, add_mul, ← map_mul, one_mul, mul_one]
  abel

noncomputable def aug : A 3 →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun _ => (1 : ℂ)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv (M := G) (S := ℂ) ℂ).toLinearMap

theorem aug_single (h : G) (a : ℂ) : aug (MonoidAlgebra.single h a) = a := by
  show Finsupp.linearCombination ℂ (fun _ => (1 : ℂ)) (Finsupp.single h a) = a
  simp

theorem aug_o (g : G) : aug (o g) = 1 := by
  rw [o, MonoidAlgebra.of_apply, aug_single]

theorem card_G : (Finset.univ : Finset G).card = 6 := by
  rw [Finset.card_univ, Fintype.card_perm]; rfl

noncomputable def s : A 3 := ∑ g : G, o g

theorem s_mul (z : A 3) : s * z = aug z • s := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [mul_add, hu, hv, map_add, add_smul]
  | single h a =>
    have e1 : s * MonoidAlgebra.single h a = ∑ g : G, MonoidAlgebra.single (g * h) a := by
      simp only [s, o, Finset.sum_mul, MonoidAlgebra.of_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [MonoidAlgebra.single_mul_single, one_mul]
    have e2 : ∑ g : G, (MonoidAlgebra.single (g * h) a : A 3) = ∑ g : G, MonoidAlgebra.single g a :=
      Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)
    rw [e1, e2]
    simp only [aug_single, s, o, Finset.smul_sum, MonoidAlgebra.of_apply,
      MonoidAlgebra.smul_single', mul_one]

theorem aug_s : aug s = 6 := by
  simp only [s, map_sum, aug_o, Finset.sum_const, card_G]; norm_num

noncomputable def e : A 3 := (6 : ℂ)⁻¹ • s

theorem e_idem : e * e = e := by
  unfold e
  rw [smul_mul_smul_comm, s_mul, aug_s, smul_smul]
  norm_num

noncomputable abbrev I := leftIdeal (xT T0)

theorem inv (u : A 3) : ∀ z ∈ I, LinearMap.mulLeft ℂ u z ∈ I := by
  intro z hz
  obtain ⟨a, rfl⟩ := hz
  exact ⟨u * a, by simp [mul_assoc]⟩

noncomputable def L (u : A 3) : I →ₗ[ℂ] I := (LinearMap.mulLeft ℂ u).restrict (inv u)

theorem charOf_eq (g : G) : charOf (xT T0) g = LinearMap.trace ℂ I (L (o g)) := rfl

theorem L_one : L 1 = LinearMap.id := by
  ext z; simp [L, LinearMap.restrict_apply]

theorem L_s : L s = ∑ g : G, L (o g) := by
  ext z
  simp [L, LinearMap.restrict_apply, s, Finset.sum_mul, Submodule.coe_sum]

theorem L_e : L e = (6 : ℂ)⁻¹ • L s := by
  ext z
  simp [L, LinearMap.restrict_apply, e]

theorem L_idem : IsIdempotentElem (L e) := by
  unfold IsIdempotentElem
  ext z
  simp only [L, Module.End.mul_apply, LinearMap.restrict_apply, LinearMap.mulLeft_apply,
    ← mul_assoc, e_idem]

theorem rank_le : Module.finrank ℂ (LinearMap.range (L e)) ≤ 1 := by
  have h1 : Module.finrank ℂ (LinearMap.range (L e)) =
      Module.finrank ℂ (LinearMap.range (I.subtype ∘ₗ L e)) := by
    rw [LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ I.injective_subtype _).finrank_eq
  have h2 : LinearMap.range (I.subtype ∘ₗ L e) ≤
      LinearMap.range (LinearMap.toSpanSingleton ℂ (A 3) e) := by
    rintro w ⟨z, rfl⟩
    refine ⟨aug z, ?_⟩
    simp only [LinearMap.toSpanSingleton_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      L, LinearMap.restrict_apply, LinearMap.mulLeft_apply, e, smul_mul_assoc, s_mul]
    rw [smul_smul, smul_smul, mul_comm]
  rw [h1]
  calc _ ≤ Module.finrank ℂ (LinearMap.range (LinearMap.toSpanSingleton ℂ (A 3) e)) :=
        Submodule.finrank_mono h2
    _ ≤ Module.finrank ℂ ℂ := LinearMap.finrank_range_le _
    _ = 1 := Module.finrank_self ℂ

theorem conj4 (g : G) : o g * xT T0 * o g⁻¹ =
    o (g * g⁻¹) + o (g * swap 0 1 * g⁻¹) + o (g * swap 0 2 * g⁻¹) +
      o (g * (swap 0 1 * swap 0 2) * g⁻¹) := by
  rw [x_eq]; simp only [o, mul_add, add_mul, ← map_mul, mul_one]

theorem P_eq : P (xT T0) = (6 : ℂ)⁻¹ • ∑ g : G, o g * xT T0 * o g⁻¹ := by
  unfold P; norm_num [Nat.factorial]

theorem P_one : (P (xT T0)).coeff 1 = 1 := by
  rw [P_eq]
  simp only [conj4]
  simp only [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, o, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, mul_inv_cancel]
  have : ∀ g : G, ∀ t : G, t ≠ 1 → (if g * t * g⁻¹ = 1 then (1 : ℂ) else 0) = 0 := by
    intro g t ht
    rw [if_neg]
    intro h; apply ht
    have := congrArg (fun y => g⁻¹ * y * g) h
    simpa [mul_assoc] using this
  rw [Finset.sum_congr rfl fun g _ => by
    rw [this g _ (by decide), this g _ (by decide), this g _ (by decide)]]
  simp [Fintype.card_perm, Nat.factorial]

theorem aug_P : aug (P (xT T0)) = 4 := by
  rw [P_eq]
  simp only [map_smul, map_sum, conj4, map_add, aug_o, Finset.sum_const, card_G]
  norm_num

theorem charElt_apply (c : ℂ) (h : G) :
    (c • charElt (xT T0)).coeff h = c * charOf (xT T0) h := by
  simp [charElt, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem aug_char (c : ℂ) : aug (c • charElt (xT T0)) = c * ∑ g : G, charOf (xT T0) g := by
  simp [charElt, map_sum, aug_single, Finset.mul_sum]

end OMA.P471913

open OMA.P471913 OMA.S_mo_471913 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471913.main) := by
  intro hmain
  obtain ⟨c, hc⟩ := hmain 3 T0
  set d := Module.finrank ℂ I
  set r := Module.finrank ℂ (LinearMap.range (L e))
  have hd : c * d = 1 := by
    have h1 := congrArg (fun y : A 3 => y.coeff 1) hc
    simp only [P_one, charElt_apply, charOf_eq] at h1
    rw [show o 1 = 1 from map_one _, L_one, LinearMap.trace_id] at h1
    exact h1.symm
  haveI : Module.Free ℂ (LinearMap.range (L e)) :=
    Module.Free.of_divisionRing ℂ (LinearMap.range (L e))
  haveI : Module.Free ℂ (LinearMap.ker (L e)) :=
    Module.Free.of_divisionRing ℂ (LinearMap.ker (L e))
  have hr : LinearMap.trace ℂ I (L e) = r :=
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr L_idem).trace
  have hsum : ∑ g : G, charOf (xT T0) g = 6 * r := by
    simp only [charOf_eq, ← map_sum, ← L_s]
    rw [← hr, L_e, map_smul, smul_eq_mul]; ring
  have h4 : c * (6 * r) = 4 := by
    have h2 := congrArg aug hc
    rw [aug_P, aug_char, hsum] at h2
    exact h2.symm
  have key : ((3 * r : ℕ) : ℂ) = ((2 * d : ℕ) : ℂ) := by
    have hc0 : c ≠ 0 := by rintro rfl; simp at hd
    push_cast
    apply mul_left_cancel₀ hc0
    linear_combination (1 / 2 : ℂ) * h4 - 2 * hd
  have key' : 3 * r = 2 * d := by exact_mod_cast key
  have hr1 : r ≤ 1 := rank_le
  have hd0 : d ≠ 0 := by rintro h; simp [h] at hd
  omega
