import OMAStatements.S_mo_80969

open OMA.S_mo_80969
open DihedralGroup QuaternionGroup

/-!
Dokchitser's example uses the vertex action of the square, equivalently the
coset action on a noncentral reflection subgroup of order two.
https://mathoverflow.net/questions/80969#comment207627_80969
-/

private def squareAction : D →* Equiv.Perm (ZMod 4) where
  toFun
    | r i => Equiv.addLeft i
    | sr i => (Equiv.addLeft i).trans (Equiv.neg (ZMod 4))
  map_one' := by
    ext j
    change (0 : ZMod 4) + j = j
    exact zero_add _
  map_mul' := by
    rintro (i | i) (j | j) <;> ext k
    · change (i + j) + k = i + (j + k)
      exact add_assoc _ _ _
    · change -((j - i) + k) = i + -(j + k)
      ring
    · change -((i + j) + k) = -(i + (j + k))
      rw [add_assoc]
    · change (j - i) + k = -(i + -(j + k))
      ring

private theorem reflection_isPermChar : permChar D reflectionChar := by
  refine ⟨4, squareAction, ?_⟩
  rintro (i | i) <;> fin_cases i <;> decide

private theorem quaternion_not_isPermChar : ¬ permChar Q quaternionChar := by
  rintro ⟨d, ρ, hρ⟩
  have hx : fixedCount (ρ (xa 0)) = 2 := hρ (xa 0)
  have hz : fixedCount (ρ (a 2)) = 0 := hρ (a 2)
  unfold fixedCount at hx hz
  have hpos : 0 < (Finset.univ.filter fun j => ρ (xa 0) j = j).card := by rw [hx]; decide
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  have hfix : ρ (xa 0) j = j := (Finset.mem_filter.mp hj).2
  have hsq : (xa 0 : Q) * xa 0 = a 2 := by decide
  have hjz : ρ (a 2) j = j := by
    rw [← hsq, map_mul, Equiv.Perm.mul_apply, hfix, hfix]
  have hmem : j ∈ Finset.univ.filter (fun k => ρ (a 2) k = k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩
  rw [Finset.card_eq_zero.mp hz] at hmem
  exact Finset.notMem_empty j hmem

section Representations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/- On the two eigenspaces of the half-turn `z`, `twist z` acts by 1 and `I`.
   Its square is `z`, and its inverse is `twist z * z`. -/
private noncomputable def twist (z : Module.End ℂ V) : Module.End ℂ V :=
  ((1 + Complex.I) / 2) • 1 + ((1 - Complex.I) / 2) • z

private lemma twist_comm {z x : Module.End ℂ V} (h : Commute z x) : Commute (twist z) x := by
  simp only [twist, Commute, SemiconjBy, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, h.eq]

private lemma twist_sq {z : Module.End ℂ V} (hz : z * z = 1) : twist z * twist z = z := by
  let α : ℂ := (1 + Complex.I) / 2
  let β : ℂ := (1 - Complex.I) / 2
  have h₀ : α * α + β * β = 0 := by
    dsimp [α, β]
    linear_combination Complex.I_mul_I / 2
  have h₁ : α * β + β * α = 1 := by
    dsimp [α, β]
    linear_combination -Complex.I_mul_I / 2
  calc
    twist z * twist z = (α * α + β * β) • (1 : Module.End ℂ V) + (α * β + β * α) • z := by
      change (α • 1 + β • z) * (α • 1 + β • z) = _
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hz,
        smul_add, smul_smul, add_smul]
      abel
    _ = z := by simp [h₀, h₁]

private lemma twist_mul_inv {z : Module.End ℂ V} (hz : z * z = 1) :
    twist z * (twist z * z) = 1 := by
  rw [← mul_assoc, twist_sq hz, hz]

private lemma twist_inv_mul {z : Module.End ℂ V} (hz : z * z = 1) :
    (twist z * z) * twist z = 1 := by
  rw [mul_assoc, (twist_comm (Commute.refl z)).symm.eq, twist_mul_inv hz]

private lemma twist_inv_sq {z : Module.End ℂ V} (hz : z * z = 1) :
    (twist z * z) * (twist z * z) = z := by
  rw [← mul_assoc, twist_inv_mul hz, one_mul]

private lemma two_add_two : (2 : ZMod 4) + 2 = 0 := by decide

private lemma sub_two (i : ZMod 4) : i - 2 = i + 2 := by
  rw [sub_eq_add_neg, show -(2 : ZMod 4) = 2 by decide]

private lemma dihedral_halfTurn_sq (ρ : Representation ℂ D V) : ρ (r 2) * ρ (r 2) = 1 := by
  rw [← map_mul, r_mul_r, two_add_two, r_zero, map_one]

private lemma quaternion_halfTurn_sq (ρ : Representation ℂ Q V) : ρ (a 2) * ρ (a 2) = 1 := by
  rw [← map_mul, a_mul_a, two_add_two, a_zero, map_one]

private lemma dihedral_halfTurn_comm (ρ : Representation ℂ D V) (g : D) :
    Commute (ρ (r 2)) (ρ g) :=
  (show Commute (r 2 : D) g by
    cases g <;> simp [Commute, SemiconjBy, sub_two, add_comm]).map ρ

private lemma quaternion_halfTurn_comm (ρ : Representation ℂ Q V) (g : Q) :
    Commute (ρ (a 2)) (ρ g) :=
  (show Commute (a 2 : Q) g by
    cases g <;> simp [Commute, SemiconjBy, sub_two, add_comm]).map ρ

private noncomputable def toQuaternion (ρ : Representation ℂ D V) : Representation ℂ Q V where
  toFun
    | a i => ρ (r i)
    | xa i => twist (ρ (r 2)) * ρ (sr i)
  map_one' := ρ.map_one
  map_mul' := by
    let t := twist (ρ (r 2))
    have hc (g : D) : Commute (ρ g) t := (twist_comm (dihedral_halfTurn_comm ρ g)).symm
    rintro (i | i) (j | j)
    · exact ρ.map_mul (r i) (r j)
    · change t * ρ (sr (j - i)) = ρ (r i) * (t * ρ (sr j))
      rw [← mul_assoc, (hc (r i)).eq, mul_assoc, ← map_mul, r_mul_sr]
    · change t * ρ (sr (i + j)) = (t * ρ (sr i)) * ρ (r j)
      rw [mul_assoc, ← map_mul, sr_mul_r]
    · change ρ (r (2 + j - i)) = (t * ρ (sr i)) * (t * ρ (sr j))
      rw [(hc (sr i)).mul_mul_mul_comm, twist_sq (dihedral_halfTurn_sq ρ),
        ← map_mul, sr_mul_sr, ← map_mul, r_mul_r, add_sub_assoc]

private noncomputable def toDihedral (ρ : Representation ℂ Q V) : Representation ℂ D V where
  toFun
    | r i => ρ (a i)
    | sr i => (twist (ρ (a 2)) * ρ (a 2)) * ρ (xa i)
  map_one' := ρ.map_one
  map_mul' := by
    let t := twist (ρ (a 2)) * ρ (a 2)
    have hc (g : Q) : Commute (ρ g) t :=
      ((twist_comm (quaternion_halfTurn_comm ρ g)).mul_left (quaternion_halfTurn_comm ρ g)).symm
    rintro (i | i) (j | j)
    · exact ρ.map_mul (a i) (a j)
    · change t * ρ (xa (j - i)) = ρ (a i) * (t * ρ (xa j))
      rw [← mul_assoc (ρ (a i)) t, (hc (a i)).eq, mul_assoc t, ← ρ.map_mul (a i) (xa j),
        a_mul_xa]
    · change t * ρ (xa (i + j)) = (t * ρ (xa i)) * ρ (a j)
      rw [mul_assoc t, ← ρ.map_mul (xa i) (a j), xa_mul_a]
    · change ρ (a (j - i)) = (t * ρ (xa i)) * (t * ρ (xa j))
      have h : (2 : ZMod 4) + (2 + j - i) = j - i := by
        rw [← add_sub_assoc, ← add_assoc, two_add_two, zero_add]
      rw [(hc (xa i)).mul_mul_mul_comm, twist_inv_sq (quaternion_halfTurn_sq ρ),
        ← map_mul, xa_mul_xa, ← map_mul, a_mul_a]
      change ρ (a (j - i)) = ρ (a ((2 : ZMod 4) + (2 + j - i)))
      rw [h]

private noncomputable def representationEquiv : Representation ℂ D V ≃ Representation ℂ Q V where
  toFun := toQuaternion
  invFun := toDihedral
  left_inv ρ := by
    apply MonoidHom.ext
    rintro (i | i)
    · rfl
    · change (twist (ρ (r 2)) * ρ (r 2)) * (twist (ρ (r 2)) * ρ (sr i)) = ρ (sr i)
      rw [← mul_assoc, twist_inv_mul (dihedral_halfTurn_sq ρ), one_mul]
  right_inv ρ := by
    apply MonoidHom.ext
    rintro (i | i)
    · rfl
    · change twist (ρ (a 2)) * ((twist (ρ (a 2)) * ρ (a 2)) * ρ (xa i)) = ρ (xa i)
      rw [← mul_assoc, twist_mul_inv (quaternion_halfTurn_sq ρ), one_mul]

private lemma character_toQuaternion [FiniteDimensional ℂ V]
    (ρ : Representation ℂ D V) (g : D) :
    (toQuaternion ρ).character (elementEquiv g) = ρ.character g := by
  cases g with
  | r i => rfl
  | sr i =>
    have hconj : (r 1 : D) * sr i * (r 1)⁻¹ = r 2 * sr i := by
      simp only [r_mul_sr, inv_r, sr_mul_r]
      congr 1
      ring
    have hchar : ρ.character (r 2 * sr i) = ρ.character (sr i) := by
      rw [← hconj, Representation.char_conj]
    change LinearMap.trace ℂ V (twist (ρ (r 2)) * ρ (sr i)) = ρ.character (sr i)
    simp only [twist, add_mul, smul_mul_assoc, one_mul, ← ρ.map_mul (r 2) (sr i), map_add,
      LinearMap.map_smul, smul_eq_mul]
    change ((1 + Complex.I) / 2) * ρ.character (sr i) +
      ((1 - Complex.I) / 2) * ρ.character (r 2 * sr i) = ρ.character (sr i)
    rw [hchar, ← add_mul, show (1 + Complex.I) / 2 + (1 - Complex.I) / 2 = 1 by ring,
      one_mul]

private lemma twist_mem {U : Submodule ℂ V} {z : Module.End ℂ V} {v : V}
    (hv : v ∈ U) (hz : z v ∈ U) : twist z v ∈ U :=
  U.add_mem (U.smul_mem _ hv) (U.smul_mem _ hz)

/- The twist and its inverse are formed from the half-turn and scalars, so they
   preserve exactly the same invariant subspaces. -/
private noncomputable def subrepresentationEquiv (ρ : Representation ℂ D V) :
    Subrepresentation ρ ≃o Subrepresentation (toQuaternion ρ) where
  toFun S := ⟨S.toSubmodule, by
    rintro (i | i) v hv
    · exact S.apply_mem_toSubmodule (r i) hv
    · have h := S.apply_mem_toSubmodule (sr i) hv
      exact twist_mem h (S.apply_mem_toSubmodule (r 2) h)⟩
  invFun S := ⟨S.toSubmodule, by
    intro g v hv
    have h : toDihedral (toQuaternion ρ) g v = ρ g v :=
      congrArg (fun σ : Representation ℂ D V => σ g v) (representationEquiv.left_inv ρ)
    rw [← h]
    cases g with
    | r i => exact S.apply_mem_toSubmodule (a i) hv
    | sr i =>
      have hx := S.apply_mem_toSubmodule (xa i) hv
      have hz := S.apply_mem_toSubmodule (a 2) hx
      exact twist_mem hz (S.apply_mem_toSubmodule (a 2) hz)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Representations

theorem OMA.solution : type_of% @OMA.S_mo_80969.main := by
  refine ⟨?_, ?_, reflection_isPermChar, quaternion_not_isPermChar⟩
  · intro d
    exact ⟨representationEquiv, character_toQuaternion,
      fun ρ => (subrepresentationEquiv ρ).isSimpleOrder_iff.symm⟩
  · rintro (i | i) <;> rfl
