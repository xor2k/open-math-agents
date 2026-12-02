import OMAStatements.S_mo_514883

/-!
For the phenomenon described by HJRW in MathOverflow 514883, take the rank-three
free group on `a, b, c` and the automorphism fixing `a, b` and sending `c` to
`[a,b] c`. Take `N` to be the intersection of the kernels of all homomorphisms
to the cyclic group of order two. The map to the infinite dihedral group
sending `a, b, c` to `r, s, 1` sends `N` into the rotation subgroup and
sends the `m`-th iterate of `c²` to `r^(4m)`.
-/

namespace MO514883

open Function
open scoped commutatorElement

private abbrev F := FreeGroup (Fin 3)

private abbrev gen (i : Fin 3) : F := FreeGroup.of i

private def word : F := ⁅gen 0, gen 1⁆

private def twist (w : F) : F →* F :=
  FreeGroup.lift fun i => if i = 2 then w * gen i else gen i

private lemma twist_word (w : F) : twist w word = word := by
  rw [word, map_commutatorElement]
  simp [twist]

private lemma twist_comp (u v : F) :
    (twist u).comp (twist v) = twist (twist u v * u) := by
  apply FreeGroup.ext_hom
  intro i
  by_cases hi : i = 2 <;> simp [twist, hi, mul_assoc]

private lemma twist_one : twist 1 = MonoidHom.id F := by
  apply FreeGroup.ext_hom
  intro i
  simp [twist]

private def φ : F ≃* F where
  toFun := twist word
  invFun := twist word⁻¹
  left_inv x := by
    change ((twist word⁻¹).comp (twist word)) x = x
    rw [twist_comp, twist_word, mul_inv_cancel, twist_one, MonoidHom.id_apply]
  right_inv x := by
    change ((twist word).comp (twist word⁻¹)) x = x
    rw [twist_comp, map_inv, twist_word, inv_mul_cancel, twist_one, MonoidHom.id_apply]
  map_mul' := (twist word).map_mul

private lemma φ_word : φ word = word := twist_word word

private lemma φ_third : φ (gen 2) = word * gen 2 := by
  change twist word (gen 2) = word * gen 2
  simp [twist]

private lemma φ_abelianization : Abelianization.map φ.toMonoidHom = MonoidHom.id _ := by
  have hw : Abelianization.of word = 1 := by
    rw [word, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  apply Abelianization.hom_ext
  apply FreeGroup.ext_hom
  intro i
  change Abelianization.of (twist word (gen i)) = Abelianization.of (gen i)
  by_cases hi : i = 2 <;> simp [twist, hi, hw]

private lemma iterate_third (m : ℕ) : (⇑φ)^[m] (gen 2) = word ^ m * gen 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', ih, map_mul, map_pow, φ_word, φ_third, pow_succ, mul_assoc]

private abbrev C₂ := Multiplicative (ZMod 2)

private def N : Subgroup F := ⨅ χ : F →* C₂, χ.ker

private lemma mem_N (x : F) : x ∈ N ↔ ∀ χ : F →* C₂, χ x = 1 := by
  simp only [N, Subgroup.mem_iInf, MonoidHom.mem_ker]

private lemma N_characteristic : N.Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  exact (mem_N (e x)).mpr fun χ => (mem_N x).mp hx (χ.comp e.toMonoidHom)

private lemma N_finiteIndex : N.FiniteIndex := by
  let : Finite (F →* C₂) := Finite.of_equiv (Fin 3 → C₂) FreeGroup.lift
  exact Subgroup.finiteIndex_iInf fun _ => inferInstance

private lemma C₂_sq (z : C₂) : z ^ 2 = 1 := by
  rw [pow_two]
  change z.toAdd + z.toAdd = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private lemma square_mem_N (x : F) : x ^ 2 ∈ N :=
  (mem_N _).mpr fun χ => by rw [map_pow, C₂_sq]

private def ψ : N →* N :=
  (φ.toMonoidHom.comp N.subtype).codRestrict N
    (fun x => Subgroup.characteristic_iff_le_comap.mp N_characteristic φ x.property)

open DihedralGroup

private def reflectionParity : DihedralGroup 0 →* C₂ where
  toFun
    | .r _ => 1
    | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (a | a) (b | b) <;> try rfl
    change (1 : C₂) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1
    rw [← pow_two, C₂_sq]

private lemma is_rotation {x : DihedralGroup 0} (hx : x ∈ reflectionParity.ker) :
    ∃ a : ZMod 0, x = r a := by
  cases x with
  | r a => exact ⟨a, rfl⟩
  | sr a =>
    have h : (1 : ZMod 2) = 0 := MonoidHom.mem_ker.mp hx
    exact (one_ne_zero h).elim

private instance : CommGroup reflectionParity.ker :=
  { (inferInstance : Group reflectionParity.ker) with
    mul_comm := by
      intro x y
      obtain ⟨a, ha⟩ := is_rotation x.property
      obtain ⟨b, hb⟩ := is_rotation y.property
      apply Subtype.ext
      change (x : DihedralGroup 0) * (y : DihedralGroup 0) =
        (y : DihedralGroup 0) * (x : DihedralGroup 0)
      simp [ha, hb, add_comm] }

private def ρ : F →* DihedralGroup 0 :=
  FreeGroup.lift ![r 1, sr 0, 1]

private def ρN : N →* reflectionParity.ker :=
  (ρ.comp N.subtype).codRestrict reflectionParity.ker
    (fun x => MonoidHom.mem_ker.mpr ((mem_N x).mp x.property (reflectionParity.comp ρ)))

private lemma ρ_word : ρ word = (r (1 : ZMod 0)) ^ 2 := by
  rw [word, map_commutatorElement]
  norm_num [ρ, commutatorElement_def]

private lemma ρ_third : ρ (gen 2) = 1 := by simp [ρ]

private lemma ρ_iterate_square (m : ℕ) :
    ρ ((⇑φ)^[m] (gen 2 ^ 2)) = (r (1 : ZMod 0)) ^ (2 * m * 2) := by
  rw [iterate_map_pow φ, iterate_third, map_pow, map_mul, map_pow, ρ_word, ρ_third,
    mul_one, ← pow_mul, ← pow_mul, Nat.mul_assoc]

end MO514883

open MO514883 Function in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514883.main) := by
  intro h
  obtain ⟨m, hm, he⟩ :=
    h 3 φ N N_characteristic N_finiteIndex ψ (fun _ => rfl) 1 Nat.one_pos
      (by rw [iterate_one, φ_abelianization]; rfl)
  let x : N := ⟨gen 2 ^ 2, square_mem_N _⟩
  have ab_semiconj :
      Semiconj (Abelianization.of : N → Abelianization N) (⇑ψ)
        (⇑(Abelianization.map ψ)) :=
    fun y => (Abelianization.map_of ψ y).symm
  have hab : Abelianization.of ((⇑ψ)^[m] x) = Abelianization.of x :=
    (ab_semiconj.iterate_right m x).trans (congrFun he _)
  have hρ : ρ (((⇑ψ)^[m] x : N) : F) = ρ (x : F) := by
    have hker := congrArg (Abelianization.lift ρN) hab
    simp only [Abelianization.lift_apply_of] at hker
    exact congrArg Subtype.val hker
  have restriction : Semiconj (Subtype.val : N → F) (⇑ψ) (⇑φ) := fun _ => rfl
  rw [restriction.iterate_right m x] at hρ
  change ρ ((⇑φ)^[m] (gen 2 ^ 2)) = ρ (gen 2 ^ 2) at hρ
  rw [ρ_iterate_square, map_pow, ρ_third, one_pow] at hρ
  have hdvd := orderOf_dvd_of_pow_eq_one hρ
  rw [DihedralGroup.orderOf_r_one, zero_dvd_iff] at hdvd
  omega
