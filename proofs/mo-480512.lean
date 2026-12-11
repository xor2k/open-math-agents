import OMAStatements.S_mo_480512
import Mathlib

open OMA.S_mo_480512

namespace Mo480512

private abbrev rot2 : DihedralGroup 4 := DihedralGroup.r 2

private theorem commutator_eq :
    rot2 = DihedralGroup.r 1 * DihedralGroup.sr 0 *
      (DihedralGroup.r (1 : ZMod 4))⁻¹ * (DihedralGroup.sr (0 : ZMod 4))⁻¹ := by
  decide

private theorem center_eq (g : DihedralGroup 4) :
    g ∈ Subgroup.center (DihedralGroup 4) ↔ g = 1 ∨ g = rot2 := by
  simp only [Subgroup.mem_center_iff]
  revert g
  decide

private theorem rep_rot2 : stdRepD4 rot2 = -1 := by
  have hv : (2 : ZMod 4).val = 2 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rot2, stdRepD4, hv]

private theorem faithful : Function.Injective stdRepD4 := by
  let raw : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
    | .r i => match i.val with
      | 0 => Matrix.of ![![1, 0], ![0, 1]]
      | 1 => Matrix.of ![![0, -1], ![1, 0]]
      | 2 => Matrix.of ![![-1, 0], ![0, -1]]
      | _ => Matrix.of ![![0, 1], ![-1, 0]]
    | .sr i => match i.val with
      | 0 => Matrix.of ![![1, 0], ![0, -1]]
      | 1 => Matrix.of ![![0, -1], ![-1, 0]]
      | 2 => Matrix.of ![![-1, 0], ![0, 1]]
      | _ => Matrix.of ![![0, 1], ![1, 0]]
  have hinj : ∀ a b, raw a = raw b → a = b := by decide
  intro a b h
  change (raw a).map (Int.castRingHom ℂ) = (raw b).map (Int.castRingHom ℂ) at h
  apply hinj a b
  ext i j
  apply Int.cast_injective (α := ℂ)
  exact congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m i j) h

private theorem no_common_eigenvector (v : Fin 2 → ℂ)
    (hr : ∃ c : ℂ, Matrix.mulVec (stdRepD4 (DihedralGroup.r 1)) v = c • v)
    (hs : ∃ c : ℂ, Matrix.mulVec (stdRepD4 (DihedralGroup.sr 0)) v = c • v) :
    v = 0 := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hs
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have ha0 : -v 1 = a * v 0 := by
    simpa [stdRepD4, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 0
  have hb0 : v 0 = b * v 0 := by
    simpa [stdRepD4, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hb 0
  have hb1 : -v 1 = b * v 1 := by
    simpa [stdRepD4, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hb 1
  by_cases hv : v 0 = 0
  · have hy : v 1 = 0 := by simpa [hv] using ha0
    funext i
    fin_cases i <;> assumption
  · have hb' : b = 1 := by
      apply mul_right_cancel₀ hv
      simpa using hb0.symm
    rw [hb', one_mul] at hb1
    have hy : v 1 = 0 := by linear_combination (-1 / 2 : ℂ) * hb1
    have ha1 : v 0 = a * v 1 := by
      simpa [stdRepD4, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 1
    exact (hv (by simpa [hy] using ha1)).elim

private theorem twist_rot2 (z : ℂˣ) :
    (z : ℂ) • stdRepD4 rot2 = 1 ↔ z = -1 := by
  rw [rep_rot2]
  constructor
  · intro h
    apply Units.ext
    have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) h
    have hz : -(z : ℂ) = 1 := by simpa [Matrix.smul_apply] using hh
    exact neg_eq_iff_eq_neg.mp hz
  · rintro rfl
    simp

private abbrev diagonal : compositumGal := ⟨(rot2, unit9), by
  change piG rot2 = piH' unit9
  decide⟩

private theorem diagonal_mem : diagonal ∈ ramSubgroup3 := Or.inr rfl

private theorem ram_center : ramSubgroup3 ≤ Subgroup.center compositumGal := by
  intro p hp
  rcases hp with hp | hp
  · have hp' : p = 1 := Subtype.ext hp
    simp [hp']
  · apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    apply Prod.ext
    · change g.1.1 * p.1.1 = p.1.1 * g.1.1
      rw [show p.1.1 = rot2 from congrArg Prod.fst hp]
      exact Subgroup.mem_center_iff.mp ((center_eq rot2).mpr (Or.inr rfl)) g.1.1
    · exact mul_comm _ _

private theorem ram_unique (K : Subgroup compositumGal)
    (hK : ∃ a : compositumGal, a ≠ 1 ∧ ∀ p : compositumGal, p ∈ K ↔ p = 1 ∨ p = a)
    (hG : ∃ p ∈ K, p.1.1 = rot2) (hH : ∃ p ∈ K, p.1.2 = unit9) :
    K = ramSubgroup3 := by
  obtain ⟨a, _, ha⟩ := hK
  obtain ⟨p, hp, hpG⟩ := hG
  obtain ⟨q, hq, hqH⟩ := hH
  have hp1 : p ≠ 1 := by
    intro h
    subst p
    exact (by decide : (1 : DihedralGroup 4) ≠ rot2) hpG
  have hq1 : q ≠ 1 := by
    intro h
    subst q
    exact (by decide : (1 : (ZMod 16)ˣ) ≠ unit9) hqH
  have hpa := ((ha p).mp hp).resolve_left hp1
  have hqa := ((ha q).mp hq).resolve_left hq1
  have had : a = diagonal := by
    apply Subtype.ext
    exact Prod.ext (hpa ▸ hpG) (hqa ▸ hqH)
  ext x
  rw [ha, had]
  exact ⟨fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val),
    fun h => h.imp Subtype.ext Subtype.ext⟩

private def exponent (u : (ZMod 16)ˣ) : ℕ :=
  match (u : ZMod 16).val with
  | 5 | 11 => 1
  | 7 | 9 => 2
  | 3 | 13 => 3
  | _ => 0

private noncomputable def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private theorem iUnit_four : iUnit ^ 4 = 1 := by
  apply Units.ext
  change Complex.I ^ 4 = 1
  simp [pow_succ]

private noncomputable def cyclotomicChar : (ZMod 16)ˣ →* ℂˣ where
  toFun u := iUnit ^ exponent u
  map_one' := pow_zero _
  map_mul' u v := by
    have h : ∀ u v, exponent (u * v) = (exponent u + exponent v) % 4 := by decide
    rw [h, ← pow_eq_pow_mod _ iUnit_four, pow_add]

private theorem unit5_sq : unit5 ^ 2 = unit9 := by decide

private theorem char_unit9_sq (χ : (ZMod 16)ˣ →* ℂˣ) :
    (χ unit9 : ℂ) ^ 2 = 1 := by
  have h : unit9 ^ 2 = 1 := by decide
  simpa using congrArg (fun u => (χ u : ℂ)) h

private theorem char_sign (χ : (ZMod 16)ˣ →* ℂˣ) :
    χ unit9 ≠ 1 ↔ χ unit9 = -1 := by
  constructor
  · intro h
    rcases sq_eq_one_iff.mp (char_unit9_sq χ) with he | he
    · exact (h (Units.ext he)).elim
    · exact Units.ext he
  · intro h he
    have hh := congrArg (fun u : ℂˣ => (u : ℂ)) (h.symm.trans he)
    norm_num at hh

private theorem char_i (χ : (ZMod 16)ˣ →* ℂˣ) :
    χ unit9 = -1 ↔ (χ unit5 : ℂ) = Complex.I ∨ (χ unit5 : ℂ) = -Complex.I := by
  rw [← unit5_sq, map_pow, Units.ext_iff]
  change (χ unit5 : ℂ) ^ 2 = -1 ↔ _
  rw [← Complex.I_sq, sq_eq_sq_iff_eq_or_eq_neg]

private theorem twists (χ : (ZMod 16)ˣ →* ℂˣ) :
    (∀ p : compositumGal, p ∈ ramSubgroup3 →
      (χ p.1.2 : ℂ) • stdRepD4 p.1.1 = 1) ↔ χ unit9 ≠ 1 := by
  rw [char_sign]
  constructor
  · intro h
    exact (twist_rot2 (χ unit9)).mp (h diagonal diagonal_mem)
  · intro h p hp
    rcases hp with hp | hp
    · rw [hp]
      simp
    · rw [hp]
      exact (twist_rot2 (χ unit9)).mpr h

end Mo480512

open Mo480512 in
theorem OMA.solution : type_of% @OMA.S_mo_480512.main := by
  refine ⟨⟨faithful, no_common_eigenvector, commutator_eq, center_eq, rep_rot2, ?_⟩,
    ⟨?_, by decide, ?_, by decide, ?_, ?_, ram_center, ram_unique⟩,
    ⟨?_, fun χ => ⟨twists χ, char_sign χ, char_i χ⟩, ?_, ?_⟩⟩
  · intro χ
    have h : χ rot2 = 1 := by
      rw [commutator_eq, map_mul, map_mul, map_mul, map_inv, map_inv]
      simp [mul_comm, mul_assoc]
    refine ⟨h, fun ht => ?_⟩
    have hu := (twist_rot2 (χ rot2)).mp ht
    rw [h, Units.ext_iff] at hu
    norm_num at hu
  · change ∀ y : (ZMod 8)ˣ, ∃ x : DihedralGroup 4, piG x = y
    decide
  · change ∀ y : (ZMod 8)ˣ, ∃ x : (ZMod 16)ˣ, piH' x = y
    decide
  · change Nat.card {p : DihedralGroup 4 × (ZMod 16)ˣ // piG p.1 = piH' p.2} = 16
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {p : {p : DihedralGroup 4 × (ZMod 16)ˣ // piG p.1 = piH' p.2} //
      p.1 = (1, 1) ∨ p.1 = (rot2, unit9)} = 2
    rw [Nat.card_eq_fintype_card]
    decide
  · refine ⟨cyclotomicChar, ?_⟩
    apply (char_sign _).mpr
    apply Units.ext
    change Complex.I ^ 2 = -1
    simp
  · rintro ⟨χ, h⟩
    rw [← unit5_sq, map_pow] at h
    have hh := congrArg (fun u : ℝˣ => (u : ℝ)) h
    change (χ unit5 : ℝ) ^ 2 = -1 at hh
    nlinarith [sq_nonneg (χ unit5 : ℝ)]
  · intro W _ q W3 h χ
    rw [← twists χ]
    constructor
    · intro hw p hp
      rw [← h] at hp
      obtain ⟨w, hw3, rfl⟩ := Subgroup.mem_map.mp hp
      exact hw w hw3
    · intro hp w hw
      apply hp
      rw [← h]
      exact Subgroup.mem_map.mpr ⟨w, hw, rfl⟩
