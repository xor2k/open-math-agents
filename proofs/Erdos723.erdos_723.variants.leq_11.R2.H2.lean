import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2
import Mathlib

/-! No projective plane of order 6 (the Bruck–Ryser argument, specialised).

Let the plane have 43 points. Adjoin one extra coordinate, giving 44 = 11 * 4 coordinates, and
let C act on each block of four by left multiplication with the quaternion (2 + i + j) / 6, so
that 6 |C w|^2 = |w|^2. Counting common lines of pairs of points gives, for x : P -> Q,
  sum over lines l of (sum of x over l)^2 = 6 * sum x^2 + (sum x)^2.
Pair lines with points by a bijection and choose w coordinate by coordinate (each line form is
made to equal plus or minus the matching coordinate of w, keeping the extra coordinate equal
to 1). With x = C w this yields 1 + s^2 = 6 t^2 over the rationals, which is impossible since
X^2 + Y^2 = 6 Z^2 forces 3 | X, Y, Z and descent applies. -/

open Configuration
open scoped Classical

namespace Order6

lemma no_int_sol : ∀ n : ℕ, ∀ X Y Z : ℤ, X.natAbs = n → X ≠ 0 → X ^ 2 + Y ^ 2 = 6 * Z ^ 2 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X Y Z hn hX h
    have hm : ((X : ZMod 3)) ^ 2 + (Y : ZMod 3) ^ 2 = 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod 3)) h
      push_cast at this
      rw [this]
      have : (6 : ZMod 3) = 0 := by decide
      rw [this, zero_mul]
    have key : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
    obtain ⟨hx, hy⟩ := key _ _ hm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
    obtain ⟨X', rfl⟩ := hx
    obtain ⟨Y', rfl⟩ := hy
    push_cast at h hX
    have h2 : 3 * (X' ^ 2 + Y' ^ 2) = 2 * Z ^ 2 := by linarith
    have hz : ((Z : ZMod 3)) = 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod 3)) h2
      push_cast at this
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3, zero_mul] at this
      have key2 : ∀ c : ZMod 3, 0 = 2 * c ^ 2 → c = 0 := by decide
      exact key2 _ this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨Z', rfl⟩ := hz
    have hX' : X' ≠ 0 := by rintro rfl; simp at hX
    push_cast at h
    refine ih X'.natAbs ?_ X' Y' Z' rfl hX' (by linarith)
    rw [← hn, Int.natAbs_mul]
    have : 0 < X'.natAbs := Int.natAbs_pos.mpr hX'
    simp; omega

lemma no_rat_sol (s t : ℚ) (h : 1 + s ^ 2 = 6 * t ^ 2) : False := by
  have hs := s.den_ne_zero
  have ht := t.den_ne_zero
  rw [← s.num_div_den, ← t.num_div_den] at h
  field_simp at h
  refine no_int_sol _ (s.den * t.den) (s.num * t.den) (t.num * s.den) rfl
    (by positivity) ?_
  qify
  linear_combination h

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L]

lemma common_lines [ProjectivePlane P L] (p q : P) :
    (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) =
      if p = q then (ProjectivePlane.order P L : ℚ) + 1 else 1 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [and_self, if_true, Finset.sum_boole]
    have h := ProjectivePlane.lineCount_eq (L := L) p
    rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [h]; push_cast; ring
  · obtain ⟨l₀, hl₀, hu⟩ := HasLines.existsUnique_line P L p q hpq
    have heq : ∀ l : L, (p ∈ l ∧ q ∈ l) ↔ l = l₀ := fun l => ⟨hu l, fun h => h ▸ hl₀⟩
    simp only [heq, hpq, if_false]
    simp

lemma incidence_sum [ProjectivePlane P L] (x : P → ℚ) :
    ∑ l : L, (∑ p : P, if p ∈ l then x p else 0) ^ 2 =
      (ProjectivePlane.order P L : ℚ) * ∑ p, x p ^ 2 + (∑ p, x p) ^ 2 := by
  have step1 : ∀ l : L, (∑ p : P, if p ∈ l then x p else 0) ^ 2 =
      ∑ p : P, ∑ q : P, (if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) * (x p * x q) := by
    intro l
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hp : p ∈ l <;> by_cases hq : q ∈ l <;> simp [hp, hq]
  simp_rw [step1]
  rw [Finset.sum_comm]
  simp_rw [fun p => Finset.sum_comm (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset P))
    (f := fun l q => (if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) * (x p * x q))]
  simp_rw [← Finset.sum_mul, common_lines]
  rw [sq (∑ p, x p), Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : ∀ q, (if p = q then (ProjectivePlane.order P L : ℚ) + 1 else 1) * (x p * x q) =
      (if p = q then (ProjectivePlane.order P L : ℚ) * (x p * x q) else 0) + x p * x q := by
    intro q; split_ifs <;> ring
  simp_rw [this, Finset.sum_add_distrib]
  simp [sq]

/-- Left multiplication by the quaternion `(2 + i + j) / 6`, whose squared norm is `1/6`. -/
def quat (v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![v 0 / 3 - v 1 / 6 - v 2 / 6, v 1 / 3 + v 0 / 6 + v 3 / 6,
    v 2 / 3 - v 3 / 6 + v 0 / 6, v 3 / 3 + v 2 / 6 - v 1 / 6]

lemma quat_norm (v : Fin 4 → ℚ) : 6 * ∑ j, quat v j ^ 2 = ∑ j, v j ^ 2 := by
  simp [Fin.sum_univ_four, quat]; ring

def blockMap {ι : Type} (e : ι ≃ Fin 11 × Fin 4) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun w i := quat (fun j => w (e.symm ((e i).1, j))) (e i).2
  map_add' w w' := by
    ext i; simp only [quat, Pi.add_apply]
    generalize (e i).2 = j; fin_cases j <;> simp <;> ring
  map_smul' c w := by
    ext i; simp only [quat, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    generalize (e i).2 = j; fin_cases j <;> simp <;> ring

lemma blockMap_norm {ι : Type} [Fintype ι] (e : ι ≃ Fin 11 × Fin 4) (w : ι → ℚ) :
    6 * ∑ i, blockMap e w i ^ 2 = ∑ i, w i ^ 2 := by
  rw [← e.symm.sum_comp (fun i => blockMap e w i ^ 2), ← e.symm.sum_comp (fun i => w i ^ 2)]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]
  exact quat_norm _

/-- Successively fix the coordinates so that each linear form agrees with its coordinate up to
sign, keeping the extra coordinate equal to one. -/
lemma eliminate {ι : Type} [Fintype ι] (φ : ι → ((Option ι → ℚ) →ₗ[ℚ] ℚ)) :
    ∃ w : Option ι → ℚ, w none = 1 ∧ ∀ i, (φ i w) ^ 2 = (w (some i)) ^ 2 := by
  suffices h : ∀ s : Finset ι, ∀ φ : ι → ((Option ι → ℚ) →ₗ[ℚ] ℚ),
      ∃ w : Option ι → ℚ, w none = 1 ∧ ∀ i ∈ s, (φ i w) ^ 2 = (w (some i)) ^ 2 by
    obtain ⟨w, h1, h2⟩ := h Finset.univ φ
    exact ⟨w, h1, fun i => h2 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 1, rfl, by simp⟩
  | @insert i s hi ih =>
    intro φ
    let u : Option ι → ℚ := Pi.single (some i) 1
    let α : ℚ := φ i u
    obtain ⟨ε, hε, hd⟩ : ∃ ε : ℚ, ε ^ 2 = 1 ∧ α - ε ≠ 0 := by
      by_cases h : α = 1
      · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨1, by norm_num, sub_ne_zero.mpr h⟩
    let k : (Option ι → ℚ) →ₗ[ℚ] ℚ :=
      (α - ε)⁻¹ • (ε • LinearMap.proj (some i) - φ i)
    let S : (Option ι → ℚ) →ₗ[ℚ] (Option ι → ℚ) := LinearMap.id + k.smulRight u
    have hS : ∀ w j, S w j = w j + k w * u j := fun w j => rfl
    have hu0 : ∀ j, j ≠ some i → u j = 0 := fun j hj => Pi.single_eq_of_ne hj 1
    have hu1 : u (some i) = 1 := Pi.single_eq_same _ _
    have hpiv : ∀ w, φ i (S w) = ε * S w (some i) := by
      intro w
      have : S w = w + k w • u := rfl
      rw [this, map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu1]
      have hk : k w = (α - ε)⁻¹ * (ε * w (some i) - φ i w) := rfl
      change φ i w + k w * α = _
      rw [hk]
      field_simp
      ring
    obtain ⟨w, hw1, hw2⟩ := ih (fun j => (φ j).comp S)
    refine ⟨S w, ?_, ?_⟩
    · rw [hS, hu0 none (by simp), hw1]; ring
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hpiv, mul_pow, hε, one_mul]
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [hS, hu0 (some j) (by simpa using hji), mul_zero, add_zero]
        exact hw2 j hj

end Order6

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H2 := by
  intro P L _ _ _ pp h6
  let _ := pp
  have hcard : Fintype.card (Option P) = Fintype.card (Fin 11 × Fin 4) := by
    rw [Fintype.card_option, ProjectivePlane.card_points P L]
    change pp.order ^ 2 + pp.order + 1 + 1 = _
    rw [h6]; simp
  let e : Option P ≃ Fin 11 × Fin 4 := Fintype.equivOfCardEq hcard
  let f : P ≃ L := Fintype.equivOfCardEq (ProjectivePlane.card_points_eq_card_lines P L)
  let C := Order6.blockMap e
  let φ : P → ((Option P → ℚ) →ₗ[ℚ] ℚ) := fun p =>
    (∑ q : P, if q ∈ f p then (LinearMap.proj (some q) : (Option P → ℚ) →ₗ[ℚ] ℚ) else 0).comp C
  have hφ : ∀ p w, φ p w = ∑ q, if q ∈ f p then C w (some q) else 0 := by
    intro p w
    simp only [φ, LinearMap.comp_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> rfl
  obtain ⟨w, hw1, hw2⟩ := Order6.eliminate φ
  have hn := Order6.blockMap_norm e w
  rw [Fintype.sum_option, Fintype.sum_option, hw1] at hn
  have hi := Order6.incidence_sum (L := L) (fun q => C w (some q))
  rw [← f.sum_comp] at hi
  have hsum : ∑ p, (∑ q, if q ∈ f p then C w (some q) else 0) ^ 2 = ∑ p, w (some p) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hw2 p, hφ]
  rw [hsum] at hi
  have h6' : (ProjectivePlane.order P L : ℚ) = 6 := by exact_mod_cast h6
  rw [h6'] at hi
  exact Order6.no_rat_sol (∑ q, C w (some q)) (C w none) (by linear_combination -hn - hi)
