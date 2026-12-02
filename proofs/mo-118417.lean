import OMAStatements.S_mo_118417
import Mathlib

namespace OMA.MO118417

open Matrix Equiv

private abbrev Point := Fin 7
private abbrev Plane := Finset (Finset Point)
private abbrev Vec := Fin 4 → ZMod 2
private abbrev Mat := Matrix (Fin 4) (Fin 4) (ZMod 2)
private abbrev G := Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)

private def decode (n : Fin 16) : Vec := fun i => ((n.val / 2 ^ i.val : ℕ) : ZMod 2)

private def encode (x : Vec) : Fin 16 :=
  ⟨(x 0).val + 2 * (x 1).val + 4 * (x 2).val + 8 * (x 3).val, by
    have h₀ := (x 0).val_lt
    have h₁ := (x 1).val_lt
    have h₂ := (x 2).val_lt
    have h₃ := (x 3).val_lt
    omega⟩

private theorem decode_encode : ∀ x : Vec, decode (encode x) = x := by decide

/-- The fifteen Fano planes in one even orbit, together with the zero vector.
For two distinct planes the sum is the third plane in the orbit containing their common line. -/
private def planes : Fin 16 → Plane := ![
  ∅,
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}},
  {{0, 1, 2}, {0, 3, 5}, {0, 4, 6}, {1, 3, 6}, {1, 4, 5}, {2, 3, 4}, {2, 5, 6}},
  {{0, 1, 2}, {0, 3, 6}, {0, 4, 5}, {1, 3, 4}, {1, 5, 6}, {2, 3, 5}, {2, 4, 6}},
  {{0, 1, 3}, {0, 2, 4}, {0, 5, 6}, {1, 2, 6}, {1, 4, 5}, {2, 3, 5}, {3, 4, 6}},
  {{0, 1, 4}, {0, 2, 3}, {0, 5, 6}, {1, 2, 5}, {1, 3, 6}, {2, 4, 6}, {3, 4, 5}},
  {{0, 1, 6}, {0, 2, 5}, {0, 3, 4}, {1, 2, 3}, {1, 4, 5}, {2, 4, 6}, {3, 5, 6}},
  {{0, 1, 5}, {0, 2, 6}, {0, 3, 4}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}, {4, 5, 6}},
  {{0, 1, 3}, {0, 2, 5}, {0, 4, 6}, {1, 2, 4}, {1, 5, 6}, {2, 3, 6}, {3, 4, 5}},
  {{0, 1, 6}, {0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}, {2, 3, 6}, {4, 5, 6}},
  {{0, 1, 5}, {0, 2, 3}, {0, 4, 6}, {1, 2, 6}, {1, 3, 4}, {2, 4, 5}, {3, 5, 6}},
  {{0, 1, 4}, {0, 2, 6}, {0, 3, 5}, {1, 2, 3}, {1, 5, 6}, {2, 4, 5}, {3, 4, 6}},
  {{0, 1, 3}, {0, 2, 6}, {0, 4, 5}, {1, 2, 5}, {1, 4, 6}, {2, 3, 4}, {3, 5, 6}},
  {{0, 1, 5}, {0, 2, 4}, {0, 3, 6}, {1, 2, 3}, {1, 4, 6}, {2, 5, 6}, {3, 4, 5}},
  {{0, 1, 4}, {0, 2, 5}, {0, 3, 6}, {1, 2, 6}, {1, 3, 5}, {2, 3, 4}, {4, 5, 6}},
  {{0, 1, 6}, {0, 2, 3}, {0, 4, 5}, {1, 2, 4}, {1, 3, 5}, {2, 5, 6}, {3, 4, 6}}]

private def generatorMatrix : Fin 7 → Mat := ![
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
  !![1, 1, 1, 1; 1, 0, 1, 0; 0, 0, 0, 1; 0, 0, 1, 1],
  !![1, 1, 0, 0; 1, 0, 0, 0; 0, 1, 0, 1; 1, 1, 1, 1],
  !![0, 1, 1, 1; 0, 1, 1, 0; 0, 1, 0, 0; 1, 1, 0, 1],
  !![1, 0, 1, 1; 0, 0, 1, 0; 0, 1, 1, 0; 1, 1, 1, 0],
  !![0, 0, 1, 1; 1, 1, 1, 0; 0, 1, 1, 1; 1, 1, 0, 0]]

private theorem planes_injective : Function.Injective planes := by
  have h : ∀ x y : Fin 16, planes x = planes y → x = y := by decide
  intro x y
  exact h x y

private def plane (x : Vec) : Plane := planes (encode x)

private theorem plane_injective : Function.Injective plane := by
  intro x y h
  have e := congrArg decode (planes_injective h)
  simpa only [decode_encode] using e

private def relabel (p : Perm Point) : Perm Plane := p.finsetCongr.finsetCongr

private theorem relabel_one (S : Plane) : relabel 1 S = S := by
  simp [relabel, Equiv.Perm.one_def]

private theorem relabel_mul (p q : Perm Point) (S : Plane) :
    relabel (p * q) S = relabel p (relabel q S) := by
  simp only [relabel, Equiv.finsetCongr_apply, Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro T
  change (p * q).finsetCongr T = p.finsetCongr (q.finsetCongr T)
  simp only [Equiv.finsetCongr_apply, Finset.map_map]
  rfl

private def cycle (a b c : Point) : Perm Point := swap a b * swap b c

private def generator (k : Point) : Perm Point := if k ≤ 1 then 1 else cycle 0 1 k

private theorem generator_det : ∀ k : Point, (generatorMatrix k).det = 1 := by decide

private def generatorSL (k : Point) : G := ⟨generatorMatrix k, generator_det k⟩

private theorem generator_relabels :
    ∀ (k : Point) (n : Fin 16),
      relabel (generator k) (plane (decode n)) =
        plane (generatorMatrix k *ᵥ decode n) := by decide

private def move (A : G) (x : Vec) : Vec := (A : Mat) *ᵥ x

private theorem move_one (x : Vec) : move 1 x = x := by
  simp [move, Matrix.SpecialLinearGroup.coe_one]

private theorem move_mul (A B : G) (x : Vec) : move (A * B) x = move A (move B x) := by
  simp only [move, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

private def Compatible (p : Perm Point) (A : G) : Prop :=
  ∀ x : Vec, relabel p (plane x) = plane (move A x)

private theorem compatible_one : Compatible 1 1 := by
  intro x
  rw [relabel_one, move_one]

private theorem compatible_mul {p q : Perm Point} {A B : G}
    (hp : Compatible p A) (hq : Compatible q B) : Compatible (p * q) (A * B) := by
  intro x
  rw [relabel_mul, hq, hp, move_mul]

private theorem compatible_inv {p : Perm Point} {A : G} (h : Compatible p A) :
    Compatible p⁻¹ A⁻¹ := by
  intro x
  apply (relabel p).injective
  rw [← relabel_mul, mul_inv_cancel, relabel_one, h, ← move_mul, mul_inv_cancel, move_one]

private theorem compatible_unique {p : Perm Point} {A B : G}
    (hA : Compatible p A) (hB : Compatible p B) : A = B := by
  apply Subtype.ext
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  exact plane_injective ((hA x).symm.trans (hB x))

private def liftable : Subgroup (Perm Point) where
  carrier := {p | ∃ A : G, Compatible p A}
  one_mem' := ⟨1, compatible_one⟩
  mul_mem' := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A * B, compatible_mul hA hB⟩
  inv_mem' := fun ⟨A, hA⟩ => ⟨A⁻¹, compatible_inv hA⟩

private theorem generator_compatible (k : Point) : Compatible (generator k) (generatorSL k) := by
  intro x
  rw [← decode_encode x]
  exact generator_relabels k (encode x)

private theorem generator_mem (k : Point) : generator k ∈ liftable :=
  ⟨generatorSL k, generator_compatible k⟩

/-- A three-cycle on increasing points is obtained by conjugating cycles through 0 and 1. -/
private def ascendingWord (a b c : Point) : List (Point × Bool) :=
  if a = 0 then
    if b = 1 then [(c, true)]
    else [(c, false), (b, true), (c, true)]
  else
    let w := [(b, true), (c, true), (b, false)]
    if a = 1 then w else [(a, true)] ++ w ++ [(a, false)]

private def cycleWord (a b c : Point) : List (Point × Bool) :=
  let w := ascendingWord (min a (min b c)) (max (min a b) (min (max a b) c))
    (max a (max b c))
  if (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) then w
  else w.reverse.map fun (k, pos) => (k, !pos)

private def letter (l : Point × Bool) : Perm Point :=
  if l.2 then generator l.1 else (generator l.1)⁻¹

private theorem cycle_word :
    ∀ a b c : Point, a ≠ b → a ≠ c → b ≠ c →
      cycle a b c = ((cycleWord a b c).map letter).prod := by decide

private theorem word_mem (w : List (Point × Bool)) : (w.map letter).prod ∈ liftable := by
  induction w with
  | nil => exact liftable.one_mem
  | cons l w ih =>
    refine liftable.mul_mem ?_ ih
    unfold letter
    split
    · exact generator_mem _
    · exact liftable.inv_mem (generator_mem _)

private theorem alternating_le_liftable : alternatingGroup Point ≤ liftable := by
  rw [← Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro p hp
  change p.IsThreeCycle at hp
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < p.support.card by rw [hp.card_support]; decide)
  have hn := hp.nodup_iff_mem_support.mpr ha
  have hab : a ≠ p a := by simpa [Perm.mem_support, eq_comm] using ha
  have hac : a ≠ p (p a) := fun e => (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ (List.mem_singleton.mpr e))
  have hbc : p a ≠ p (p a) := fun h => hab (p.injective h)
  rw [hp.eq_swap_mul_swap_iff_mem_support.mpr ha]
  change cycle a (p a) (p (p a)) ∈ liftable
  rw [cycle_word _ _ _ hab hac hbc]
  exact word_mem _

private noncomputable def lift (p : alternatingGroup Point) : G :=
  (show ∃ A : G, Compatible p.val A from alternating_le_liftable p.prop).choose

private theorem lift_compatible (p : alternatingGroup Point) : Compatible p.val (lift p) :=
  (show ∃ A : G, Compatible p.val A from alternating_le_liftable p.prop).choose_spec

private noncomputable def representation : alternatingGroup Point →* G where
  toFun := lift
  map_one' := compatible_unique (lift_compatible 1) compatible_one
  map_mul' p q :=
    compatible_unique (lift_compatible (p * q))
      (compatible_mul (lift_compatible p) (lift_compatible q))

private theorem representation_injective : Function.Injective representation := by
  let : IsSimpleGroup (alternatingGroup Point) := alternatingGroup.isSimpleGroup (by simp)
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases (MonoidHom.normal_ker representation).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    let p : alternatingGroup Point :=
      ⟨generator 2, by
        change cycle 0 1 2 ∈ alternatingGroup Point
        simp [cycle, Perm.mem_alternatingGroup, Perm.sign_mul]⟩
    have hp : p ∈ representation.ker := by rw [h]; exact Subgroup.mem_top p
    have heq : representation p = generatorSL 2 :=
      compatible_unique (lift_compatible p) (generator_compatible 2)
    have hne : generatorMatrix 2 ≠ (1 : Mat) := by decide
    apply hne
    exact congrArg Subtype.val (heq.symm.trans (MonoidHom.mem_ker.mp hp))

-- adapted from `card_GL` in proofs/mo-162667.lean
private theorem card_GL :
    Nat.card (Matrix.GeneralLinearGroup (Fin 4) (ZMod 2)) = 20160 := by
  rw [Matrix.card_GL_field, ZMod.card]
  decide

private theorem card_G : Nat.card G = 20160 := by
  let f : G →* Matrix.GeneralLinearGroup (Fin 4) (ZMod 2) := Matrix.SpecialLinearGroup.toGL
  have hf : Function.Bijective f := by
    refine ⟨Matrix.SpecialLinearGroup.toGL_injective, ?_⟩
    intro A
    have hdet : IsUnit A.val.det := (Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit
    have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    let B : G := ⟨A.val, h _ (isUnit_iff_ne_zero.mp hdet)⟩
    refine ⟨B, Units.ext ?_⟩
    exact Matrix.SpecialLinearGroup.coe_GL_coe_matrix B
  exact (Nat.card_congr (Equiv.ofBijective f hf)).trans card_GL

theorem exists_index_eight : ∃ H : Subgroup G, H.index = 8 := by
  refine ⟨representation.range, ?_⟩
  have hcard : Nat.card representation.range = 2520 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective representation_injective).toEquiv,
      nat_card_alternatingGroup, Nat.card_fin]
    decide
  have h := representation.range.card_mul_index
  rw [hcard, card_G] at h
  omega

end OMA.MO118417

theorem OMA.solution : type_of% @OMA.S_mo_118417.main :=
  OMA.MO118417.exists_index_eight
