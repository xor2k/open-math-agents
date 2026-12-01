import OMAStatements.S_mo_304096

open OMA.S_mo_304096

namespace PascalCounterexample

private def q : Set Pt := {p | p.1 ^ 2 - p.2.1 ^ 2 = p.2.2}
private def h : Plane := ⟨0, 0, 1, 0, Or.inr (Or.inr one_ne_zero)⟩
private def k : Plane := ⟨1, 0, 0, 1, Or.inl one_ne_zero⟩

private def aPoint (i : Fin 6) : Pt :=
  let x : ℝ := (i.val : ℝ) + 2
  (x, if i.val % 2 = 0 then x else -x, 0)

private def bPoint (j : Fin 7) : Pt :=
  (1, if j.val % 2 = 0 then 1 else -1, 0)

private lemma h_mem (p : Pt) : p ∈ h.carrier ↔ p.2.2 = 0 := by
  simp [Plane.carrier, h]

private lemma k_mem (p : Pt) : p ∈ k.carrier ↔ p.1 = 1 := by
  simp [Plane.carrier, k]

private lemma q_quadric : Quadric q := by
  refine ⟨AffineEquiv.refl ℝ Pt, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  simp [q]

private lemma a_injective : Function.Injective aPoint := by
  intro i j hij
  have hx : (i.val : ℝ) + 2 = (j.val : ℝ) + 2 := congrArg Prod.fst hij
  exact Fin.ext (by exact_mod_cast add_right_cancel hx)

private lemma a_mem (i : Fin 6) : aPoint i ∈ q ∩ h.carrier := by
  refine ⟨?_, (h_mem _).2 rfl⟩
  let x : ℝ := (i.val : ℝ) + 2
  change x ^ 2 - (if i.val % 2 = 0 then x else -x) ^ 2 = 0
  split <;> ring

private lemma b_mem (j : Fin 7) : bPoint j ∈ q ∩ k.carrier := by
  refine ⟨?_, (k_mem _).2 rfl⟩
  change (1 : ℝ) ^ 2 - (if j.val % 2 = 0 then 1 else -1) ^ 2 = 0
  split <;> norm_num

private lemma off_chord (i : Fin 6) (t : ℝ) :
    bPoint i.castSucc ≠ aPoint i + t • (aPoint (i + 1) - aPoint i) := by
  intro eq
  have hx := congrArg Prod.fst eq
  have hy := congrArg (fun p : Pt => p.2.1) eq
  fin_cases i <;>
    norm_num [aPoint, bPoint, Fin.val_add, smul_eq_mul] at hx hy <;>
    linarith

private lemma cut :
    h.carrier ∩ (q ∩ k.carrier) = {((1, 1, 0) : Pt), (1, -1, 0)} := by
  ext p
  rcases p with ⟨x, y, z⟩
  simp only [Set.mem_inter_iff, h_mem, k_mem, q, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hy, rfl⟩
    have hmul : (y - 1) * (y + 1) = 0 := by nlinarith only [hy]
    rcases mul_eq_zero.mp hmul with hpos | hneg
    · exact Or.inl ⟨rfl, by linarith, rfl⟩
    · exact Or.inr ⟨rfl, by linarith, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

private lemma h_not_line : ¬ Line h.carrier := by
  rintro ⟨p, v, -, hv⟩
  have on_line (x y : ℝ) : ∃ t : ℝ, ((x, y, 0) : Pt) = p + t • v := by
    have hm : ((x, y, 0) : Pt) ∈ h.carrier := (h_mem _).2 rfl
    rwa [hv] at hm
  obtain ⟨s, hs⟩ := on_line 0 0
  obtain ⟨t, ht⟩ := on_line 1 0
  obtain ⟨u, hu⟩ := on_line 0 1
  have x_s : 0 = p.1 + s * v.1 := congrArg Prod.fst hs
  have x_t : 1 = p.1 + t * v.1 := congrArg Prod.fst ht
  have x_u : 0 = p.1 + u * v.1 := congrArg Prod.fst hu
  have vx : v.1 ≠ 0 := by
    intro hz
    rw [hz, mul_zero, add_zero] at x_s x_t
    linarith
  have hsu : s = u := mul_right_cancel₀ vx (add_left_cancel (x_s.symm.trans x_u))
  rw [hsu, ← hu] at hs
  have hy : (0 : ℝ) = 1 := congrArg (fun r : Pt => r.2.1) hs
  exact zero_ne_one hy

end PascalCounterexample

open PascalCounterexample

/-- The section in the horizontal plane is a pair of rulings, and all six planes coincide. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304096.main) := by
  intro claim
  obtain ⟨-, lines, -⟩ := claim q h k aPoint bPoint (fun _ => h)
    q_quadric a_injective a_mem b_mem (by
      intro i
      refine ⟨(a_mem i).2, (a_mem (i + 1)).2, off_chord i, ?_, ?_⟩
      · intro eq
        have hy := congrArg (fun p : Pt => p.2.1) eq
        fin_cases i <;> norm_num [bPoint] at hy
      · rw [cut]
        fin_cases i <;> norm_num [bPoint, Set.pair_comm])
  exact h_not_line (by simpa only [Set.inter_self] using lines 0)
