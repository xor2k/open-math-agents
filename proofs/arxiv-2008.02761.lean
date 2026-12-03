import OMAStatements.S_arxiv_2008_02761

open OMA.S_arxiv_2008_02761
open scoped BigOperators

namespace OMA

lemma lump_fibreMass_nonneg {X Y : Type*} [Fintype X] [DecidableEq Y]
    (π : X → Y) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (y : Y) :
    0 ≤ fibreMass π w y := by
  unfold fibreMass
  apply Finset.sum_nonneg
  intro x _
  split
  · exact hw x
  · exact le_rfl

lemma lump_fibreMass_sum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (π : X → Y) (w : X → ℝ) :
    (∑ y, fibreMass π w y) = ∑ x, w x := by
  unfold fibreMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

lemma lump_fibreMass_mul {X Y : Type*} [Fintype X] [DecidableEq Y]
    (π : X → Y) (w t : X → ℝ) (y : Y) (c : ℝ)
    (h : ∀ x, π x = y → t x = c) :
    fibreMass π (fun x => w x * t x) y = fibreMass π w y * c := by
  simp only [fibreMass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : π x = y
  · simp [hx, h x hx]
  · simp [hx]

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_02761.main := by
  intro X Y _ _ _ π μ K hsurj hμ hμsum hK hKsum hconst
  let r : Y → X := fun y => Classical.choose (hsurj y)
  have hr (y : Y) : π (r y) = y := Classical.choose_spec (hsurj y)
  let Q : Y → Y → ℝ := fun y z => fibreMass π (K (r y)) z
  have hQ (x : X) (y : Y) : Q (π x) y = fibreMass π (K x) y :=
    hconst (r (π x)) x (hr (π x)) y
  have htail (ys : List Y) (x : X) :
      projectedTail π K x ys = chainTail Q (π x) ys := by
    induction ys generalizing x with
    | nil => rfl
    | cons y ys ih =>
        change fibreMass π (fun z => K x z * projectedTail π K z ys) y =
          Q (π x) y * chainTail Q y ys
        rw [hQ x y]
        apply OMA.lump_fibreMass_mul
        intro z hz
        rw [ih z, hz]
  refine ⟨Q, ?_, ?_, hQ, OMA.lump_fibreMass_nonneg π μ hμ, ?_, ?_⟩
  · intro y z
    exact OMA.lump_fibreMass_nonneg π (K (r y)) (hK (r y)) z
  · intro y
    change (∑ z, fibreMass π (K (r y)) z) = 1
    rw [OMA.lump_fibreMass_sum, hKsum]
  · rw [OMA.lump_fibreMass_sum, hμsum]
  · intro y ys
    apply OMA.lump_fibreMass_mul
    intro x hx
    rw [htail ys x, hx]
