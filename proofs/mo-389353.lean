import OMAStatements.S_mo_389353
import Mathlib

/-- With a = V (f x), b = V x: along the pseudoorbit V (f (y i)) stays at most a, because
each jump raises V by less than delta, which is at most delta_a; the last jump would then
have to raise V from at most a to b, but delta is at most (b - a) / 2. -/
theorem OMA.solution : type_of% @OMA.S_mo_389353.main := by
  intro X _ _ f V _ hLy _ z hz N hN r hr ε _ hε
  rintro ⟨n, y, hy0, hyn, hy⟩
  -- x = f^[N] z is not a fixed point
  have hx : f (f^[N] z) ≠ f^[N] z := by
    intro h
    apply hz
    have h2 : f^[N] (f z) = f^[N] z := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact h
    exact (f.injective.iterate N) h2
  have hab : V (f (f^[N] z)) < V (f^[N] z) := hLy _ hx
  -- a is not a value of V on fixed points
  have ha : V (f (f^[N] z)) ∉ V '' {p : X | f p = p} := by
    intro hc
    have h1 := hN (N + 1) (Nat.le_succ N) _ hc
    apply h1
    rw [Function.iterate_succ_apply']
    exact Set.right_mem_uIcc
  obtain ⟨_, hra⟩ := hr _ ha
  have hδ1 : min (min (r (V (f (f^[N] z)))) (r (V (f^[N] z))))
      ((V (f^[N] z) - V (f (f^[N] z))) / 2) ≤ r (V (f (f^[N] z))) :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ2 : min (min (r (V (f (f^[N] z)))) (r (V (f^[N] z))))
      ((V (f^[N] z) - V (f (f^[N] z))) / 2) ≤ (V (f^[N] z) - V (f (f^[N] z))) / 2 :=
    min_le_right _ _
  have key : ∀ i : ℕ, i ≤ n → V (f (y i)) ≤ V (f (f^[N] z)) := by
    intro i
    induction i with
    | zero => intro _; rw [hy0]
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 := hε _ _ (hy i (Nat.le_of_succ_le hi))
      have h3 := (abs_lt.mp h2).1
      exact le_of_lt (hra (y (i + 1)) (by linarith))
  have h1 := key n le_rfl
  have h2 := hε _ _ (hy n le_rfl)
  have h3 := (abs_lt.mp h2).1
  rw [hyn] at h3
  linarith
