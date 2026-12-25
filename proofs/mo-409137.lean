import OMAStatements.S_mo_409137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409137.main := by
  intro α
  dsimp only
  let deg : (α →₀ ℕ) →+ ℕ :=
    { toFun := fun c ↦ c.sum fun _ n ↦ n
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) }
  refine ⟨fun c' ↦ ⟨fun c₁ c₂ h ↦ add_right_cancel h, fun c ↦ map_add deg c c', fun c'' ↦ add_comm c' c''⟩, ?_⟩
  intro a b hab
  have hd : ∀ x : α, deg (Finsupp.single x 1) = 1 := fun x ↦ by
    change (Finsupp.single x 1).sum (fun _ n ↦ n) = 1
    exact Finsupp.sum_single_index rfl
  refine ⟨by rw [hd b, hd a, map_zero, zero_add], fun c hc heq ↦ ?_⟩
  have hc0 : c = 0 := by
    ext x
    by_contra hne
    have hmem : x ∈ c.support := Finsupp.mem_support_iff.mpr hne
    have hle : c x ≤ c.sum (fun _ n ↦ n) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    exact hne (Nat.eq_zero_of_le_zero (hc ▸ hle))
  rw [hc0, zero_add] at heq
  have ha := congrArg (fun f : α →₀ ℕ ↦ f a) heq
  simp [hab] at ha
