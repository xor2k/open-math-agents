import OMAStatements.S_mo_501645

/-!
Source: https://mathoverflow.net/questions/501645
Credit: @Kay0k1

Cofinality for preorder diagrams of sets when each upper comma preorder is nonempty and directed. Restriction gives unique extension of cocones to any set. This sufficient condition does not cover general higher categories.
-/

open OMA.S_mo_501645

theorem OMA.solution : type_of% @OMA.S_mo_501645.main := by
  intro C D _ _ f hf cover dir X T u unit comp v nat
  choose s hs using cover
  let w := fun d (x : X d) => v (s d) (u (hs d) x)
  have ind (d : D) (i : C) (h : d ≤ f i) (x : X d) : w d x = v i (u h x) := by
    obtain ⟨k, a, b⟩ := dir d (s d) i (hs d) h
    unfold w
    rw [← nat _ _ a, ← nat i k b, comp, comp]
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro a b h x
    exact (congrArg (v (s b)) (comp h (hs b) x)).trans (ind a (s b) (h.trans (hs b)) x).symm
  · intro i
    funext x
    rw [ind (f i) i le_rfl, unit]
  · rintro z ⟨hz, eq⟩
    funext d x
    rw [← hz d _ (hs d), eq]

