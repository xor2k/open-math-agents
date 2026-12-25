import OMAStatements.S_mo_369611
import Mathlib

open OMA.S_mo_369611

theorem OMA.solution : type_of% @OMA.S_mo_369611.main := by
  intro k _
  refine ⟨?_, ?_, ?_⟩
  · intro HYn HDn HZn1 HYn1 _ _ _ _ _ _ _ _ iStar delta fStar hex1 hex2
    have hiff : Function.Surjective iStar ↔ delta = 0 := by
      constructor
      · intro hsurj
        ext x
        obtain ⟨y, rfl⟩ := hsurj x
        have hmem : iStar y ∈ delta.ker := by
          rw [← hex1]
          exact LinearMap.mem_range_self iStar y
        exact hmem
      · intro hd x
        have hmem : x ∈ iStar.range := by
          rw [hex1, hd, LinearMap.ker_zero]
          trivial
        exact hmem
    have hinj : Function.Injective fStar → Function.Surjective iStar := by
      intro hf
      rw [hiff]
      ext x
      have hmem : delta x ∈ fStar.ker := by
        rw [← hex2]
        exact LinearMap.mem_range_self delta x
      exact hf (by simpa [LinearMap.mem_ker] using hmem)
    exact ⟨hiff, hinj, fun hsub => hinj fun a b _ => Subsingleton.elim a b⟩
  · intro H _ _ r d hd hsurj c n hn
    have hdim : ∀ m, d m = d 0 + m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [hd m, ih]; omega
    have haux : ∀ m, d 0 + m ≤ n → Function.Surjective (chainMap H r n m) := by
      intro m hm
      induction m with
      | zero => exact Function.surjective_id
      | succ m ih =>
        have hr : Function.Surjective (r m n) := hsurj m n (by rw [hdim (m + 1)]; omega)
        exact (ih (by omega)).comp hr
    exact haux (c + 1) (by omega)
  · let g : (Fin 2 → k) →ₗ[k] (Fin 2 → k) := 0
    let f : (Fin 2 → k) →ₗ[k] (Fin 1 → k) :=
      { toFun := fun v _ => v 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨g, f, ?_, ?_⟩
    · intro w
      refine ⟨fun _ => w 0, ?_⟩
      funext i
      rw [Fin.eq_zero i]
      rfl
    · intro hsurj
      obtain ⟨v, hv⟩ := hsurj (fun _ => (1 : k))
      have h0 := congrFun hv 0
      simp [g, f] at h0
