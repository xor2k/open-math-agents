import OMAStatements.S_mo_345253

open OMA.S_mo_345253

theorem OMA.solution : type_of% @OMA.S_mo_345253.main := by
  intro denote h
  let s : Set ℕ := {n | n ∉ (denote n).1 ∅}
  have hc : ScottContinuous (fun _ : Set ℕ => s) := by
    exact?
  obtain ⟨n, hn⟩ := h ⟨fun _ => s, hc⟩
  have he : (denote n).1 ∅ = s :=
    congrArg (fun f : {f : Set ℕ → Set ℕ // ScottContinuous f} => f.1 ∅) hn
  have hp : n ∈ s ↔ n ∉ s := by
    change (n ∉ (denote n).1 ∅) ↔ n ∉ s
    rw [he]
  by_cases hm : n ∈ s
  · exact (hp.mp hm) hm
  · exact hm (hp.mpr hm)
