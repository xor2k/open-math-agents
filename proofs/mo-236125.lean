import OMAStatements.S_mo_236125
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236125.main := by
  intro A Q _ _ G D _ _ t u r p j hj hker hproj hr
  constructor
  · constructor
    · rintro ⟨hG, hQ⟩
      refine ⟨?_, ?_, ?_⟩
      · intro d
        have hd := (hker (j d)).mpr ⟨d, rfl⟩
        obtain ⟨n, hn, he⟩ := hG (j d) (fun i => by rw [hd i, map_zero])
        exact ⟨n, hn, hj (by rw [map_nsmul, he, map_zero])⟩
      · intro a ha ht
        obtain ⟨g, hg⟩ := (hproj a).mp ha
        obtain ⟨n, hn, he⟩ := hG g (fun i => by rw [hg i]; exact (hr i _).mpr (ht i))
        refine ⟨n, hn, fun i => ?_⟩
        rw [← hg i, ← map_nsmul, he, map_zero]
      · intro q hq
        obtain ⟨n, g, hn, hg⟩ := hQ q hq
        exact ⟨n, fun i => p i g, hn, (hproj _).mpr ⟨g, fun _ => rfl⟩, hg⟩
    · rintro ⟨hD, hA, hQ⟩
      constructor
      · intro g hg
        obtain ⟨n, hn, he⟩ := hA (fun i => p i g)
          ((hproj _).mpr ⟨g, fun _ => rfl⟩) (fun i => (hr i _).mp (hg i))
        obtain ⟨d, hd⟩ := (hker (n • g)).mp (fun i => by rw [map_nsmul]; exact he i)
        obtain ⟨m, hm, hm'⟩ := hD d
        refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
        rw [mul_smul, ← hd, ← map_nsmul, hm', map_zero]
      · intro q hq
        obtain ⟨n, a, hn, ha, he⟩ := hQ q hq
        obtain ⟨g, hg⟩ := (hproj a).mp ha
        exact ⟨n, g, hn, fun i => by rw [hg i, he i]⟩
  · rintro ⟨n, hn, hd⟩
    exact Nat.not_succ_le_self n (Nat.le_of_dvd hn (hd n))
