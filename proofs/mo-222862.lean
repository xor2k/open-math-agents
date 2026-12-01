import OMAStatements.S_mo_222862

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_222862.main := by
  intro f M hf hmono _ t hfRight hMRight
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact hfRight.rpow hMRight (Or.inl (hf t).ne')
  · intro fLeft mLeft hfLeft hMLeft
    -- The base stays bounded below by a positive value near the left limit.
    have hLower : f (t - 1) ≤ fLeft := by
      -- adapted from `tri_ray_integral_pos` in mo-499635.lean
      exact ge_of_tendsto hfLeft (Filter.mem_of_superset
        (Ioo_mem_nhdsLT (sub_lt_self t zero_lt_one)) fun _ hs => hmono hs.1.le)
    have hLeftPos : 0 < fLeft := (hf (t - 1)).trans_le hLower
    exact tendsto_const_nhds.sub (hfLeft.rpow hMLeft (Or.inl hLeftPos.ne'))
  · intro df dM hdf hdM
    exact hdf.rpow hdM (hf t)
