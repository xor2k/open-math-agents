import OMAStatements.S_mo_332691

open scoped unitInterval
open Path.Homotopic

namespace OMA.S_mo_332691_proof

def idPath : Path (0 : I) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

instance : ContractibleSpace I :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, by simp⟩

lemma castmap {X : Type} [TopologicalSpace X] {x : X} {a b : I} (q : Path a b) (p : Path x x)
    (ha : x = p a) (hb : x = p b) :
    (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) p.toContinuousMap).cast ha hb
      = Path.Homotopic.Quotient.mk ((q.map p.continuous).cast ha hb) := by
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]

lemma sc (q : Path (0:I) 1) :
    (Path.Homotopic.Quotient.mk q) = Path.Homotopic.Quotient.mk idPath :=
  Quotient.sound (SimplyConnectedSpace.paths_homotopic _ _)

end OMA.S_mo_332691_proof

open OMA.S_mo_332691_proof in
theorem OMA.solution : type_of% @OMA.S_mo_332691.main := by
  classical
  intro k X _ _ x hnt
  rintro ⟨mX, mI, e, hunit, hzero, hnat⟩
  obtain ⟨γ, hγ⟩ := @exists_ne (Path.Homotopic.Quotient x x) hnt (Path.Homotopic.Quotient.mk (Path.refl x))
  obtain ⟨p, rfl⟩ := Quotient.exists_rep γ
  let f : OMA.S_mo_332691.H0 k x x := fun q => if q = Path.Homotopic.Quotient.mk (Path.refl x) then 1 else 0
  have h := congrFun (hnat p f e) (Path.Homotopic.Quotient.mk (Path.refl (0:I)))
  have h0 : OMA.S_mo_332691.pull p p.source.symm p.target.symm f = 0 := by
    funext q
    obtain ⟨q', rfl⟩ := Quotient.exists_rep q
    change f ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q') p.toContinuousMap).cast p.source.symm p.target.symm) = 0
    rw [sc q', castmap]
    simp only [f]
    rw [if_neg]
    intro hc
    apply hγ
    rw [← hc]
    congr 1
  rw [h0, hzero, hunit] at h
  simp only [OMA.S_mo_332691.pull, f] at h
  rw [castmap, if_pos] at h
  · exact one_ne_zero h
  · congr 1
    ext t
    simp
