import OMAStatements.S_mo_161940

open OMA.S_mo_161940

section

variable {G : Type*} [Group G] {S A : Set G}

/-- Read the successive edge quotients of an induced walk as a word,
adapted from `walk_mem_closure` in HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top.R3.H1.R1.H1.lean. -/
private lemma word_of_walk {u v : A} (p : ((cayley S).induce A).Walk u v) :
    ∃ w : List G, stays S A u w ∧ (u : G) * w.prod = v ∧ w.length = p.length := by
  induction p with
  | @nil x => exact ⟨[], x.property, by simp, rfl⟩
  | @cons x y z h p ih =>
    obtain ⟨w, hw, hend, hlen⟩ := ih
    have hstep : (x : G) * ((x : G)⁻¹ * (y : G)) = y := by
      simp [← mul_assoc]
    refine ⟨((x : G)⁻¹ * (y : G)) :: w, ⟨x.property, h, ?_⟩, ?_, ?_⟩
    · simpa only [hstep] using hw
    · rw [List.prod_cons, ← mul_assoc, hstep, hend]
    · rw [List.length_cons, SimpleGraph.Walk.length_cons, hlen]

private lemma walk_of_word {u v : A} {w : List G} (h : stays S A u w)
    (hend : (u : G) * w.prod = v) :
    ∃ p : ((cayley S).induce A).Walk u v, p.length = w.length := by
  induction w generalizing u with
  | nil =>
    have huv : u = v := Subtype.ext (by simpa using hend)
    subst v
    exact ⟨.nil, rfl⟩
  | cons s w ih =>
    obtain ⟨_, hs, hw⟩ := h
    have hmem : (u : G) * s ∈ A := by
      cases w with
      | nil => exact hw
      | cons t w => exact hw.1
    let x : A := ⟨(u : G) * s, hmem⟩
    have hadj : ((cayley S).induce A).Adj u x := by
      change Letter S ((u : G)⁻¹ * ((u : G) * s))
      simpa [← mul_assoc] using hs
    have htail : (x : G) * w.prod = v := by
      simpa only [x, List.prod_cons, mul_assoc] using hend
    obtain ⟨p, hp⟩ := ih (u := x) hw htail
    exact ⟨.cons hadj p, by rw [SimpleGraph.Walk.length_cons, List.length_cons, hp]⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_161940.main := by
  intro G _ S A u v
  rw [SimpleGraph.edist_eq_sInf]
  congr 1
  ext n
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨w, hw, hend, hlen⟩ := word_of_walk p
    exact ⟨w, hw, hend, (congrArg (fun k : ℕ => (k : ℕ∞)) hlen).trans hp⟩
  · rintro ⟨w, hw, hend, hlen⟩
    obtain ⟨p, hp⟩ := walk_of_word hw hend
    exact ⟨p, (congrArg (fun k : ℕ => (k : ℕ∞)) hp).trans hlen⟩
