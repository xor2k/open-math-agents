import OMAStatements.S_mo_317248
import Mathlib

open OMA.S_mo_317248

theorem OMA.solution : type_of% @OMA.S_mo_317248.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C L M N u v s t a b c hu hv ha hb hc q
    obtain ⟨x, hx, ux⟩ := ha q.val.1
    obtain ⟨y, hy, uy⟩ := hb q.val.2
    have h : u x = v y := by
      apply hc
      rw [← hu, ← hv, hx, hy]
      exact q.property
    refine ⟨⟨(x, y), h⟩, Subtype.ext (Prod.ext hx hy), ?_⟩
    intro p hp
    exact Subtype.ext (Prod.ext
      (ux p.val.1 (congrArg (fun z : D s t => z.val.1) hp))
      (uy p.val.2 (congrArg (fun z : D s t => z.val.2) hp)))
  · intro A B C u v
    constructor
    · intro hv x
      obtain ⟨y, hy, uy⟩ := hv (u x)
      refine ⟨⟨(x, y), hy.symm⟩, rfl, ?_⟩
      intro p hp
      exact Subtype.ext (Prod.ext hp (uy p.val.2 (p.property.symm.trans (congrArg u hp))))
    · intro hu y
      obtain ⟨x, hx, ux⟩ := hu (v y)
      refine ⟨⟨(x, y), hx⟩, rfl, ?_⟩
      intro p hp
      exact Subtype.ext (Prod.ext (ux p.val.1 (p.property.trans (congrArg v hp))) hp)
  · intro G I mul e hr hl ρ σ
    constructor
    · rintro ⟨f, he, hf, h⟩
      have fix : ∀ x, f x = x := by
        intro x
        simpa only [hl, he] using hf e x
      funext i
      simpa only [hr, he, fix] using h i e
    · rintro rfl
      exact ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
