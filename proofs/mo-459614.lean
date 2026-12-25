import OMAStatements.S_mo_459614

/-!
Source: https://mathoverflow.net/questions/459614
Credit: @Kay0k1

Given an additive free coordinate on normal invariants and a lift of one, every fiber is parametrized uniquely by the kernel. A surjective structure map gives a simultaneous family of representatives. This does not construct geometric surgery representatives.
-/

open OMA.S_mo_459614

theorem OMA.solution : type_of% @OMA.S_mo_459614.main := by
  intro N S _ p u hu η h
  choose g hg using h
  refine ⟨fun n t => g (n • u + t.val), fun n t => hg _, ?_⟩
  intro x
  have hp (n : ℤ) : p (n • u) = n := by simp [map_zsmul, hu]
  let t : p.ker := ⟨x - p x • u, by
    change p (x - p x • u) = 0
    rw [map_sub, hp, sub_self]⟩
  refine ⟨(p x,t), ?_, ?_⟩
  · change η (g (p x • u + (x - p x • u))) = x
    rw [hg]
    abel
  · rintro ⟨n,v⟩ hv
    change η (g (n • u + v.val)) = x at hv
    rw [hg] at hv
    have hn : n = p x := by
      rw [← hv, map_add, hp, show p v.val = 0 from v.property, add_zero]
    apply Prod.ext hn
    apply Subtype.ext
    change v.val = x - p x • u
    rw [← hn, ← hv]
    abel
