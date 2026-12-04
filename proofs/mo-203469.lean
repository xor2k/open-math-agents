import OMAStatements.S_mo_203469

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_203469.main := by
  intro C _ A B D f g _ _ _ hg _ _
  by_contra! hsquare
  apply hg
  constructor
  intro T k l hkl
  -- Successive square refinements, as in mo-292555, give an epimorphism
  -- along which both test morphisms factor through `f`.
  obtain ⟨P, e, a, he, hk⟩ := hsquare T k
  obtain ⟨Q, d, b, hd, hl⟩ := hsquare P (e ≫ l)
  have hk' : (d ≫ e) ≫ k = (d ≫ a) ≫ f := by
    simpa only [Category.assoc] using congrArg (fun z => d ≫ z) hk
  have hl' : (d ≫ e) ≫ l = b ≫ f := by
    simpa only [Category.assoc] using hl
  have hab : d ≫ a = b := by
    apply (cancel_mono (f ≫ g)).mp
    calc
      (d ≫ a) ≫ (f ≫ g) = ((d ≫ e) ≫ k) ≫ g := by
        rw [← Category.assoc, ← hk']
      _ = ((d ≫ e) ≫ l) ≫ g := by simp only [Category.assoc, hkl]
      _ = b ≫ (f ≫ g) := by rw [hl', Category.assoc]
  apply (cancel_epi (d ≫ e)).mp
  rw [hk', hab, hl']
