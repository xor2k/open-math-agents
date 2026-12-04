import OMAStatements.S_mo_124827
open OMA.S_mo_124827
open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_124827.main := by
  intro A B C _ _ _ F R
  constructor
  · rintro ⟨e, hu, hc, ha⟩
    classical
    let Q := fun a b c =>
      Equiv.ofBijective (fun k : b ⟶ (R.obj (op a)).obj c => (F.obj a).map k ≫ e a c)
        (by
          constructor
          · intro k l h
            obtain ⟨m, _, hm⟩ := hu a c b ((F.obj a).map k ≫ e a c)
            exact (hm k rfl).trans (hm l h.symm).symm
          · intro h
            obtain ⟨k, hk, _⟩ := hu a c b h
            exact ⟨k, hk⟩)
    have hQ (a b c) (h : (F.obj a).obj b ⟶ c) :
        (F.obj a).map ((Q a b c).symm h) ≫ e a c = h :=
      (Q a b c).apply_symm_apply h
    refine ⟨fun a b c => (Q a b c).symm, ?_, ?_, ?_⟩
    · intro a b b' c k h
      apply (Q a b' c).injective
      change ((F.obj a).map ((Q a b' c).symm ((F.obj a).map k ≫ h)) ≫ e a c) =
        (F.obj a).map (k ≫ (Q a b c).symm h) ≫ e a c
      rw [hQ, Functor.map_comp, Category.assoc, hQ]
    · intro a b c c' g h
      apply (Q a b c').injective
      change ((F.obj a).map ((Q a b c').symm (h ≫ g)) ≫ e a c') =
        (F.obj a).map ((Q a b c).symm h ≫ (R.obj (op a)).map g) ≫ e a c'
      rw [hQ, Functor.map_comp, Category.assoc, hc, ← Category.assoc, hQ]
    · intro a a' f b c h
      apply (Q a b c).injective
      change ((F.obj a).map ((Q a b c).symm ((F.map f).app b ≫ h)) ≫ e a c) =
        (F.obj a).map ((Q a' b c).symm h ≫ (R.map f.op).app c) ≫ e a c
      rw [hQ, Functor.map_comp, Category.assoc, ← ha, ← Category.assoc,
        (F.map f).naturality, Category.assoc, hQ]
  · rintro ⟨E, hb, hc, ha⟩
    let e := fun a c => (E a ((R.obj (op a)).obj c) c).symm (𝟙 _)
    have hei (a c) : E a ((R.obj (op a)).obj c) c (e a c) = 𝟙 _ :=
      (E a ((R.obj (op a)).obj c) c).apply_symm_apply _
    have he (a b c) (k : b ⟶ (R.obj (op a)).obj c) :
        E a b c ((F.obj a).map k ≫ e a c) = k := by
      rw [hb, hei, Category.comp_id]
    refine ⟨e, ?_, ?_, ?_⟩
    · intro a c b h
      refine ⟨E a b c h, (E a b c).injective (he a b c _), ?_⟩
      intro k hk
      rw [← hk, he]
    · intro a c c' g
      apply (E a ((R.obj (op a)).obj c) c').injective
      rw [he, hc, hei, Category.id_comp]
    · intro a a' f c
      apply (E a ((R.obj (op a')).obj c) c).injective
      rw [he, ha, hei, Category.id_comp]
