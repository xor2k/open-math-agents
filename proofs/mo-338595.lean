import OMAStatements.S_mo_338595
open OMA.S_mo_338595
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_338595.main := by
  classical
  intro X _ G _ P Q o connected p q hol
  let path (y : X) : o ⟶ y := Classical.choice (connected y)
  let pc (y : X) : G ≃ P.F y :=
    Equiv.ofBijective (P.act (P.move (path y) p)) (P.principal (P.move (path y) p))
  let qc (y : X) : G ≃ Q.F y :=
    Equiv.ofBijective (Q.act (Q.move (path y) q)) (Q.principal (Q.move (path y) q))
  let e (y : X) : P.F y ≃ Q.F y := (pc y).symm.trans (qc y)
  have spec (y : X) (g : G) :
      e y (P.act (P.move (path y) p) g) = Q.act (Q.move (path y) q) g := by
    change qc y ((pc y).symm (pc y g)) = qc y g
    rw [Equiv.symm_apply_apply]
  have specAny (y : X) (s : o ⟶ y) (g : G) :
      e y (P.act (P.move s p) g) = Q.act (Q.move s q) g := by
    let l : o ⟶ o := s ≫ Groupoid.inv (path y)
    have hl : l ≫ path y = s := by
      dsimp [l]
      simp [Category.assoc]
    obtain ⟨k, hp⟩ := (P.principal p).2 (P.move l p)
    have hq := (hol l k).mp hp.symm
    have hp' : P.move s p = P.act (P.move (path y) p) k := by
      rw [← hl, P.comp, ← hp, P.equivariant]
    have hq' : Q.move s q = Q.act (Q.move (path y) q) k := by
      rw [← hl, Q.comp, hq, Q.equivariant]
    rw [hp', hq', P.assoc, Q.assoc, spec]
  refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [P.ident, Q.ident, P.unit, Q.unit] using specAny o (𝟙 o) 1
  · intro y b g
    obtain ⟨k, rfl⟩ := (P.principal (P.move (path y) p)).2 b
    simp only [P.assoc, spec, Q.assoc]
  · intro x y a b
    obtain ⟨k, rfl⟩ := (P.principal (P.move (path x) p)).2 b
    calc
      e y (P.move a (P.act (P.move (path x) p) k)) =
          e y (P.act (P.move (path x ≫ a) p) k) := by
            rw [P.equivariant, P.comp]
      _ = Q.act (Q.move (path x ≫ a) q) k := specAny y (path x ≫ a) k
      _ = Q.move a (e x (P.act (P.move (path x) p) k)) := by
        rw [Q.comp, spec, Q.equivariant]
  · intro f hf
    funext y
    apply Equiv.ext
    intro b
    obtain ⟨k, rfl⟩ := (P.principal (P.move (path y) p)).2 b
    rw [hf.2.1 y, hf.2.2 o y, hf.1, spec]
