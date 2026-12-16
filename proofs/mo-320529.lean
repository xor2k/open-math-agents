import OMAStatements.S_mo_320529

open OMA.S_mo_320529

namespace CechProof

private lemma faceIdx_faceIdx {n : Nat} (i j : Fin (n + 2)) (hij : i.val ≤ j.val)
    (k : Fin (n + 1)) :
    faceIdx ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (faceIdx i k) =
      faceIdx ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ (faceIdx j k) := by
  apply Fin.ext
  simp only [faceIdx]
  by_cases h1 : k.val < i.val
  · have h2 : k.val < j.val := Nat.lt_of_lt_of_le h1 hij
    have h3 : k.val < j.val + 1 := Nat.lt_trans h2 (Nat.lt_succ_self _)
    simp [h1, h2, h3]
  · by_cases h2 : k.val < j.val
    · have h3 : k.val + 1 < j.val + 1 := Nat.succ_lt_succ h2
      simp [h1, h2, h3]
    · have h3 : ¬ (k.val + 1 < j.val + 1) := by omega
      have h4 : ¬ (k.val + 1 < i.val) := by omega
      simp [h1, h2, h3, h4]

private def extraDegen {X F : Type} {p : X → F} (s : F → X) (hs : ∀ y : F, p (s y) = y)
    (n : Nat) (v : CechObj p n) : CechObj p (n + 1) :=
  ⟨fun k =>
      if h : k.val = 0 then s (cechAug v)
      else v.val ⟨k.val - 1, by omega⟩,
    fun a b => by
      have h0 : ∀ k : Fin (n + 2),
          p (if h : k.val = 0 then s (cechAug v) else v.val ⟨k.val - 1, by omega⟩) = cechAug v := by
        intro k
        by_cases hk : k.val = 0
        · simp [hk, hs]
        · simp only [hk, dite_false]
          exact v.property ⟨k.val - 1, by omega⟩ ⟨0, Nat.zero_lt_succ n⟩
      exact (h0 a).trans (h0 b).symm⟩

private def reconstructFun {X F G : Grpd} (p : GrpdFun X F) (es : EssSurj p)
    (D : DescentData p G) : GrpdFun F G where
  onObj := fun y => D.funX.onObj (es.liftObj y)
  onHom := fun {y1 y2} f =>
    D.glue (es.liftObj y1) (es.liftObj y2)
      (F.comp (F.inv (es.liftIso y2)) (F.comp f (es.liftIso y1)))
  map_id := fun y => by
    rw [F.id_comp, F.inv_comp, D.glue_id]
  map_comp := fun {x y z} g f => by
    rw [← D.glue_comp]
    simp only [F.comp_assoc]
    rw [← F.comp_assoc (es.liftIso y), F.comp_inv, F.id_comp]

end CechProof

open CechProof

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_320529.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X F p
    refine ⟨?_, ?_⟩
    · intro n i j hij v
      apply Subtype.ext
      funext k
      exact congrArg v.val (faceIdx_faceIdx i j hij k)
    intro s hs
    refine ⟨extraDegen s hs, ?_, ?_, ?_, ?_⟩
    · intro n v
      apply Subtype.ext
      funext k
      simp [cechFace, extraDegen, faceIdx]
    · intro n i v
      apply Subtype.ext
      funext k
      simp only [cechFace, extraDegen]
      by_cases hk : k.val = 0
      · have hf0 : (faceIdx ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ k).val = 0 := by
          simp [faceIdx, hk]
        simp only [hk, hf0, dite_true]
        exact congrArg s (v.property ⟨0, Nat.zero_lt_succ (n + 1)⟩ (faceIdx i ⟨0, Nat.zero_lt_succ n⟩))
      · have hfnz : (faceIdx ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ k).val ≠ 0 := by
          simp only [faceIdx]
          by_cases hlt : k.val < i.val + 1
          · simp [hlt, hk]
          · simp [hlt]
        simp only [hk, hfnz, dite_false]
        apply congrArg v.val
        apply Fin.ext
        simp only [faceIdx]
        by_cases hlt : k.val - 1 < i.val
        · have hlt' : k.val < i.val + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (k.val < i.val + 1) := by omega
          simp only [hlt, hlt', ite_false]
          omega
    · intro n i v
      apply Subtype.ext
      funext k
      simp only [cechDegen, extraDegen]
      by_cases hk : k.val = 0
      · have hd0 : (degenIdx ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ k).val = 0 := by
          simp [degenIdx, hk]
        simp only [hk, hd0, dite_true]
        exact congrArg s (v.property ⟨0, Nat.zero_lt_succ n⟩ (degenIdx i ⟨0, Nat.zero_lt_succ (n + 1)⟩))
      · have hdnz : (degenIdx ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ k).val ≠ 0 := by
          simp only [degenIdx]
          by_cases hle : k.val ≤ i.val + 1
          · simp [hle, hk]
          · simp only [hle, dite_false]
            omega
        simp only [hk, hdnz, dite_false]
        apply congrArg v.val
        apply Fin.ext
        simp only [degenIdx]
        by_cases hle : k.val - 1 ≤ i.val
        · have hle' : k.val ≤ i.val + 1 := by omega
          simp [hle, hle']
        · have hle' : ¬ (k.val ≤ i.val + 1) := by omega
          simp only [hle, hle', dite_false]
    · intro v
      simp [cechFace, extraDegen, faceIdx]
  · intro X U F p u
    let toPB : ∀ n : Nat, Pullback (cechAug (p := p) (n := n)) u → CechObj (pullbackProj p u) n :=
      fun n z =>
        ⟨fun k => ⟨(z.val.1.val k, z.val.2), (z.val.1.property k ⟨0, Nat.zero_lt_succ n⟩).trans z.property⟩,
         fun _ _ => rfl⟩
    let fromPB : ∀ n : Nat, CechObj (pullbackProj p u) n → Pullback (cechAug (p := p) (n := n)) u :=
      fun n w =>
        ⟨(⟨fun k => (w.val k).val.1,
           fun i j => ((w.val i).property.trans (congrArg u (w.property i j))).trans (w.val j).property.symm⟩,
          (w.val ⟨0, Nat.zero_lt_succ n⟩).val.2),
         (w.val ⟨0, Nat.zero_lt_succ n⟩).property⟩
    refine ⟨toPB, fromPB, ?_, ?_, ?_, ?_⟩
    · intro n z
      rfl
    · intro n w
      apply Subtype.ext
      funext k
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact w.property ⟨0, Nat.zero_lt_succ n⟩ k
    · intro n i z
      rfl
    · intro n i z
      rfl
  · intro X F G p es
    refine ⟨reconstructFun p es, ?_, ?_⟩
    · intro Φ
      refine ⟨{ app := fun y => Φ.onHom (es.liftIso y), nat := ?_ }⟩
      intro y1 y2 f
      change G.comp (Φ.onHom f) (Φ.onHom (es.liftIso y1)) =
        G.comp (Φ.onHom (es.liftIso y2))
          (Φ.onHom (F.comp (F.inv (es.liftIso y2)) (F.comp f (es.liftIso y1))))
      rw [← Φ.map_comp, ← Φ.map_comp, ← F.comp_assoc, F.comp_inv, F.id_comp]
    · intro D
      refine ⟨{ app := fun x => D.glue (es.liftObj (p.onObj x)) x (es.liftIso (p.onObj x)),
                natX := ?_, compat_glue := ?_ }⟩
      · intro x x' f
        change G.comp (D.funX.onHom f) (D.glue (es.liftObj (p.onObj x)) x (es.liftIso (p.onObj x))) =
          G.comp (D.glue (es.liftObj (p.onObj x')) x' (es.liftIso (p.onObj x')))
            (D.glue (es.liftObj (p.onObj x)) (es.liftObj (p.onObj x'))
              (F.comp (F.inv (es.liftIso (p.onObj x'))) (F.comp (p.onHom f) (es.liftIso (p.onObj x)))))
        rw [← D.glue_comp, ← F.comp_assoc, F.comp_inv, F.id_comp]
        have hnat := D.glue_nat (X.id (es.liftObj (p.onObj x))) f
          (es.liftIso (p.onObj x)) (F.comp (p.onHom f) (es.liftIso (p.onObj x)))
          (by rw [p.map_id, F.comp_id])
        rw [D.funX.map_id, G.comp_id] at hnat
        exact hnat.symm
      · intro x0 x1 γ
        change G.comp (D.glue x0 x1 γ) (D.glue (es.liftObj (p.onObj x0)) x0 (es.liftIso (p.onObj x0))) =
          G.comp (D.glue (es.liftObj (p.onObj x1)) x1 (es.liftIso (p.onObj x1)))
            (D.glue (es.liftObj (p.onObj x0)) (es.liftObj (p.onObj x1))
              (F.comp (F.inv (es.liftIso (p.onObj x1))) (F.comp γ (es.liftIso (p.onObj x0)))))
        rw [← D.glue_comp, ← D.glue_comp, ← F.comp_assoc, F.comp_inv, F.id_comp]
  · intro G H
    refine ⟨⟨{ liftObj := fun _ => (), liftIso := fun _ => G.one }⟩, ?_⟩
    intro D
    refine ⟨D.glue_id (), fun g1 g2 => D.glue_comp () () () g1 g2, ?_⟩
    let Φ : GrpdFun (deloopGrpd G) H :=
      { onObj := fun _ => D.funX.onObj ()
        onHom := fun g => D.glue () () g
        map_id := fun _ => D.glue_id ()
        map_comp := fun g f => D.glue_comp () () () f g }
    refine ⟨Φ, rfl, fun _ => rfl, ⟨?_⟩⟩
    refine { app := fun _ => H.id (D.funX.onObj ()), natX := ?_, compat_glue := ?_ }
    · intro x x' f
      cases x
      cases x'
      cases f
      exact (H.comp_id (D.funX.onHom (ptGrpd.id ()))).trans
        ((D.funX.map_id ()).trans ((D.glue_id ()).symm.trans (H.id_comp (D.glue () () G.one)).symm))
    · intro x0 x1 γ
      cases x0
      cases x1
      exact (H.comp_id (D.glue () () γ)).trans (H.id_comp (D.glue () () γ)).symm
