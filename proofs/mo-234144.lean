import OMAStatements.S_mo_234144

namespace OMA.S_mo_234144_Helper

open OMA.S_mo_234144

private def limitSSet (T : Tower) : SSet where
  obj n := { x : ∀ r, (T.stage r).obj n // ∀ r, (T.down r).fn n (x (r + 1)) = x r }
  res f x :=
    ⟨fun r => (T.stage r).res f (x.1 r),
     fun r => by
       rw [(T.down r).nat, x.2 r]⟩
  rid n x := by
    apply Subtype.ext
    funext r
    exact (T.stage r).rid n (x.1 r)
  comp g f x := by
    apply Subtype.ext
    funext r
    exact (T.stage r).comp g f (x.1 r)

private def limitProj (T : Tower) (r : Nat) : SMap (limitSSet T) (T.stage r) where
  fn _ x := x.1 r
  nat _ _ := rfl

private theorem limitCone_exists (T : Tower) :
    ∃ (L : SSet) (π : ∀ r, SMap L (T.stage r)), LimitCone T L π := by
  refine ⟨limitSSet T, limitProj T, ?_, ?_, ?_⟩
  · intro n x r
    exact x.2 r
  · intro n x hx
    exact ⟨⟨x, hx⟩, fun _ => rfl⟩
  · intro n x y h
    apply Subtype.ext
    funext r
    exact h r

private def mapHorn {X Y : SSet} (p : SMap X Y) {n : Nat} {k : Fin (n + 1)}
    (a : Horn X n k) : Horn Y n k where
  face f h := p.fn _ (a.face f h)
  nat f g h hg := by
    rw [a.nat f g h hg, p.nat]

private noncomputable def liftStep (T : Tower)
    (hf : ∀ r, KanFibration (T.down r))
    {L : SSet} {π : ∀ r, SMap L (T.stage r)} (hL : LimitCone T L π)
    {n : Nat} (hn : 0 < n) {k : Fin (n + 1)} (a : Horn L n k)
    (r : Nat) (prev : { y : (T.stage r).obj n // Fills (mapHorn (π r) a) y }) :
    { y : (T.stage (r + 1)).obj n //
      Fills (mapHorn (π (r + 1)) a) y ∧ (T.down r).fn n y = prev.1 } := by
  have hex : ∃ y, Fills (mapHorn (π (r + 1)) a) y ∧ (T.down r).fn n y = prev.1 := by
    apply hf r n hn k (mapHorn (π (r + 1)) a) prev.1
    intro m f h
    rw [prev.2 m f h]
    exact (hL.1 m (a.face f h) r).symm
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def buildFillers (T : Tower)
    (h0 : Kan (T.stage 0)) (hf : ∀ r, KanFibration (T.down r))
    {L : SSet} {π : ∀ r, SMap L (T.stage r)} (hL : LimitCone T L π)
    {n : Nat} (hn : 0 < n) {k : Fin (n + 1)} (a : Horn L n k) :
    ∀ r, { y : (T.stage r).obj n // Fills (mapHorn (π r) a) y }
  | 0 =>
    let hex := h0 n hn k (mapHorn (π 0) a)
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  | r + 1 =>
    let s := liftStep T hf hL hn a r (buildFillers T h0 hf hL hn a r)
    ⟨s.1, s.2.1⟩

private theorem buildFillers_compat (T : Tower)
    (h0 : Kan (T.stage 0)) (hf : ∀ r, KanFibration (T.down r))
    {L : SSet} {π : ∀ r, SMap L (T.stage r)} (hL : LimitCone T L π)
    {n : Nat} (hn : 0 < n) {k : Fin (n + 1)} (a : Horn L n k) (r : Nat) :
    (T.down r).fn n (buildFillers T h0 hf hL hn a (r + 1)).1 =
      (buildFillers T h0 hf hL hn a r).1 :=
  (liftStep T hf hL hn a r (buildFillers T h0 hf hL hn a r)).2.2

private theorem kan_limit (T : Tower)
    (h0 : Kan (T.stage 0)) (hf : ∀ r, KanFibration (T.down r))
    (L : SSet) (π : ∀ r, SMap L (T.stage r)) (hL : LimitCone T L π) :
    Kan L := by
  intro n hn k a
  let b := buildFillers T h0 hf hL hn a
  have hcompat : ∀ r, (T.down r).fn n (b (r + 1)).1 = (b r).1 :=
    buildFillers_compat T h0 hf hL hn a
  cases hL.2.1 n (fun r => (b r).1) hcompat with
  | intro x hx =>
    refine ⟨x, ?_⟩
    intro m f h
    apply hL.2.2 m
    intro r
    rw [(π r).nat f x, hx r]
    exact (b r).2 m f h

end OMA.S_mo_234144_Helper

theorem OMA.solution : type_of% @OMA.S_mo_234144.main := fun T =>
  ⟨OMA.S_mo_234144_Helper.limitCone_exists T,
   OMA.S_mo_234144_Helper.kan_limit T⟩
