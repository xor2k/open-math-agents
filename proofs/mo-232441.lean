import OMAStatements.S_mo_232441

namespace OMA.S_mo_232441
namespace Helpers

private theorem lift_connected (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hc : IsClosedMap f) (hs : IsSurjective f) (hf : HasConnectedFibers f)
    (S : Y.Carrier → Prop) (hS : IsConnected Y S) :
    IsConnected X (preimage f S) := by
  intro A B hA hB hcover hdisj hleft hright
  refine hS (image f A) (image f B) (hc A hA) (hc B hB) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨x, hx⟩ := hs y
    have h : preimage f S x := by simpa only [preimage, hx] using hy
    rcases hcover x h with ha | hb
    · exact Or.inl ⟨x, ha, hx⟩
    · exact Or.inr ⟨x, hb, hx⟩
  · intro y hy hboth
    obtain ⟨⟨x, ha, hx⟩, ⟨z, hb, hz⟩⟩ := hboth
    have hmem : ∀ w, f w = y → preimage f S w := by
      intro w hw
      simpa only [preimage, hw] using hy
    exact hf y A B hA hB (fun w hw => hcover w (hmem w hw))
      (fun w hw => hdisj w (hmem w hw)) ⟨x, hx, ha⟩ ⟨z, hz, hb⟩
  · obtain ⟨x, hx, ha⟩ := hleft
    exact ⟨f x, hx, x, ha, rfl⟩
  · obtain ⟨x, hx, hb⟩ := hright
    exact ⟨f x, hx, x, hb, rfl⟩

private def pointSpace (α : Type) (p : α) : TopSpace where
  Carrier := α
  IsClosed := fun A => A p → ∀ x, A x
  closed_empty := fun h => h.elim
  closed_univ := fun _ _ => True.intro
  closed_union := fun _ _ hA hB h x => h.elim (fun h => Or.inl (hA h x))
    (fun h => Or.inr (hB h x))
  closed_sInter := fun _ hF hp x A hA => hF A hA (hp A hA) x

private theorem connected_at (α : Type) (p : α) (S : α → Prop) (hp : S p) :
    IsConnected (pointSpace α p) S := by
  intro A B hA hB hcover hdisj hleft hright
  rcases hcover p hp with ha | hb
  · obtain ⟨x, hx, hbx⟩ := hright
    exact hdisj x hx ⟨hA ha x, hbx⟩
  · obtain ⟨x, hx, hax⟩ := hleft
    exact hdisj x hx ⟨hax, hB hb x⟩

private theorem saturation_example :
    ∃ (X Y : TopSpace) (f : X.Carrier → Y.Carrier) (Z : X.Carrier → Prop),
      IsContinuous f ∧ IsClosedMap f ∧ IsSurjective f ∧ HasConnectedFibers f ∧
      IsConnected Y (image f Z) ∧ ¬ IsConnected X Z := by
  refine ⟨pointSpace (Option Bool) none, pointSpace Unit (), fun _ => (),
    (fun x => x ≠ none), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C _ h x
    exact h
  · intro C _ h y
    cases y
    exact h
  · intro y
    cases y
    exact ⟨none, rfl⟩
  · intro y
    cases y
    exact connected_at (Option Bool) none (fun _ => () = ()) rfl
  · apply connected_at Unit ()
    exact ⟨some false, (by intro he; cases he), rfl⟩
  · intro h
    refine h (fun x => x = some false) (fun x => x = some true)
      (by simp [pointSpace]) (by simp [pointSpace]) ?_ ?_
      ⟨some false, (by intro he; cases he), rfl⟩ ⟨some true, (by intro he; cases he), rfl⟩
    · intro x hx
      cases x with
      | none => exact (hx rfl).elim
      | some b =>
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
    · intro x _ hboth
      rcases hboth with ⟨rfl, hb⟩
      cases hb

private theorem connected_image (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hc : IsContinuous f) (S : X.Carrier → Prop) (hS : IsConnected X S) :
    IsConnected Y (image f S) := by
  intro A B hA hB hcover hdisj hleft hright
  refine hS (preimage f A) (preimage f B) (hc A hA) (hc B hB)
    (fun x hx => hcover (f x) ⟨x, hx, rfl⟩)
    (fun x hx => hdisj (f x) ⟨x, hx, rfl⟩) ?_ ?_
  · obtain ⟨y, ⟨x, hx, rfl⟩, ha⟩ := hleft
    exact ⟨x, hx, ha⟩
  · obtain ⟨y, ⟨x, hx, rfl⟩, hb⟩ := hright
    exact ⟨x, hx, hb⟩

private theorem disconnected_preimage (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hc : IsContinuous f) (hs : IsSurjective f) (S : Y.Carrier → Prop)
    (hS : ¬ IsConnected Y S) : ¬ IsConnected X (preimage f S) := by
  intro h
  apply hS
  have he : image f (preimage f S) = S := by
    funext y
    apply propext
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, hy, rfl⟩
  rw [← he]
  exact connected_image X Y f hc _ h

private theorem closed_list (Y : TopSpace) (ht : IsT1 Y) (l : List Y.Carrier) :
    Y.IsClosed (fun x => x ∈ l) := by
  induction l with
  | nil => simpa using Y.closed_empty
  | cons a l ih =>
    simpa only [List.mem_cons] using
      Y.closed_union (fun x => x = a) (fun x => x ∈ l) (ht a) ih

private theorem list_disconnected (Y : TopSpace) (ht : IsT1 Y)
    (l : List Y.Carrier) (a b : Y.Carrier)
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : ¬ IsConnected Y (listSet l) := by
  classical
  intro h
  have hc : Y.IsClosed (fun x => x ∈ l ∧ x ≠ a) := by
    simpa [List.mem_filter] using closed_list Y ht (l.filter (fun x => decide (x ≠ a)))
  refine h (fun x => x = a) (fun x => x ∈ l ∧ x ≠ a) (ht a) hc ?_ ?_
    ⟨a, ha, rfl⟩ ⟨b, hb, hb, Ne.symm hne⟩
  · intro x hx
    by_cases he : x = a
    · exact Or.inl he
    · exact Or.inr ⟨hx, he⟩
  · intro x _ hx
    exact hx.2.2 hx.1

end Helpers
end OMA.S_mo_232441

open OMA.S_mo_232441 in
theorem OMA.solution : type_of% @OMA.S_mo_232441.main := by
  refine ⟨⟨Helpers.lift_connected, Helpers.saturation_example, ?_⟩, ?_,
    ⟨Helpers.disconnected_preimage, Helpers.list_disconnected, ?_⟩,
    ⟨Helpers.connected_image, ?_⟩⟩
  · intro α β γ f g H
    refine ⟨rfl, ?_⟩
    intro hs y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, hy, rfl⟩
  · intro D hdim H hH
    exact Helpers.lift_connected D.X D.X' D.f' D.f'_closed D.f'_surj D.f'_conn_fibers
      (preimage D.g H) (D.ample_connected (D.dim_eq.symm ▸ hdim) _ (D.pullback_ample H hH))
  · intro X Y f hc hs ht l a b ha hb hne
    exact Helpers.disconnected_preimage X Y f hc hs _
      (Helpers.list_disconnected Y ht l a b ha hb hne)
  · intro X Y Z f g hfc hfm hfs hff hgc hgm hgs hgf
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro C hC
      exact hfc _ (hgc C hC)
    · intro C hC
      have he : image g (image f C) = image (fun x => g (f x)) C := by
        funext z
        apply propext
        constructor
        · rintro ⟨y, ⟨x, hx, rfl⟩, hz⟩
          exact ⟨x, hx, hz⟩
        · rintro ⟨x, hx, hz⟩
          exact ⟨f x, ⟨x, hx, rfl⟩, hz⟩
      change Z.IsClosed (image (fun x => g (f x)) C)
      rw [← he]
      exact hgm _ (hfm C hC)
    · intro z
      obtain ⟨y, hy⟩ := hgs z
      obtain ⟨x, hx⟩ := hfs y
      exact ⟨x, (congrArg g hx).trans hy⟩
    · intro z
      exact Helpers.lift_connected X Y f hfm hfs hff _ (hgf z)
