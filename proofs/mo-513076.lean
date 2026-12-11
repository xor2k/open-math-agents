import OMAStatements.S_mo_513076

namespace OMA.Mo513076Helper

open OMA.S_mo_513076

private theorem closed_imp_locallyClosed (X : TopSpace) (S : X.carrier → Prop)
    (hS : IsClosed X S) : IsLocallyClosed X S :=
  ⟨fun _ => True, S, X.isOpen_univ, hS, fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩

private theorem locallyClosed_iff_open_nbhd (X : TopSpace) (S : X.carrier → Prop) :
    IsLocallyClosed X S ↔
      ∃ W : X.carrier → Prop,
        X.IsOpen W ∧ (∀ x, S x → W x) ∧ X.IsOpen (fun x => W x ∧ ¬ S x) := by
  constructor
  · intro ⟨U, C, hU, hC, hEq⟩
    refine ⟨U, hU, fun x hx => ((hEq x).mp hx).1, ?_⟩
    have hfun : (fun x => U x ∧ ¬ S x) = (fun x => U x ∧ ¬ C x) := by
      funext x
      apply propext
      constructor
      · intro ⟨hu, hns⟩
        exact ⟨hu, fun hc => hns ((hEq x).mpr ⟨hu, hc⟩)⟩
      · intro ⟨hu, hnc⟩
        exact ⟨hu, fun hs => hnc ((hEq x).mp hs).2⟩
    rw [hfun]
    exact X.isOpen_inter U (fun x => ¬ C x) hU hC
  · intro ⟨W, hW, hSW, hWS⟩
    refine ⟨W, fun x => ¬ (W x ∧ ¬ S x), hW, ?_, ?_⟩
    · show X.IsOpen (fun x => ¬ ¬ (W x ∧ ¬ S x))
      have hfun : (fun x => ¬ ¬ (W x ∧ ¬ S x)) = (fun x => W x ∧ ¬ S x) := by
        funext x
        exact propext Classical.not_not
      rw [hfun]
      exact hWS
    · intro x
      constructor
      · intro hs
        exact ⟨hSW x hs, fun ⟨_, hns⟩ => hns hs⟩
      · intro ⟨hw, hn⟩
        exact Classical.byContradiction (fun hns => hn ⟨hw, hns⟩)

private theorem locallyClosed_of_open_cover (X : TopSpace) (S : X.carrier → Prop)
    (ι : Type) (W : ι → X.carrier → Prop)
    (hW : ∀ i, X.IsOpen (W i))
    (hcov : ∀ x, S x → ∃ i, W i x)
    (hdiff : ∀ i, X.IsOpen (fun x => W i x ∧ ¬ S x)) :
    IsLocallyClosed X S := by
  rw [locallyClosed_iff_open_nbhd]
  refine ⟨fun x => ∃ i, W i x, ?_, hcov, ?_⟩
  · have hU := X.isOpen_sUnion (fun U => ∃ i, U = W i) (fun U ⟨i, hi⟩ => hi ▸ hW i)
    have hfun : (fun x => ∃ U, (∃ i, U = W i) ∧ U x) = (fun x => ∃ i, W i x) := by
      funext x
      apply propext
      constructor
      · intro ⟨U, ⟨i, hi⟩, hx⟩
        exact ⟨i, hi ▸ hx⟩
      · intro ⟨i, hx⟩
        exact ⟨W i, ⟨i, rfl⟩, hx⟩
    rw [← hfun]
    exact hU
  · have hD := X.isOpen_sUnion (fun U => ∃ i, U = fun x => W i x ∧ ¬ S x)
      (fun U ⟨i, hi⟩ => hi ▸ hdiff i)
    have hfun : (fun x => ∃ U, (∃ i, U = fun y => W i y ∧ ¬ S y) ∧ U x) =
        (fun x => (∃ i, W i x) ∧ ¬ S x) := by
      funext x
      apply propext
      constructor
      · intro ⟨U, ⟨i, hi⟩, hx⟩
        have hxi : W i x ∧ ¬ S x := Eq.mp (congrFun hi x) hx
        exact ⟨⟨i, hxi.1⟩, hxi.2⟩
      · intro ⟨⟨i, hwi⟩, hns⟩
        exact ⟨fun y => W i y ∧ ¬ S y, ⟨i, rfl⟩, ⟨hwi, hns⟩⟩
    rw [← hfun]
    exact hD

private theorem locallyClosed_preimage (X Y : TopSpace) (f : ContMap X Y)
    (T : Y.carrier → Prop) (hT : IsLocallyClosed Y T) :
    IsLocallyClosed X (fun x => T (f.fn x)) := by
  rcases hT with ⟨U, C, hU, hC, hEq⟩
  exact ⟨fun x => U (f.fn x), fun x => C (f.fn x),
    f.isOpen_preimage U hU, f.isOpen_preimage (fun y => ¬ C y) hC, fun x => hEq (f.fn x)⟩

private theorem bool_true_ne_false : true ≠ false := by decide

private def discreteTop (α : Type) : TopSpace where
  carrier := α
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_empty := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

private def diagRel (p : Bool × Bool) : Prop := p.1 = p.2

private def witnessSep : AlgSpacePres where
  U := discreteTop Bool
  UxU := discreteTop (Bool × Bool)
  carrier_eq := rfl
  rel := diagRel
  rel_refl := fun _ => rfl
  rel_symm := fun _ _ h => h.symm
  rel_trans := fun _ _ _ h1 h2 => h1.trans h2
  slice_open := fun _ _ _ => trivial

private def twoOriginUxU : TopSpace where
  carrier := Bool × Bool
  IsOpen := fun S => (∀ p, ¬ S p) ∨ (∀ p : Bool × Bool, p.1 = p.2 → S p)
  isOpen_univ := Or.inr (fun _ _ => trivial)
  isOpen_empty := Or.inl (fun _ h => h)
  isOpen_inter := fun U V hU hV => by
    rcases hU with hU | hU
    · exact Or.inl (fun p hp => hU p hp.1)
    · rcases hV with hV | hV
      · exact Or.inl (fun p hp => hV p hp.2)
      · exact Or.inr (fun p hp => ⟨hU p hp, hV p hp⟩)
  isOpen_sUnion := fun F hF => by
    by_cases hne : ∃ U, F U ∧ ∃ p, U p
    · rcases hne with ⟨U, hFU, p, hp⟩
      rcases hF U hFU with hU | hU
      · exact False.elim (hU p hp)
      · exact Or.inr (fun q hq => ⟨U, hFU, hU q hq⟩)
    · exact Or.inl (fun p ⟨U, hFU, hp⟩ => hne ⟨U, hFU, p, hp⟩)

private def witnessLocSepNotSep : AlgSpacePres where
  U := discreteTop Bool
  UxU := twoOriginUxU
  carrier_eq := rfl
  rel := diagRel
  rel_refl := fun _ => rfl
  rel_symm := fun _ _ h => h.symm
  rel_trans := fun _ _ _ h1 h2 => h1.trans h2
  slice_open := fun _ _ _ => trivial

private def indiscreteTop (α : Type) : TopSpace where
  carrier := α
  IsOpen := fun S => ∀ p q, S p ↔ S q
  isOpen_univ := fun _ _ => Iff.rfl
  isOpen_empty := fun _ _ => Iff.rfl
  isOpen_inter := fun _ _ hU hV p q =>
    ⟨fun ⟨hu, hv⟩ => ⟨(hU p q).mp hu, (hV p q).mp hv⟩,
     fun ⟨hu, hv⟩ => ⟨(hU p q).mpr hu, (hV p q).mpr hv⟩⟩
  isOpen_sUnion := fun _ hF p q =>
    ⟨fun ⟨U, hFU, hp⟩ => ⟨U, hFU, (hF U hFU p q).mp hp⟩,
     fun ⟨U, hFU, hq⟩ => ⟨U, hFU, (hF U hFU p q).mpr hq⟩⟩

private def witnessNotLocSep : AlgSpacePres where
  U := discreteTop Bool
  UxU := indiscreteTop (Bool × Bool)
  carrier_eq := rfl
  rel := diagRel
  rel_refl := fun _ => rfl
  rel_symm := fun _ _ h => h.symm
  rel_trans := fun _ _ _ h1 h2 => h1.trans h2
  slice_open := fun _ _ _ => trivial

end OMA.Mo513076Helper

theorem OMA.solution : type_of% @OMA.S_mo_513076.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X S
    exact ⟨OMA.Mo513076Helper.closed_imp_locallyClosed X S,
      OMA.Mo513076Helper.locallyClosed_iff_open_nbhd X S,
      OMA.Mo513076Helper.locallyClosed_of_open_cover X S,
      OMA.Mo513076Helper.locallyClosed_preimage X⟩
  · intro P
    refine ⟨?_, ?_, ?_⟩
    · intro hLS x
      let s : OMA.S_mo_513076.ContMap P.U P.UxU :=
        ⟨fun y => P.carrier_eq.mpr (x, y), fun W hW => P.slice_open x W hW⟩
      exact OMA.Mo513076Helper.locallyClosed_preimage P.U P.UxU s P.rel hLS
    · intro hLS T fg
      exact OMA.Mo513076Helper.locallyClosed_preimage T P.UxU fg P.rel hLS
    · intro W C _ hC hEq hCW
      change P.UxU.IsOpen (fun p => ¬ P.rel p)
      have hfun : (fun p => ¬ P.rel p) = (fun p => ¬ C p) := by
        funext p
        apply propext
        constructor
        · intro hnr hc
          exact hnr ((hEq p).mpr ⟨hCW p hc, hc⟩)
        · intro hnc hr
          exact hnc ((hEq p).mp hr).2
      rw [hfun]
      exact hC
  · refine ⟨OMA.Mo513076Helper.witnessSep, trivial, ?_, true, false,
      OMA.Mo513076Helper.bool_true_ne_false, OMA.Mo513076Helper.bool_true_ne_false⟩
    exact OMA.Mo513076Helper.closed_imp_locallyClosed _ _ trivial
  · refine ⟨OMA.Mo513076Helper.witnessLocSepNotSep, ?_, ?_⟩
    · refine ⟨OMA.Mo513076Helper.diagRel, fun _ => True, Or.inr (fun _ h => h),
        Or.inl (fun _ h => h trivial), fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩
    · intro hsep
      rcases hsep with h | h
      · exact h (true, false) OMA.Mo513076Helper.bool_true_ne_false
      · exact h (true, true) rfl rfl
  · refine ⟨OMA.Mo513076Helper.witnessNotLocSep, ?_⟩
    intro ⟨W, C, hW, hC, hEq⟩
    have h1 := (hEq (true, true)).mp rfl
    have hW2 : W (true, false) := (hW (true, true) (true, false)).mp h1.1
    have hC2 : C (true, false) :=
      Classical.byContradiction (fun hnc => (hC (true, false) (true, true)).mp hnc h1.2)
    exact OMA.Mo513076Helper.bool_true_ne_false ((hEq (true, false)).mpr ⟨hW2, hC2⟩)
