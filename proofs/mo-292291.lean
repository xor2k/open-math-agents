import OMAStatements.S_mo_292291
import Mathlib.Tactic.Abel

open OMA.S_mo_292291

namespace PicProof

variable {X P : Type} [AddCommGroup P] {d : P → Int}
  {i : X → PicOne d} {j : PicOne d → X}

lemma extX (h : IsAbelJacobiIso d i j) {x y : X}
    (e : (i x).1 = (i y).1) : x = y := by
  calc
    x = j (i x) := (h.1 x).symm
    _ = j (i y) := congrArg j (Subtype.ext e)
    _ = y := h.1 y

lemma translate (hd : IsGradedPic d) (h : IsAbelJacobiIso d i j)
    (x : X) (g : PicZero d) :
    (i (picAction hd i j x g)).1 = (i x).1 + g.1 := by
  unfold picAction
  erw [h.2]

def diff (hd : IsGradedPic d) (k : X → PicOne d) (x y : X) : PicZero d :=
  ⟨(k y).1 - (k x).1, by
    have a := hd ((k y).1 - (k x).1) (k x).1
    rw [sub_add_cancel, (k y).2, (k x).2] at a
    omega⟩

lemma recover (hd : IsGradedPic d) (h : IsAbelJacobiIso d i j)
    (x : X) (g : PicZero d) :
    diff hd i x (picAction hd i j x g) = g := by
  apply Subtype.ext
  change (i (picAction hd i j x g)).1 - (i x).1 = g.1
  rw [translate hd h]
  abel

lemma reach (hd : IsGradedPic d) (h : IsAbelJacobiIso d i j)
    (x y : X) : picAction hd i j x (diff hd i x y) = y := by
  apply extX h
  rw [translate hd h]
  simp only [diff]
  abel

end PicProof

open PicProof

theorem OMA.solution : type_of% @OMA.S_mo_292291.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X P inst d hd i j h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y
      apply extX h
      rw [translate hd h]
      exact add_zero _
    · intro y g₁ g₂
      apply extX h
      rw [translate hd h, translate hd h, translate hd h]
      exact add_assoc _ _ _
    · refine ⟨fun q => (q.1, diff hd i q.1 q.2), fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
      · rintro ⟨x, g⟩
        exact Prod.ext rfl (recover hd h x g)
      · rintro ⟨x, y⟩
        exact Prod.ext rfl (reach hd h x y)
    · intro x y
      refine ⟨diff hd i x y, reach hd h x y, ?_⟩
      intro g hg
      rw [← hg, recover hd h]
    · intro act ha
      funext y g
      apply extX h
      rw [ha, translate hd h]
  · intro X₁ X₂ P₁ P₂ inst₁ inst₂ d₁ d₂ hd₁ hd₂ i₁ j₁ i₂ j₂ f F h₁ h₂ hf hc hi y g
    intro g₂
    have a : f (picAction hd₁ i₁ j₁ y g) = picAction hd₂ i₂ j₂ (f y) g₂ := by
      apply extX h₂
      rw [hi, translate hd₁ h₁, hf, translate hd₂ h₂, hi]
    exact ⟨a, Prod.ext rfl a⟩
  · intro X P inst d hd i j h e
    let op := fun x y => picAction hd i j x (diff hd i e y)
    have hop (x y : X) : (i (op x y)).1 = (i x).1 + ((i y).1 - (i e).1) :=
      translate hd h x (diff hd i e y)
    refine ⟨diff hd i e, op, fun _ => rfl, recover hd h e, reach hd h e,
      fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      apply extX h
      rw [hop]
      abel
    · intro x y
      apply extX h
      rw [hop, hop]
      abel
    · intro x y z
      apply extX h
      simp only [hop]
      abel
    · intro y
      refine ⟨picAction hd i j e (diff hd i y e), ?_⟩
      apply extX h
      rw [hop, translate hd h]
      simp only [diff]
      abel
    · intro g₁ g₂
      unfold op
      rw [recover hd h]
      apply extX h
      rw [translate hd h, translate hd h, translate hd h]
      exact (add_assoc _ _ _).symm
