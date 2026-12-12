import OMAStatements.S_mo_267456
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_267456

namespace LevelProof

variable {R G O A B C U V W : Type} [CommRing R]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module R U] [Module R V] [Module R W]
  {br : G → G → G} {κ : G → G → R}
  {m : O → O → O} {p : A → A → A} {q : B → B → B} {s : C → C → C}
  {α : A → A → R} {β : B → B → R} {γ : C → C → R}
  {e : O → A} {d : O → B} {i : O → C}
  {j k l : R} {P : G → A → U → U} {Q : G → B → V → V}
  {S : G → C → W → W} {F : U → V → W}

private lemma transport
    (he : IsAlgMulHom m p e) (hd : IsAlgMulHom m q d) (hi : IsAlgMulHom m s i)
    (hp : IsAffineAction br κ p α j P) (hq : IsAffineAction br κ q β k Q)
    (hs : ∀ x a u v, S x a (u + v) = S x a u + S x a v)
    (hf : IsBiLinear (R := R) F) (hw : IsWardEquiv e d i P Q S F)
    (x y : G) (a b : O) (u : U) (v : V) :
    S x (i a) (S y (i b) (F u v)) - S y (i b) (S x (i a) (F u v)) =
      S (br x y) (s (i a) (i b)) (F u v) +
      (j * κ x y * α (e a) (e b) + k * κ x y * β (d a) (d b)) • F u v := by
  have h₁ := sub_eq_iff_eq_add.mp (hp.2 x y (e a) (e b) u)
  have h₂ := sub_eq_iff_eq_add.mp (hq.2 x y (d a) (d b) v)
  rw [← hi a b]
  unfold IsWardEquiv at hw
  simp only [hw, hs, he a b, hd a b, h₁, h₂, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, add_smul]
  abel

private lemma obstruction
    (he : IsAlgMulHom m p e) (hd : IsAlgMulHom m q d) (hi : IsAlgMulHom m s i)
    (hp : IsAffineAction br κ p α j P) (hq : IsAffineAction br κ q β k Q)
    (hs : IsAffineAction br κ s γ l S)
    (hf : IsBiLinear (R := R) F) (hw : IsWardEquiv e d i P Q S F)
    (x y : G) (a b : O) (u : U) (v : V) :
    (κ x y * (l * γ (i a) (i b) - j * α (e a) (e b) - k * β (d a) (d b))) • F u v = 0 := by
  have h := transport he hd hi hp hq hs.1 hf hw x y a b u v
  rw [hs.2] at h
  rw [show κ x y * (l * γ (i a) (i b) - j * α (e a) (e b) - k * β (d a) (d b)) =
    l * κ x y * γ (i a) (i b) -
      (j * κ x y * α (e a) (e b) + k * κ x y * β (d a) (d b)) by ring,
    sub_smul, add_left_cancel h, sub_self]

private lemma identityHom (p : A → A → A) : IsAlgMulHom p p id := fun _ _ => rfl

private lemma diagonal {T : G → A → V → V} {D : G → A → W → W}
    (hp : IsAffineAction br κ p α j P) (ht : IsAffineAction br κ p α k T)
    (hd : IsAffineAction br κ p α l D) (hf : IsBiLinear (R := R) F)
    (hw : IsDiagEquiv P T D F) (x y : G) (a b : A) (u : U) (v : V) :
    ((l - (j + k)) * κ x y * α a b) • F u v = 0 := by
  have h := identityHom p
  rw [show (l - (j + k)) * κ x y * α a b =
    κ x y * (l * α a b - j * α a b - k * α a b) by ring]
  exact obstruction h h h hp ht hd hf hw x y a b u v

end LevelProof

open LevelProof

theorem OMA.solution : type_of% @OMA.S_mo_267456.main := by
  intro R G _ br κ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A U V W _ _ _ _ _ _ p α j k l P Q S F hp hq hs hf hw
    have H := diagonal hp hq hs hf hw
    refine ⟨H, ?_⟩
    intro x y a b u v h₁ h₂
    have h := h₂ _ (H x y a b u v)
    rwa [mul_assoc, h₁, mul_one, sub_eq_zero] at h
  · intro A U V W _ _ _ _ _ _ p α j k P Q S F hp hq hs hf hw x y a b u v
    have h := identityHom p
    rw [add_mul, add_mul]
    exact transport h h h hp hq (S := S) hs hf hw x y a b u v
  · intro O A B C U V W _ _ _ _ _ _ m p q s α β γ e d i j k l P Q S F
    exact fun he hd hi hp hq hs hf hw => obstruction he hd hi hp hq hs hf hw
  · intro O A B C U V W _ _ _ _ _ _ m p q s α β γ e d i j k l P Q S F
          he hd hi hp hq hs hf hw ha hb hx hv
    obtain ⟨a, b, a₁, a₂, a₃⟩ := ha
    obtain ⟨c, t, b₁, b₂, b₃⟩ := hb
    obtain ⟨x, y, hxy⟩ := hx
    obtain ⟨u, v, huv⟩ := hv
    have H := obstruction he hd hi hp hq hs hf hw x y
    have h₁ := huv _ (H a b u v)
    have h₂ := huv _ (H c t u v)
    simp only [hxy, a₁, a₂, a₃, one_mul, mul_one, mul_zero, sub_zero, sub_eq_zero] at h₁
    simp only [hxy, b₁, b₂, b₃, one_mul, mul_one, mul_zero, sub_zero, sub_eq_zero] at h₂
    exact ⟨h₁.symm, h₂.symm, h₁.symm.trans h₂⟩
  · intro O A B C e d i α β γ k h x y a b
    rw [h a b]
    ring
  · intro A O B C D U V W Z _ _ _ _ _ _ _ _ p α m q r s β γ δ e d i k l n
          P Q S X Y T F H hp hq hs hf hw ha hv he hd hi hX hY hT hH hW hb hx hz
    obtain ⟨x, y, a, b, hab⟩ := ha
    obtain ⟨u, v, huv⟩ := hv
    have ht := huv _ (diagonal hp hq hs hf hw x y a b u v)
    rw [mul_assoc, hab, mul_one, sub_eq_zero] at ht
    obtain ⟨f, g, h₁, h₂, h₃⟩ := hb
    obtain ⟨z, w, hzw⟩ := hx
    obtain ⟨u', v', hfaith⟩ := hz
    have h := hfaith _ (obstruction he hd hi hX hY hT hH hW z w f g u' v')
    simp only [hzw, h₁, h₂, h₃, one_mul, mul_one, mul_zero, sub_zero, sub_eq_zero] at h
    refine ⟨ht, h, ?_, ?_⟩
    · rw [ht, h, add_sub_cancel_right]
    · rw [ht, h, ← sub_eq_zero, add_sub_cancel_right]
