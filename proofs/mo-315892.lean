import OMAStatements.S_mo_315892
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_315892

namespace PairingProof

variable {ℓ g : ℕ} [Fact ℓ.Prime]
abbrev V (g ℓ : ℕ) := Fin (2 * g) → ZMod ℓ

lemma standard (g ℓ : ℕ) [Fact ℓ.Prime] :
    IsWeilPairing g ℓ (stdWeil g ℓ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [stdWeil, vAdd, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  · intro c x y
    simp only [stdWeil, vSmul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  · intro x y z
    simp only [stdWeil, vAdd, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  · intro c x y
    simp only [stdWeil, vSmul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  · intro x
    apply Finset.sum_eq_zero
    intros
    ring
  · intro x hx
    by_contra! h
    apply hx
    funext i
    let k : Fin g := ⟨i.val / 2, by omega⟩
    have hk : k.val = i.val / 2 := rfl
    have test (a b : ZMod ℓ) :
        x ⟨2 * k.val, by omega⟩ * b - x ⟨2 * k.val + 1, by omega⟩ * a = 0 := by
      let y : V g ℓ := fun j =>
        if j.val = 2 * k.val then a else if j.val = 2 * k.val + 1 then b else 0
      have hy := h y
      unfold stdWeil at hy
      rw [Finset.sum_eq_single k] at hy
      · simpa [y] using hy
      · intro j _ hj
        have hn : j.val ≠ k.val := fun e => hj (Fin.ext e)
        simp [y, show 2 * j.val ≠ 2 * k.val by omega,
          show 2 * j.val + 1 ≠ 2 * k.val by omega,
          show 2 * j.val ≠ 2 * k.val + 1 by omega]
      · simp
    rcases show i = (⟨2 * k.val, by omega⟩ : Fin (2*g)) ∨
        i = (⟨2 * k.val + 1, by omega⟩ : Fin (2*g)) by simp only [Fin.ext_iff]; omega with hi | hi
    · rw [hi]
      simpa using test 0 1
    · rw [hi]
      simpa using test 1 0

variable {w : V g ℓ → V g ℓ → ZMod ℓ} {P Q : V g ℓ}

lemma unitPair (hw : IsWeilPairing g ℓ w) (hp : P ≠ 0) : ∃ R, w P R = 1 := by
  obtain ⟨R, hr⟩ := hw.2.2.2.2.2 P hp
  exact ⟨vSmul (w P R)⁻¹ R, (hw.2.2.2.1 _ _ _).trans (inv_mul_cancel₀ hr)⟩

lemma firstNe (h : LinIndep2 P Q) : P ≠ 0 := by
  intro e
  exact one_ne_zero (h 1 0 (by funext i; simp [vAdd, vSmul, e])).1

lemma uniqueCoeffs (h : LinIndep2 P Q) (a b c d : ZMod ℓ)
    (e : vAdd (vSmul a P) (vSmul b Q) = vAdd (vSmul c P) (vSmul d Q)) :
    a = c ∧ b = d := by
  suffices t : a - c = 0 ∧ b - d = 0 by simpa [sub_eq_zero] using t
  apply h
  funext i
  have he := congrFun e i
  simp only [vAdd, vSmul, Pi.zero_apply] at *
  rw [show (a-c)*P i + (b-d)*Q i = (a*P i+b*Q i)-(c*P i+d*Q i) by ring, he, sub_self]

lemma vanishes (hw : IsWeilPairing g ℓ w) (e : w P Q = 0)
    (u : V g ℓ) (hu : u ∈ span2 P Q) (v : V g ℓ) (hv : v ∈ span2 P Q) :
    w u v = 0 := by
  obtain ⟨l, s, r, t, alt, _⟩ := hw
  have rev := alt (vAdd P Q)
  simp only [l, r, alt, e, zero_add, add_zero] at rev
  obtain ⟨a,b,rfl⟩ := hu
  obtain ⟨c,d,rfl⟩ := hv
  simp only [l,s,r,t,alt,e,rev,mul_zero,add_zero]

lemma changePair (hw : IsWeilPairing g ℓ w) (h : LinIndep2 P Q) :
    ∃ B, IsWeilPairing g ℓ B ∧ B P Q = 1 := by
  obtain ⟨R, hr⟩ := unitPair hw (firstNe h)
  obtain ⟨l,s,r,t,alt,nd⟩ := hw
  by_cases e : w P Q = 0
  · have hi : ∃ i, Q i - w Q R * P i ≠ 0 := by
      by_contra! hz
      apply one_ne_zero (h (-(w Q R)) 1 ?_).2
      funext i
      simpa [vAdd, vSmul, sub_eq_add_neg, add_comm] using hz i
    obtain ⟨i, hi⟩ := hi
    let f := fun x : V g ℓ =>
      (x i - w x R * P i - w P x * R i) * (Q i - w Q R * P i)⁻¹
    have fa (x y) : f (vAdd x y) = f x + f y := by
      simp only [f, l, r]
      unfold vAdd
      ring
    have fs (c x) : f (vSmul c x) = c * f x := by
      simp only [f, s, t]
      unfold vSmul
      ring
    have fr : f R = 0 := by simp [f, alt, hr]
    have fp : f P = 0 := by simp [f, alt, hr]
    have fq : f Q = 1 := by simpa [f, e] using mul_inv_cancel₀ hi
    let T := fun x => vAdd x (vSmul (f x) R)
    have ta (x y) : T (vAdd x y) = vAdd (T x) (T y) := by
      simp only [T, fa]
      funext j
      simp only [vAdd, vSmul]
      ring
    have ts (c x) : T (vSmul c x) = vSmul c (T x) := by
      simp only [T, fs]
      funext j
      simp only [vAdd, vSmul]
      ring
    have inj : Function.Injective T := by
      intro x y he
      have hf := congrArg f he
      simp only [T, fa, fs, fr, mul_zero, add_zero] at hf
      funext j
      have hj := congrFun he j
      simp only [T, vAdd, vSmul, hf] at hj
      exact add_right_cancel hj
    refine ⟨fun x y => w (T x) (T y), ⟨?_, ?_, ?_, ?_, fun x => alt _, ?_⟩, ?_⟩
    · intros
      dsimp only
      rw [ta, l]
    · intros
      dsimp only
      rw [ts, s]
    · intros
      dsimp only
      rw [ta, r]
    · intros
      dsimp only
      rw [ts, t]
    · intro x hx
      have z : T 0 = 0 := by
        have zero (u : V g ℓ) : vSmul 0 u = 0 := by funext j; simp [vSmul]
        simpa only [zero] using ts 0 P
      obtain ⟨y,hy⟩ := nd (T x) (fun he => hx (inj (he.trans z.symm)))
      obtain ⟨u, rfl⟩ := (Finite.injective_iff_surjective.mp inj) y
      exact ⟨u,hy⟩
    · simp only [T, l, s, r, t, fp, fq, e, hr, zero_mul, one_mul, zero_add, add_zero]
  · refine ⟨fun x y => (w P Q)⁻¹ * w x y, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, inv_mul_cancel₀ e⟩
    · intros
      dsimp only
      rw [l, mul_add]
    · intros
      dsimp only
      rw [s, mul_left_comm]
    · intros
      dsimp only
      rw [r, mul_add]
    · intros
      dsimp only
      rw [t, mul_left_comm]
    · intro x
      dsimp only
      rw [alt, mul_zero]
    · intro x hx
      obtain ⟨y, hy⟩ := nd x hx
      exact ⟨y, mul_ne_zero (inv_ne_zero e) hy⟩

lemma leftMem (P Q : V g ℓ) : P ∈ span2 P Q :=
  ⟨1, 0, by funext i; simp [vAdd, vSmul]⟩

end PairingProof

open PairingProof

theorem OMA.solution : type_of% @OMA.S_mo_315892.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ _ g
    exact ⟨standard g ℓ, fun _ hp => unitPair (standard g ℓ) hp⟩
  · intro ℓ _ g w hw P Q h
    refine ⟨uniqueCoeffs h, ?_, ?_⟩
    · rintro ⟨u,hu,v,hv,hn⟩ e
      exact hn (vanishes hw e u hu v hv)
    · intro hn
      exact ⟨P, leftMem P Q, Q, ⟨0, 1, by funext i; simp [vAdd, vSmul]⟩, hn⟩
  · intro ℓ _ w hw P Q h e
    let F : ZMod ℓ × ZMod ℓ → V 1 ℓ := fun p => vAdd (vSmul p.1 P) (vSmul p.2 Q)
    have inj : Function.Injective F := by
      intro a b hab
      exact Prod.ext (uniqueCoeffs h _ _ _ _ hab).1 (uniqueCoeffs h _ _ _ _ hab).2
    have bij : Function.Bijective F := by
      apply (Fintype.bijective_iff_injective_and_card F).mpr
      exact ⟨inj, by simp [V, Fintype.card_fun, pow_two]⟩
    obtain ⟨v,hv⟩ := hw.2.2.2.2.2 P (firstNe h)
    obtain ⟨p,hp⟩ := bij.2 v
    exact hv (vanishes hw e P (leftMem P Q) v ⟨p.1,p.2,hp.symm⟩)
  · intro ℓ _ g hg
    let P : V g ℓ := fun i => if i.val = 0 then 1 else 0
    let Q : V g ℓ := fun i => if i.val = 2 then 1 else 0
    refine ⟨P, Q, ?_, ?_⟩
    · intro a b he
      constructor
      · simpa [P, Q, vAdd, vSmul] using congrFun he ⟨0, by omega⟩
      · simpa [P, Q, vAdd, vSmul] using congrFun he ⟨2, by omega⟩
    · have he : stdWeil g ℓ P Q = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp [P, Q, show 2 * k.val + 1 ≠ 2 by omega]
      intro m u hu v hv
      rw [vanishes (standard g ℓ) he u hu v hv, mul_zero]
  · intro ℓ _ g _ P Q h
    exact changePair (standard g ℓ) h
