import OMAStatements.S_mo_344133
import Mathlib

open OMA.S_mo_344133

theorem OMA.solution : type_of% @OMA.S_mo_344133.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Pushout uniqueness up to group isomorphism
    intro H G1 G2 P Q _ _ _ _ _ f1 f2 i1 i2 j1 j2 hP hQ
    obtain ⟨u, ⟨hu1, hu2⟩, _⟩ := hP.2 Q j1 j2 hQ.1
    obtain ⟨v, ⟨hv1, hv2⟩, _⟩ := hQ.2 P i1 i2 hP.1
    obtain ⟨_, _, hPu⟩ := hP.2 P i1 i2 hP.1
    obtain ⟨_, _, hQu⟩ := hQ.2 Q j1 j2 hQ.1
    have hvu : v.comp u = MonoidHom.id P := by
      have h1 : (v.comp u).comp i1 = i1 := by rw [MonoidHom.comp_assoc, hu1, hv1]
      have h2 : (v.comp u).comp i2 = i2 := by rw [MonoidHom.comp_assoc, hu2, hv2]
      exact (hPu (v.comp u) ⟨h1, h2⟩).trans (hPu (MonoidHom.id P) ⟨rfl, rfl⟩).symm
    have huv : u.comp v = MonoidHom.id Q := by
      have h1 : (u.comp v).comp j1 = j1 := by rw [MonoidHom.comp_assoc, hv1, hu1]
      have h2 : (u.comp v).comp j2 = j2 := by rw [MonoidHom.comp_assoc, hv2, hu2]
      exact (hQu (u.comp v) ⟨h1, h2⟩).trans (hQu (MonoidHom.id Q) ⟨rfl, rfl⟩).symm
    let e : P ≃* Q := {
      toFun := u
      invFun := v
      left_inv := fun x => congr_arg (fun f : P →* P => f x) hvu
      right_inv := fun y => congr_arg (fun f : Q →* Q => f y) huv
      map_mul' := u.map_mul
    }
    exact ⟨e, hu1, hu2⟩
  · -- (2) Trivial splitting when f1 : H ~= G1
    intro H G1 G2 _ _ _ f1 f2
    refine ⟨by ext h; simp, fun T _ g1 g2 hcomm => ?_⟩
    refine ⟨g2, ⟨?_, rfl⟩, fun u ⟨_, hu2⟩ => hu2⟩
    ext x
    have := congr_arg (fun f : H →* T => f (f1.symm x)) hcomm
    simpa using this.symm
  · -- (3) Free group F_2 non-trivial, non-abelian, surjects onto Z x Z
    dsimp only
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    have ha : a ≠ 1 := fun h => by
      have := congr_arg (FreeGroup.lift (fun i : Fin 2 => if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1)) h
      simp [a] at this
    have hb : b ≠ 1 := fun h => by
      have := congr_arg (FreeGroup.lift (fun i : Fin 2 => if i = 1 then Multiplicative.ofAdd (1 : ℤ) else 1)) h
      simp [b] at this
    have hnab : a * b ≠ b * a := fun h => by
      let swap : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let rot : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      let φ := FreeGroup.lift (fun i : Fin 2 => if i = 0 then swap else rot)
      have := congr_arg (fun p : Equiv.Perm (Fin 3) => p 0) (congr_arg φ h)
      simp [φ, a, b, swap, rot, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at this
    have hsurj : Function.Surjective (FreeGroup.lift (fun i : Fin 2 =>
        if i = 0 then (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ))
        else ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)))) := by
      rintro ⟨x, y⟩
      refine ⟨a ^ (Multiplicative.toAdd x) * b ^ (Multiplicative.toAdd y), ?_⟩
      simp [map_mul, map_zpow, a, b]
      exact ⟨by rw [← ofAdd_zsmul]; simp, by rw [← ofAdd_zsmul]; simp⟩
    exact ⟨ha, hb, hnab, hsurj⟩
  · -- (4) Mayer-Vietoris Euler splitting
    intro χY χY1 χY2 χX h h0; omega
