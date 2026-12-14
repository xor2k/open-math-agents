import OMAStatements.S_mo_483928
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_483928

namespace PinchProof

private theorem homZero {M N : AbGroup} (f : AbHom M N) :
    f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  have e := congrArg (N.add (N.neg (f.toFun M.zero))) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at e
  exact e.symm

private def four := zmodAbGroup 4 (by decide)

private def twice : AbHom four four where
  toFun x := four.add x x
  map_add := by
    intro a b
    change Fin 4 at a b
    apply Fin.ext
    change ((a.val + b.val) % 4 + (a.val + b.val) % 4) % 4 =
      ((a.val + a.val) % 4 + (b.val + b.val) % 4) % 4
    omega

private def filtered : FilteredAbGroup where
  grp := four
  level := 2
  mem
    | 0, x => x = four.zero
    | 1, x => twice.toFun x = four.zero
    | 2, _ => True
    | _ + 3, _ => False
  mem_bottom _ h := h
  mem_top _ := trivial

private theorem lowers : LowersFiltration filtered filtered twice := by
  intro p
  match p with
  | 0 => exact fun _ h => h
  | 1 =>
    have h : ∀ x : Fin 4, twice.toFun (twice.toFun x) = four.zero := by
      intro x
      apply Fin.ext
      change ((x.val + x.val) % 4 + (x.val + x.val) % 4) % 4 = 0
      omega
    exact fun x _ => h x
  | _ + 2 => exact fun _ h => False.elim h

end PinchProof

open PinchProof

theorem OMA.solution : type_of% @OMA.S_mo_483928.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro C D φ k
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, rfl⟩ := hz
      exact C.d_comp_d k w
    · intro z hz
      unfold IsCycle at *
      rw [φ.comm, hz, homZero]
    · intro z hz
      obtain ⟨w, rfl⟩ := hz
      exact ⟨(φ.f (k + 2)).toFun w, φ.comm (k + 1) w⟩
  · intro C D φ k ht hf z hz
    obtain ⟨m, hm, he⟩ := hz
    refine ⟨1, Nat.le_refl _, ?_⟩
    rw [nsmul, nsmul, (D.obj (k + 1)).zero_add]
    exact hf z (ht m hm _ he)
  · intro k
    match k with
    | 0 => exact fun _ _ => ⟨(0 : Int), rfl⟩
    | 1 =>
      intro z hz
      refine ⟨PUnit.unit, ?_⟩
      change Int at z
      change z + z = 0 at hz
      change (0 : Int) = z
      omega
    | _ + 2 => exact fun _ _ => ⟨PUnit.unit, rfl⟩
  · intro h
    obtain ⟨w, hw⟩ := h (1 : Fin 2) (by rfl)
    exact (by decide : (0 : Fin 2) ≠ 1) hw
  · refine ⟨rfl, ?_⟩
    intro h
    obtain ⟨w, hw⟩ := h
    exact (by decide : (0 : Fin 2) ≠ 1) hw
  · intro y
    have h : ∀ x : Fin 2, z2Group.add x x = z2Group.zero := by
      intro x
      apply Fin.ext
      change (x.val + x.val) % 2 = 0
      omega
    exact ⟨y, h y, rfl, fun _ e => e⟩
  · intro A F h x
    have step : ∀ n p : Nat, A.mem (p + n) x → A.mem p (iterEndo F n x) := by
      intro n
      induction n with
      | zero => exact fun _ hx => hx
      | succ n ih =>
        intro p hx
        apply h p
        apply ih (p + 1)
        rw [Nat.add_right_comm p 1 n]
        exact hx
    apply A.mem_bottom
    apply step
    rw [Nat.zero_add]
    exact A.mem_top x
  · exact ⟨filtered, twice, rfl, lowers, (1 : Fin 4), by
      change (2 : Fin 4) ≠ 0
      decide⟩
