import OMAStatements.S_mo_488011

namespace OMA.S_mo_488011.Proof

private theorem general (S : StableCat) (T : ThomSystem S) (r : Int)
    (F : MadsenTillmannFamily T r) (d : Nat) :
    S.DistTri (S.shift (-r) (MT F d)) (MT F (d + 1)) (T.suspInf (F.B (d + 1))) ∧
    S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (1 - r) (MT F d)) ∧
    S.DistTri (S.shift (r - 1) (T.suspInf (F.B (d + 1)))) (MT F d) (S.shift r (MT F (d + 1))) := by
  have h1 : S.DistTri (S.shift (-r) (MT F d)) (MT F (d + 1)) (T.suspInf (F.B (d + 1))) := by
    have h0 := F.sphere_thom_tri d (T.negB (F.gamma (d + 1)))
    rw [F.pull_neg_gamma, T.Th_triv, T.add_neg_zero, T.Th_zero] at h0
    exact h0
  have h2 : S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (1 - r) (MT F d)) := by
    have h := S.rot_right h1
    rw [S.shift_add] at h
    have heq : (1 : Int) + -r = 1 - r := by omega
    rw [heq] at h
    exact h
  have h3 : S.DistTri (S.shift (r - 1) (T.suspInf (F.B (d + 1)))) (MT F d)
      (S.shift r (MT F (d + 1))) := by
    have h := S.shift_tri r (S.rot_left h1)
    rw [S.shift_add, S.shift_add] at h
    have heq1 : r + (-1 : Int) = r - 1 := by omega
    have heq2 : r + -r = 0 := by omega
    rw [heq1, heq2, S.shift_zero] at h
    exact h
  exact ⟨h1, h2, h3⟩

end OMA.S_mo_488011.Proof

theorem OMA.solution : type_of% @OMA.S_mo_488011.main := by
  refine ⟨OMA.S_mo_488011.Proof.general, ?_, ?_, ?_⟩
  · intro S T F d
    obtain ⟨_, h2, h3⟩ := OMA.S_mo_488011.Proof.general S T 1 F d
    have h0 : (1 : Int) - 1 = 0 := rfl
    rw [h0, S.shift_zero] at h2 h3
    exact ⟨h2, h3⟩
  · intro S T F d
    obtain ⟨_, h2, h3⟩ := OMA.S_mo_488011.Proof.general S T 2 F d
    have h1 : (1 : Int) - 2 = -1 := rfl
    have h2' : (2 : Int) - 1 = 1 := rfl
    rw [h1] at h2
    rw [h2'] at h3
    exact ⟨h2, h3⟩
  · intro S T F d
    obtain ⟨_, h2, h3⟩ := OMA.S_mo_488011.Proof.general S T 4 F d
    have h1 : (1 : Int) - 4 = -3 := rfl
    have h2' : (4 : Int) - 1 = 3 := rfl
    rw [h1] at h2
    rw [h2'] at h3
    exact ⟨h2, h3⟩
