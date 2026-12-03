import OMAStatements.S_mo_232871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    ext
    · simp [OMA.S_mo_232871.shear]
      abel
    · simp [OMA.S_mo_232871.shear]
  · intro x
    ext <;> simp [OMA.S_mo_232871.shear]
  · intro f hf
    have h0 : (OMA.S_mo_232871.shear G (0, 0)).1 = f 0 := congrArg (fun g => (g (0, 0)).1) hf
    have hu1 : (OMA.S_mo_232871.shear G (0, u)).1 = f 0 := congrArg (fun g => (g (0, u)).1) hf
    simp [OMA.S_mo_232871.shear] at h0 hu1
    have hu0 : u = 0 := by
      have : -u = 0 := hu1.trans h0.symm
      exact neg_eq_zero.mp this
    apply hu
    simp [hu0]
  · intro f hf
    have h0 : (OMA.S_mo_232871.shear G (0, 0)).1 = f 0 := congrArg (fun g => (g (0, 0)).1) hf
    have hu1 : (OMA.S_mo_232871.shear G (u, 0)).1 = f 0 := congrArg (fun g => (g (u, 0)).1) hf
    simp [OMA.S_mo_232871.shear] at h0 hu1
    exact hu (hu1.trans h0.symm)
