import OMAReductions.R_mo_504646_R1
import Mathlib

namespace OMA.P_mo_504646_H1

private theorem firstColor (m n : ℕ) (w : Fin m → Fin n) :
    ∃ c : Fin n → Bool, ∀ i j : Fin m, i.val + 1 = j.val →
      w i ≠ w j → (∀ k : Fin m, k < j → w k ≠ w j) → c (w i) ≠ c (w j) := by
  classical
  induction m with
  | zero =>
    exact ⟨fun _ => false, fun i => i.elim0⟩
  | succ m ih =>
    let pre : Fin m → Fin n := fun k => w k.castSucc
    let x : Fin n := w (Fin.last m)
    obtain ⟨c,hc⟩ := ih pre
    by_cases seen : ∃ k : Fin m, pre k = x
    · refine ⟨c, ?_⟩
      intro i j hij hne hj
      by_cases hlt : j.val < m
      · have hil : i.val < m := by omega
        let i' : Fin m := ⟨i.val,hil⟩
        let j' : Fin m := ⟨j.val,hlt⟩
        have hi' : i'.castSucc = i := by apply Fin.ext; rfl
        have hj' : j'.castSucc = j := by apply Fin.ext; rfl
        have hf := hc i' j' hij
        simp only [pre, hi', hj'] at hf
        apply hf hne
        intro k hk
        apply hj
        rw [← hj']
        exact hk
      · have hlast : j = Fin.last m := by apply Fin.ext; simp; omega
        obtain ⟨k,hk⟩ := seen
        exact False.elim (hj k.castSucc (by rw [hlast]; exact Fin.castSucc_lt_last k)
          (by simpa only [pre,x,hlast] using hk))
    · let d : Bool := if hm : 0 < m then !(c (pre ⟨m-1,by omega⟩)) else false
      let c' : Fin n → Bool := fun y => if y = x then d else c y
      have hagree (k : Fin m) : c' (pre k) = c (pre k) := by
        have hn : pre k ≠ x := fun h => seen ⟨k,h⟩
        simp [c',hn]
      refine ⟨c', ?_⟩
      intro i j hij hne hj
      by_cases hlt : j.val < m
      · have hil : i.val < m := by omega
        let i' : Fin m := ⟨i.val,hil⟩
        let j' : Fin m := ⟨j.val,hlt⟩
        have hi' : i'.castSucc = i := by apply Fin.ext; rfl
        have hj' : j'.castSucc = j := by apply Fin.ext; rfl
        have hf := hc i' j' hij
        simp only [pre, hi', hj'] at hf
        have hci := hagree i'
        have hcj := hagree j'
        simp only [pre, hi', hj'] at hci hcj
        rw [hci,hcj]
        apply hf hne
        intro k hk
        apply hj
        rw [← hj']
        exact hk
      · have hlast : j = Fin.last m := by apply Fin.ext; simp; omega
        have hm : 0 < m := by have h := j.isLt; omega
        let p : Fin m := ⟨m-1,by omega⟩
        have hp : p.castSucc = i := by apply Fin.ext; simp [p]; omega
        have hci := hagree p
        simp only [pre,hp] at hci
        have hx : w j = x := by simp only [x,hlast]
        rw [hci,hx]
        simp only [c', if_pos rfl]
        have hd : d = !(c (w i)) := by
          simp only [d,dif_pos hm]
          exact congrArg (fun k => !(c (w k))) hp
        rw [hd]
        cases c (w i) <;> decide

private theorem lastColor (m n : ℕ) (w : Fin m → Fin n) :
    ∃ c : Fin n → Bool, ∀ i j : Fin m, i.val + 1 = j.val →
      w i ≠ w j → (∀ k : Fin m, i < k → w k ≠ w i) → c (w i) ≠ c (w j) := by
  obtain ⟨c,hc⟩ := firstColor m n (fun k => w k.rev)
  refine ⟨c, ?_⟩
  intro i j hij hne hi
  have hrev : j.rev.val + 1 = i.rev.val := by
    simp only [Fin.val_rev]
    have h := j.isLt
    omega
  have hfirst : ∀ k : Fin m, k < i.rev → w k.rev ≠ w i := by
    intro k hk
    apply hi
    simp only [Fin.lt_def, Fin.val_rev] at hk ⊢
    have h := k.isLt
    have h' := i.isLt
    omega
  apply Ne.symm
  have hh := hc j.rev i.rev hrev
  simp only [Fin.rev_rev] at hh
  exact hh hne.symm hfirst

end OMA.P_mo_504646_H1

open OMA.P_mo_504646_H1 in
theorem OMA.solution : OMA.R_mo_504646_R1.H1 := by
  unfold OMA.R_mo_504646_R1.H1
  classical
  intro m n w
  obtain ⟨cf,hcf⟩ := firstColor m n w
  obtain ⟨cl,hcl⟩ := lastColor m n w
  let e := Fintype.equivFin (Bool × Bool)
  have he : Fintype.card (Bool × Bool) = 4 := by simp
  refine ⟨fun v => Fin.cast he (e (cf v, cl v)), ?_⟩
  intro i j hij hne hboundary hEq
  have hp : (cf (w i), cl (w i)) = (cf (w j), cl (w j)) :=
    e.injective ((Fin.cast_injective he) hEq)
  rcases hboundary with hf | hl
  · exact hcf i j hij hne hf (congrArg Prod.fst hp)
  · exact hcl i j hij hne hl (congrArg Prod.snd hp)
