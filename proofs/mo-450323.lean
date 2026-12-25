import OMAStatements.S_mo_450323
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_450323
open Nat.Partrec (Code)

open Classical in
noncomputable def ev : Tm → (ℕ → ℕ) → ℕ
  | .var i, r => r i
  | .zero, _ => 0
  | .succ a, r => ev a r + 1
  | .run c _, _ => if (c.eval 0).Dom then 0 else 1
  | .refl _, _ => 0

def mem : Ty → (ℕ → ℕ) → ℕ → Prop
  | .N, _, _ => True
  | .Id _ a b, r, v => v = 0 ∧ ev a r = ev b r

theorem ev_lift (n : ℕ) (r : ℕ → ℕ) (a : Tm) :
    ev (a.lift n) r = ev a (fun j => r (j + n)) := by
  induction a <;> simp_all [Tm.lift, ev]

theorem mem_lift (n : ℕ) (r : ℕ → ℕ) (A : Ty) (v : ℕ) :
    mem (A.lift n) r v ↔ mem A (fun j => r (j + n)) v := by
  cases A <;> simp [Ty.lift, mem, ev_lift]

def Sat (G : List Ty) (r : ℕ → ℕ) : Prop :=
  ∀ i A, G[i]? = some A → mem A (fun j => r (j + (i + 1))) (r i)

def interp : Judgement → Prop
  | .ctx _ => True
  | .ty _ _ => True
  | .tm G a A => ∀ r, Sat G r → mem A r (ev a r)
  | .tyEq G A B => ∀ r, Sat G r → ∀ v, mem A r v ↔ mem B r v
  | .tmEq G a b _ => ∀ r, Sat G r → ev a r = ev b r

theorem dom_iff (c : Code) : (c.eval 0).Dom ↔ ∃ k, (Code.evaln k c 0).isSome = true := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 (Part.get_mem h)
    exact ⟨k, Option.isSome_iff_exists.2 ⟨_, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hk
    exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩

theorem sound {ext : Bool} {J : Judgement} (h : Der ext J) : interp J := by
  induction h with
  | nil => trivial
  | cons => trivial
  | nat => trivial
  | id => trivial
  | var _ hi => exact fun r hr => (mem_lift _ _ _ _).2 (hr _ _ hi)
  | zero => exact fun _ _ => trivial
  | succ => exact fun _ _ => trivial
  | run => exact fun _ _ => trivial
  | refl => exact fun _ _ => ⟨rfl, rfl⟩
  | conv _ _ h1 h2 => exact fun r hr => (h2 r hr _).1 (h1 r hr)
  | tyRefl => exact fun _ _ _ => Iff.rfl
  | tySymm _ h => exact fun r hr v => (h r hr v).symm
  | tyTrans _ _ h1 h2 => exact fun r hr v => (h1 r hr v).trans (h2 r hr v)
  | idCongr _ _ _ _ h1 h2 =>
    intro r hr v
    have e1 := h1 r hr
    have e2 := h2 r hr
    simp only [mem, e1, e2]
  | tmRefl => exact fun _ _ => rfl
  | tmSymm _ h => exact fun r hr => (h r hr).symm
  | tmTrans _ _ h1 h2 => exact fun r hr => (h1 r hr).trans (h2 r hr)
  | eqConv _ _ h _ => exact h
  | succCongr _ h => exact fun r hr => congrArg (· + 1) (h r hr)
  | runCongr => exact fun _ _ => rfl
  | reflCongr => exact fun _ _ => rfl
  | runStep => exact fun _ _ => rfl
  | runStop c k _ hk =>
    intro r _
    simp [ev, (dom_iff c).2 ⟨k, hk⟩]
  | reflection _ _ h => exact fun r hr => (h r hr).2

theorem sat_nil : Sat [] (fun _ => 0) := by
  intro i A h
  simp at h

theorem num_tm (ext : Bool) (k : ℕ) : Der ext (.tm [] (num k) .N) := by
  induction k with
  | zero => exact .zero .nil
  | succ k ih => exact .succ ih

theorem run_num (ext : Bool) (c : Code) (k : ℕ) :
    Der ext (.tmEq [] (.run c .zero) (.run c (num k)) .N) := by
  induction k with
  | zero => exact .tmRefl (.run c (.zero .nil))
  | succ k ih => exact .tmTrans ih (.runStep c (num_tm ext k))

theorem tm_iff (ext : Bool) (c : Code) :
    Der ext (.tm [] (.refl .zero) (.Id .N (.run c .zero) .zero)) ↔ (c.eval 0).Dom := by
  constructor
  · intro h
    have h2 := (sound h _ sat_nil).2
    by_contra hc
    simp [ev, hc] at h2
  · intro h
    obtain ⟨k, hk⟩ := (dom_iff c).1 h
    exact .conv (.refl (.zero .nil)) (.idCongr (.tyRefl (.nat .nil))
      (.tmSymm (.tmTrans (run_num ext c k) (.runStop c k .nil hk))) (.tmRefl (.zero .nil)))

theorem ty_iff (ext : Bool) (c : Code) :
    Der ext (.ty [] (.Id (.Id .N (.run c .zero) .zero) (.refl .zero) (.refl .zero))) ↔
      (c.eval 0).Dom := by
  rw [← tm_iff ext c]
  constructor
  · intro h
    cases h with
    | id _ h _ => exact h
  · intro h
    exact .id (.id (.nat .nil) (.run c (.zero .nil)) (.zero .nil)) h h

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_450323.main := by
  intro ext
  refine ⟨tm_iff ext, ?_, ?_, ?_⟩
  · simp only [tm_iff]
    exact ComputablePred.halting_problem 0
  · simp only [ty_iff]
    exact ComputablePred.halting_problem 0
  · intro t h
    have h2 := (sound h _ sat_nil).2
    simp [ev] at h2
