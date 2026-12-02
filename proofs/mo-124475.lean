import OMAStatements.S_mo_124475
import Mathlib

namespace OMA.S_mo_124475.Aux

def gen (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range n).flatMap (fun x => (gen n k).map (x :: ·))

theorem mem_gen (n : ℕ) : ∀ (a : List ℕ), (∀ x ∈ a, x < n) → a ∈ gen n a.length := by
  intro a
  induction a with
  | nil => intro _; simp [gen]
  | cons x t ih =>
    intro h
    simp only [List.length_cons, gen, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨x, h x (by simp), t, ih (fun y hy => h y (by simp [hy])), rfl⟩

def chk (n : ℕ) : Bool := (gen n n).all (fun a => decide (reform n a = classical n a))

theorem gen_succ (n k : ℕ) : gen n (k + 1) = (List.range n).flatMap (fun x => (gen n k).map (x :: ·)) := rfl

def P (n : ℕ) (a : List ℕ) : Bool := decide (reform n a = classical n a)

def chkP (x : ℕ) : Bool := ((gen 6 5).map (x :: ·)).all (P 6)

theorem c0 : chkP 0 = true := by decide +kernel
theorem c1 : chkP 1 = true := by decide +kernel
theorem c2 : chkP 2 = true := by decide +kernel
theorem c3 : chkP 3 = true := by decide +kernel
theorem c4 : chkP 4 = true := by decide +kernel
theorem c5 : chkP 5 = true := by decide +kernel

theorem c6 : chk 6 = true := by
  have hx : ∀ x < 6, chkP x = true := by
    intro x hx
    interval_cases x
    exacts [c0, c1, c2, c3, c4, c5]
  unfold chk
  rw [List.all_eq_true]
  intro a ha
  rw [show (6 : ℕ) = 5 + 1 from rfl, gen_succ] at ha
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha
  obtain ⟨x, hxl, t, ht, rfl⟩ := ha
  have := hx x hxl
  unfold chkP at this
  rw [List.all_eq_true] at this
  exact this _ (List.mem_map_of_mem ht)

theorem chk_all : ∀ n ≤ 6, chk n = true := by
  intro n hn
  interval_cases n
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact c6

end OMA.S_mo_124475.Aux

theorem OMA.solution : type_of% @OMA.S_mo_124475.main := by
  intro n hn a ha hlt
  have h1 := OMA.S_mo_124475.Aux.chk_all n hn
  have h2 := OMA.S_mo_124475.Aux.mem_gen n a hlt
  rw [ha] at h2
  unfold OMA.S_mo_124475.Aux.chk at h1
  rw [List.all_eq_true] at h1
  simpa using h1 a h2
