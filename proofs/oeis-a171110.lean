import OMAStatements.S_oeis_a171110
open OMA.S_oeis_a171110
namespace CalcGW

def collect (l acc : Contacts) (f : Contacts → RelativeInput) : RelativeInput :=
  match l with
  | [] => f acc
  | a :: t => Nat.casesOn (a+1) ⟨0,[],[]⟩ fun n => collect t (n :: acc) f

theorem collect_eq (l acc : Contacts) (f : Contacts → RelativeInput) :
    collect l acc f = f (l.reverse ++ acc) := by
  induction l generalizing acc with
  | nil => simp [collect]
  | cons a l ih =>
    rw [collect]
    change collect l (a :: acc) f = _
    simp [ih]

def canon (s : RelativeInput) : RelativeInput :=
  Nat.casesOn (s.degree+1) ⟨0,[],[]⟩ fun d =>
    collect s.fixed [] fun a =>
      collect s.free [] fun b =>
        ⟨d,a.reverse,b.reverse⟩

def enter (f : RelativeInput → ℕ) (s : RelativeInput) : ℕ :=
  RelativeInput.casesOn (canon s) fun d a b => f ⟨d,a,b⟩

theorem enter_eq (f : RelativeInput → ℕ) (s : RelativeInput) :
    enter f s = f s := by
  have h : canon s = s := by simp [canon, collect_eq]
  unfold enter
  rw [h]

def step (r : ℕ) (f : RelativeInput → ℕ) (s : RelativeInput) : ℕ :=
  if rangeOK (r+1) s then
    ((relativeTerms s).map fun (m, t) => m * enter f t).sum
  else 0

def calcR (r : ℕ) : RelativeInput → ℕ :=
  Nat.rec (fun s : RelativeInput => if s.degree = 0 then 1 else 0) step r

theorem calc_eq (r : ℕ) : calcR r = relative r := by
  induction r with
  | zero => funext s; rw [relative]; rfl
  | succ r ih =>
    funext s
    change step r (calcR r) s = _
    rw [ih, relative]
    simp [step, enter_eq]

def call (f : ℕ → ℕ → ℕ) (d r : ℕ) : ℕ :=
  Nat.casesOn (d+1) 0 fun i => Nat.casesOn (r+1) 0 fun j => f i j

theorem call_eq (f : ℕ → ℕ → ℕ) (d r : ℕ) : call f d r = f d r := rfl

def allCurves (d r : ℕ) := calcR r (absoluteInput d)

theorem all_eq : allCurves = total := by
  funext d r
  simp [allCurves, total, calc_eq]

def next (n : ℕ) (f : ℕ → ℕ → ℕ) (d r : ℕ) : ℕ :=
  if r ≤ n then f d r else
    allCurves d r - ((properSplits d r).map fun (i, j) =>
      let other := call allCurves (d - (i.val + 1)) (r - (j.val + 1))
      if other = 0 then 0
      else choose (r - 1) j.val * call f (i.val + 1) (j.val + 1) * other).sum

def tab (n : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun _ _ => 0) next n

theorem tab_eq (n d r : ℕ) (hr : r ≤ n) : tab n d r = irreducible d r := by
  induction n generalizing d r with
  | zero =>
    have : r = 0 := by omega
    rw [this, irreducible]
    rfl
  | succ n ih =>
    change next n (tab n) d r = _
    unfold next
    split
    · exact ih _ _ (by omega)
    · rw [irreducible, if_neg (show r ≠ 0 by omega)]
      simp only [call_eq, all_eq]
      congr 2
      apply List.map_congr_left
      rintro ⟨i,j⟩ _
      have hj := j.isLt
      simp only [ih (i.val+1) (j.val+1) (by omega)]

end CalcGW

open CalcGW

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171110.main := by
  unfold a171110
  rw [← tab_eq 31 8 _ (by decide), ← tab_eq 31 9 _ (by decide),
      ← tab_eq 31 10 _ (by decide)]
  decide +kernel
