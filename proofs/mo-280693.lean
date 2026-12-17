import OMAStatements.S_mo_280693

namespace OMA.S_mo_280693.Proof

open OMA.S_mo_280693

lemma shriek_eq (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (n : Int) :
    Y.shriek n = C.shift (-2 * (d : Int)) (C.twist (n - (d : Int)) Y.motive) := by
  rw [Y.projection n, Y.purity, C.commute, C.twist_add]
  have h : n + -(d : Int) = n - (d : Int) := by omega
  rw [h]

lemma eff_total_iff (C : Calculus) (f : Row C → C.Obj) (rows : List (Row C)) :
    C.eff (total C f rows) ↔ ∀ r ∈ rows, C.eff (f r) := by
  induction rows with
  | nil => simp [total, C.zero_eff]
  | cons r rs ih => simp [total, C.sum_eff, ih]

lemma piece_eff (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (n : Int) (h : (d:Int) ≤ n) :
    C.eff (Y.shriek n) := by
  rw [shriek_eq]
  exact C.shift_eff _ _ (C.twist_eff _ _ (by omega) Y.effective)

lemma row_dim (C : Calculus) (r : Row C) (n : Int) (h : C.eff (r.whole.shriek n)) :
    (r.dim : Int) ≤ n := by
  by_contra hlt
  rw [shriek_eq] at h
  have h2 := C.shift_eff (2 * (r.dim : Int)) _ h
  have h3 := C.negative ((r.dim : Int) - n) _ (by omega) h2
  rw [C.commute, C.commute ((r.dim : Int) - n) (-2 * (r.dim : Int)), C.shift_add, C.twist_add] at h3
  have e1 : (2 * (r.dim : Int) + -2 * (r.dim : Int)) = 0 := by omega
  have e2 : ((r.dim : Int) - n + (n - (r.dim : Int))) = 0 := by omega
  rw [e1, e2, C.shift_zero, C.twist_zero] at h3
  have h4 := Subsingleton.elim (r.degree_zero.symm 0) (r.degree_zero.symm 1)
  have h5 := congrArg r.degree_zero h4
  simp at h5

def ex : Calculus where
  Obj := Int
  shift := fun _ E => E
  twist := fun a E => a + E
  zero := 0
  direct := fun E F => if E ≤ F then E else F
  eff := fun E => 0 ≤ E
  H00 := fun x => if x = 0 then Int else PUnit
  shift_zero := fun _ => rfl
  shift_add := fun _ _ _ => rfl
  twist_zero := fun E => show (0:Int) + E = E by omega
  twist_add := fun a b E => show a + (b + E) = (a + b) + E by omega
  commute := fun _ _ _ => rfl
  zero_eff := Int.le_refl _
  sum_eff := fun E F => by
    show 0 ≤ (if E ≤ F then E else F) ↔ 0 ≤ E ∧ 0 ≤ F
    split <;> omega
  shift_eff := fun _ _ h => h
  twist_eff := fun m E hm (hE : 0 ≤ E) => show 0 ≤ m + E by omega
  negative := fun m E hm (hE : 0 ≤ E) => by
    show Subsingleton (if m + E = 0 then Int else PUnit)
    rw [if_neg (by omega)]
    infer_instance

def exPiece (d : Nat) : SmoothPiece ex d where
  motive := (0:Int)
  shriek := fun n => (n : Int) - (d : Int)
  effective := Int.le_refl (0:Int)
  purity := show (0:Int) - (d:Int) = -(d:Int) + 0 by omega
  projection := fun n => show (n:Int) - (d:Int) = n + ((0:Int) - (d:Int)) by omega

def exRow (d : Nat) : Row ex where
  dim := d
  whole := exPiece d
  inside := exPiece d
  degree_zero := Equiv.cast (show (if (0:Int) = 0 then Int else PUnit) = Int by rw [if_pos rfl])

end OMA.S_mo_280693.Proof

open OMA.S_mo_280693 OMA.S_mo_280693.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_280693.main := by
  refine ⟨shriek_eq, ?_, ⟨ex, fun d => ⟨exRow d, rfl⟩⟩⟩
  intro C rows n
  have key : C.eff (total C (fun r => r.whole.shriek n) rows) ↔ ∀ r ∈ rows, (r.dim : Int) ≤ n := by
    rw [eff_total_iff]
    exact ⟨fun h r hr => row_dim C r n (h r hr), fun h r hr => piece_eff C _ r.whole n (h r hr)⟩
  refine ⟨key, fun h => ?_⟩
  rw [eff_total_iff]
  intro r hr
  exact piece_eff C _ r.inside n (key.mp h r hr)
