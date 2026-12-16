import OMAStatements.S_mo_500775
import Mathlib

open OMA.S_mo_500775

namespace CentralizerProof

private theorem cancel {G : Grp} {a b c : G.G}
    (h : G.mul a b = G.mul a c) : b = c := by
  have e := congrArg (G.mul (G.inv a)) h
  rwa [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at e

private theorem rightInv (G : Grp) (a : G.G) : G.mul a (G.inv a) = G.one := by
  apply cancel (a := G.inv a)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one]

private theorem invInv (G : Grp) (a : G.G) : G.inv (G.inv a) = a := by
  apply cancel (a := G.inv a)
  rw [rightInv, G.mul_left_inv]

private theorem invMul (G : Grp) (a b : G.G) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply cancel (a := G.mul a b)
  rw [rightInv, G.mul_assoc, ← G.mul_assoc b, rightInv, G.one_mul, rightInv]

private theorem mapInv {G H : Grp} (f : GrpHom G H) (a : G.G) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  have e : f.toFun G.one = H.one := by
    apply cancel (a := f.toFun G.one)
    rw [← f.map_mul, G.mul_one, H.mul_one]
  apply cancel (a := f.toFun a)
  rw [← f.map_mul, rightInv, e, rightInv]

private theorem bezout (ps : List (ℕ × ℕ)) :
    ∃ S : (Fin ps.length → ℤ) →+ ℤ,
      S (fun j => ((ps.get j).1 : ℤ)) = listGcd (partSizes ps) := by
  induction ps with
  | nil => exact ⟨0, rfl⟩
  | cons p ps ih =>
    obtain ⟨S, h⟩ := ih
    let x := Nat.gcdA p.1 (listGcd (partSizes ps))
    let y := Nat.gcdB p.1 (listGcd (partSizes ps))
    let T : (Fin (p :: ps).length → ℤ) →+ ℤ :=
      { toFun := fun a => a 0 * x + S (fun j => a j.succ) * y
        map_zero' := by
          change 0 * x + S 0 * y = 0
          simp
        map_add' := by
          intro a b
          change (a 0 + b 0) * x + S ((fun j => a j.succ) + (fun j => b j.succ)) * y = _
          rw [map_add]
          ring }
    refine ⟨T, ?_⟩
    change (p.1 : ℤ) * x + S (fun j => ((ps.get j).1 : ℤ)) * y =
      (Nat.gcd p.1 (listGcd (partSizes ps)) : ℤ)
    rw [h, Nat.gcd_eq_gcd_ab]

private theorem divides (ps : List (ℕ × ℕ)) :
    let d := listGcd (partSizes ps)
    (∀ p ∈ ps, d ∣ p.1) ∧ d ∣ partSum ps := by
  induction ps with
  | nil => simp [partSum]
  | cons p ps ih =>
    let d := listGcd (partSizes ps)
    have h := Nat.gcd_dvd_left p.1 d
    have g := Nat.gcd_dvd_right p.1 d
    refine ⟨?_, dvd_add (dvd_mul_of_dvd_left h p.2) (dvd_trans g ih.2)⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h
    · exact dvd_trans g (ih.1 q hq)

private theorem quotientVec {n : ℕ} (z : Fin n → Bool) (i : Fin n) (hi : z i = true) :
    ∃ (q : (Fin n → Bool) → (Fin (n - 1) → Bool))
      (s : (Fin (n - 1) → Bool) → (Fin n → Bool)),
      (∀ u v, q (vecXor u v) = vecXor (q u) (q v)) ∧
      (∀ w, q (s w) = w) ∧
      (∀ v, q v = (fun _ => false) ↔ v = (fun _ => false) ∨ v = z) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let q := fun (v : Fin (n+1) → Bool) (j : Fin n) =>
      xor (v (i.succAbove j)) (v i && z (i.succAbove j))
    let s := fun w : Fin n → Bool => Fin.insertNth (α := fun _ => Bool) i false w
    refine ⟨q, s, ?_, ?_, ?_⟩
    · intro u v
      funext j
      simp only [q, vecXor]
      cases u i <;> cases v i <;> cases z (i.succAbove j) <;>
        cases u (i.succAbove j) <;> cases v (i.succAbove j) <;> rfl
    · intro w
      funext j
      simp [q, s]
    · intro v
      constructor
      · intro h
        have e (j) := congrFun h j
        cases hv : v i
        · left
          funext k
          cases k using Fin.succAboveCases i
          · exact hv
          · rename_i j
            simpa [q, hv] using e j
        · right
          funext k
          cases k using Fin.succAboveCases i
          · exact hv.trans hi.symm
          · rename_i j
            simpa [q, hv] using e j
      · rintro (rfl | rfl) <;> funext j <;> simp [q, hi]

variable {n : ℕ}

private theorem par_step (u : Fin (n+1) → Bool) :
    parityOf u = xor (parityOf (Fin.init u)) (u (Fin.last n)) := rfl

private theorem par_zero (n : ℕ) : parityOf (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [par_step]
    exact (congrArg (fun a => xor a false) ih).trans rfl

private theorem par_add (u v : Fin n → Bool) :
    parityOf (vecXor u v) = xor (parityOf u) (parityOf v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [par_step, par_step u, par_step v]
    change xor (parityOf (vecXor (Fin.init u) (Fin.init v))) (xor (u (Fin.last n)) (v (Fin.last n))) = _
    rw [ih]
    simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

private theorem beta_step (u v : Fin (n+1) → Bool) :
    cliffBeta u v = xor (cliffBeta (Fin.init u) (Fin.init v))
      (u (Fin.last n) && parityOf v) := by
  let row := fun j : Fin (n+1) => parityOf (fun k : Fin (n+1) =>
    decide (k.val ≤ j.val) && u j && v k)
  change parityOf row = _
  rw [par_step]
  congr 1
  · unfold cliffBeta
    apply congrArg (xorFinAux n)
    funext j
    change parityOf (fun k : Fin (n+1) =>
      decide (k.val ≤ j.val) && u j.castSucc && v k) = _
    rw [par_step]
    simp [Fin.init_def, Nat.not_le.mpr j.isLt, parityOf]
  · have e (k : Fin (n+1)) : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    simp only [row, Fin.val_last, e, decide_true, Bool.true_and]
    cases u (Fin.last n) <;> simp [par_zero]

private theorem beta_left (u v w : Fin n → Bool) :
    cliffBeta (vecXor u v) w = xor (cliffBeta u w) (cliffBeta v w) := by
  unfold cliffBeta
  rw [← show ∀ a b : Fin n → Bool, xorFinAux n (vecXor a b) =
    xor (xorFinAux n a) (xorFinAux n b) from par_add]
  apply congrArg (xorFinAux n)
  funext j
  change parityOf _ = xor (parityOf _) (parityOf _)
  rw [← par_add]
  apply congrArg parityOf
  funext k
  simp only [vecXor]
  cases decide (k.val ≤ j.val) <;> cases u j <;> cases v j <;> cases w k <;> rfl

private theorem beta_right (u v w : Fin n → Bool) :
    cliffBeta u (vecXor v w) = xor (cliffBeta u v) (cliffBeta u w) := by
  unfold cliffBeta
  rw [← show ∀ a b : Fin n → Bool, xorFinAux n (vecXor a b) =
    xor (xorFinAux n a) (xorFinAux n b) from par_add]
  apply congrArg (xorFinAux n)
  funext j
  change parityOf _ = xor (parityOf _) (parityOf _)
  rw [← par_add]
  apply congrArg parityOf
  funext k
  simp only [vecXor]
  cases decide (k.val ≤ j.val) <;> cases u j <;> cases v k <;> cases w k <;> rfl

private theorem beta_sym (u v : Fin n → Bool) :
    xor (cliffBeta u v) (cliffBeta v u) =
      xor (parityOf u && parityOf v) (interParity u v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : interParity u v = xor (interParity (Fin.init u) (Fin.init v))
        (u (Fin.last n) && v (Fin.last n)) := rfl
    rw [beta_step, beta_step v, par_step u, par_step v, step]
    have rearr : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
      decide
    rw [rearr, ih]
    exact (by decide : ∀ a b c d e : Bool,
      xor (xor (a && b) e) (xor (c && xor b d) (d && xor a c)) =
        xor (xor a c && xor b d) (xor e (c && d))) _ _ _ _ _

private theorem bz (u : Fin n → Bool) :
    cliffBeta (fun _ => false) u = false ∧ cliffBeta u (fun _ => false) = false := by
  have z : xorFinAux n (fun _ => false) = false := par_zero n
  simp [cliffBeta, z]

private theorem self_add (u : Fin n → Bool) : vecXor u u = fun _ => false := by
  funext i
  simp [vecXor]

private theorem comm_add (u v : Fin n → Bool) : vecXor u v = vecXor v u := by
  funext i
  exact Bool.xor_comm _ _

private theorem zero_add_vec (u : Fin n → Bool) : vecXor (fun _ => false) u = u := by
  funext i
  simp [vecXor]

private def pad (u : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.snoc (α := fun _ => Bool) u false

private theorem pad_even {u : Fin n → Bool} (h : IsEvenVec u) : IsEvenVec (pad u) := by
  unfold IsEvenVec at *
  rw [par_step]
  simp [pad, h]

private theorem pad_beta (u v : Fin n → Bool) : cliffBeta (pad u) (pad v) = cliffBeta u v := by
  rw [beta_step]
  simp [pad]

private theorem square_witness (h : 2 ≤ n) :
    ∃ u : Fin n → Bool, IsEvenVec u ∧ cliffBeta u u = true := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨fun _ => true, rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨u, hu, he⟩ := ih
    exact ⟨pad u, pad_even hu, (pad_beta u u).trans he⟩

private theorem skew_witness (h : 3 ≤ n) :
    ∃ u v : Fin n → Bool, IsEvenVec u ∧ IsEvenVec v ∧ cliffBeta u v ≠ cliffBeta v u := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨![true,true,false], ![false,true,true], rfl, rfl, by decide⟩
  | succ n _ ih =>
    obtain ⟨u, v, hu, hv, he⟩ := ih
    exact ⟨pad u, pad v, pad_even hu, pad_even hv, by rwa [pad_beta, pad_beta]⟩

private theorem small_inter (h : n ≤ 2) (u v : Fin n → Bool)
    (hu : IsEvenVec u) (hv : IsEvenVec v) : interParity u v = false := by
  interval_cases n
  · rfl
  · change xor false (u 0) = false at hu
    change xor false (u 0 && v 0) = false
    simp at hu
    rw [hu]
    rfl
  · change xor (xor false (u 0)) (u 1) = false at hu
    change xor (xor false (v 0)) (v 1) = false at hv
    change xor (xor false (u 0 && v 0)) (u 1 && v 1) = false
    simp at hu hv
    simp [hu, hv]

private theorem commute (x y : CliffElem n) (hx : IsCliffEven x) (hy : IsCliffEven y) :
    cliffMul x y = if interParity x.2 y.2 then cliffMul (cliffZ0 n) (cliffMul y x)
      else cliffMul y x := by
  change parityOf x.2 = false at hx
  change parityOf y.2 = false at hy
  have h := beta_sym x.2 y.2
  rw [hx, hy, Bool.false_and, Bool.false_xor] at h
  rw [← h]
  have z (u : Fin n → Bool) := (bz u).1
  split <;> rename_i hh <;> apply Prod.ext
  · simp only [cliffMul, cliffZ0, z, Bool.xor_false]
    revert hh
    exact (by decide : ∀ a b c d : Bool, xor c d = true →
      xor (xor a b) c = xor true (xor (xor b a) d)) _ _ _ _
  · simp only [cliffMul, cliffZ0, zero_add_vec]
    exact comm_add _ _
  · simp only [cliffMul]
    revert hh
    exact (by decide : ∀ a b c d : Bool, ¬ xor c d = true →
      xor (xor a b) c = xor (xor b a) d) _ _ _ _
  · exact comm_add _ _

private theorem fold_zero {α : Type} (f : α → ℕ) (l : List α) :
    (l.map f).foldr (· + ·) 0 = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

private theorem pred_term {r : ℕ} (h : 1 ≤ r) : r * (r - 1) / 2 = 0 ↔ r = 1 := by
  constructor
  · intro e
    by_contra hn
    have := Nat.mul_le_mul (show 2 ≤ r by omega) (show 1 ≤ r - 1 by omega)
    omega
  · rintro rfl
    rfl

private theorem succ_term {r : ℕ} (h : 1 ≤ r) : r * (r + 1) / 2 ≠ 0 := by
  have := Nat.mul_le_mul h (show 2 ≤ r + 1 by omega)
  omega

end CentralizerProof

open CentralizerProof

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_500775.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G L
    have eq (r) (hr : L.Gphi.mem r) : L.Gphi0.mem r ↔ L.GX0.mem r := by
      rw [L.gx0_char]
      constructor
      · exact fun h => ⟨r, G.one, h, L.UX.one_mem, (G.mul_one r).symm⟩
      · rintro ⟨a,u,ha,hu,e⟩
        have h := L.Gphi.mul_mem (L.Gphi.inv_mem (L.gphi0_normal.1 ha)) hr
        rw [e, ← G.mul_assoc, G.mul_left_inv, G.one_mul] at h
        rwa [e, L.disjoint u h hu, G.mul_one]
    refine ⟨eq, fun _ _ ha hb => eq _ (L.Gphi.mul_mem (L.Gphi.inv_mem ha) hb), ?_⟩
    intro g
    obtain ⟨r,u,hr,hu,e⟩ := L.factor g
    refine ⟨r, hr, (L.gx0_char _).mpr ⟨G.one, G.inv u, L.Gphi0.one_mem,
      L.UX.inv_mem hu, ?_⟩⟩
    rw [G.one_mul, e, invMul, G.mul_assoc, G.mul_left_inv, G.mul_one]
  · intro G H I K N M _ _ he
    constructor
    · intro r _
      rw [he]
      constructor
      · rintro ⟨a,ha,e⟩
        refine ⟨G.mul r (G.inv a), ?_, ?_⟩
        · rw [← I.ker_eq, I.pi.map_mul, mapInv, e, rightInv]
        · unfold SameCoset
          rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
          exact N.inv_mem ha
      · rintro ⟨z,hz,h⟩
        refine ⟨G.inv (G.mul (G.inv r) z), N.inv_mem h, ?_⟩
        have e := H.mul_left_inv H.one
        rw [H.mul_one] at e
        rw [invMul, invInv, I.pi.map_mul, mapInv, (I.ker_eq z).mpr hz, e, H.one_mul]
    · intro z _
      unfold SameCoset
      rw [G.mul_one]
      exact ⟨fun h => invInv G z ▸ N.inv_mem h, N.inv_mem⟩
  · intro ps hp k vec d
    obtain ⟨hd, hsum⟩ := divides ps
    obtain ⟨p, hp'⟩ := List.exists_mem_of_ne_nil ps hp.1
    have pos : 0 < d := Nat.pos_of_dvd_of_pos (hd p hp') (hp.2 p hp').1
    have pos' : 0 < (d : ℤ) := by omega
    let V : Fin k → ℤ := fun j => vec j
    have dv : ∀ j, (d : ℤ) ∣ V j := fun j =>
      Int.natCast_dvd_natCast.mpr (hd _ (ps.get_mem j))
    choose w hw using dv
    have vw : V = (d : ℤ) • w := funext hw
    obtain ⟨S, hS⟩ := bezout ps
    change S V = (d : ℤ) at hS
    have sw : S w = 1 := by
      rw [vw, map_zsmul, smul_eq_mul] at hS
      exact mul_left_cancel₀ pos'.ne' (hS.trans (mul_one _).symm)
    let f : (Fin k → ℤ) → Fin d := fun a =>
      ⟨(S a % d).toNat, by have := Int.emod_lt_of_pos (S a) pos'; omega⟩
    have hf (a) : ((f a).val : ℤ) = S a % d :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ pos'.ne')
    let g : Fin d → Fin k → ℤ := fun c => (c.val : ℤ) • w
    refine ⟨pos, ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩, hsum⟩
    · intro c
      refine ⟨d, pos, c.val, fun j => ?_⟩
      change (d : ℤ) * (c.val * w j) - 0 = c.val * V j
      rw [hw]
      ring
    · intro c
      apply Fin.ext
      apply Int.ofNat_inj.mp
      rw [hf]
      simp only [g, map_zsmul, sw, smul_eq_mul, mul_one]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · rintro a b ⟨q, hq⟩
      have e : a - b = q • V := funext hq
      have h := congrArg S e
      rw [map_sub, map_zsmul, hS, smul_eq_mul] at h
      apply Fin.ext
      apply Int.ofNat_inj.mp
      rw [hf, hf, show S a = S b + q * d by omega, Int.add_mul_emod_self_right]
    · rintro a ⟨m, hm, q, hq⟩
      have e : (m : ℤ) • a = q • V := by
        funext j
        change (m : ℤ) * a j = q * (vec j : ℤ)
        simpa only [sub_zero] using hq j
      have h := congrArg S e
      rw [map_zsmul, map_zsmul, hS, smul_eq_mul, smul_eq_mul] at h
      refine ⟨S a / d, fun j => ?_⟩
      have hj : (m : ℤ) * a j = q * V j := congrFun e j
      have ha : a j = S a * w j := by
        apply mul_left_cancel₀ (show (m : ℤ) ≠ 0 by omega)
        rw [hj, hw, ← mul_assoc, ← mul_assoc, h]
      change a j - (f a).val * w j = S a / d * V j
      rw [ha, hf, hw, ← sub_mul, Int.emod_def]
      ring
    · intro a b
      apply Int.ofNat_inj.mp
      rw [hf, Int.natCast_emod, Int.natCast_add, hf, hf]
      change S (a + b) % d = _
      rw [map_add, ← Int.add_emod]
  · intro ps _
    constructor
    · constructor
      · intro h p hp
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
        have hj := congrFun h j
        simp [centerImgC] at hj
        omega
      · intro h
        funext j
        have e := h _ (List.get_mem (evenParts ps) j)
        simp only [centerImgC, e]
        rfl
    · rintro ⟨p, hp, ho⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      exact quotientVec (centerImgC ps) i (by simp only [centerImgC, ho]; rfl)
  · intro b
    have z (u : Fin b → Bool) := (bz u).1
    have zr (u : Fin b → Bool) := (bz u).2
    have vr (u : Fin b → Bool) : vecXor u (fun _ => false) = u :=
      (comm_add _ _).trans (zero_add_vec u)
    refine ⟨?_, ⟨par_zero b, par_zero b, ?_, fun _ h => h⟩, ?_, ?_, ?_,
      ⟨?_, ?_, ?_⟩, fun _ _ => rfl, fun v h => ⟨(false,v), h, rfl⟩, ?_, commute, ?_, ?_⟩
    · cases b with
      | zero => exact ⟨id, id, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
      | succ n =>
        let q := fun v : Fin (n+1) → Bool => Fin.init v
        let s := fun w : Fin n → Bool => Fin.snoc (α := fun _ => Bool) w (parityOf w)
        refine ⟨q, s, fun _ _ => rfl, ?_, ?_, ?_⟩
        · intro w
          unfold IsEvenVec
          rw [par_step]
          simp [s]
        · intro v h
          change xor (parityOf (Fin.init v)) (v (Fin.last n)) = false at h
          simp at h
          simp [s, q, h]
        · intro w
          simp [s, q]
    · intro x y hx hy
      change parityOf x.2 = false at hx
      change parityOf y.2 = false at hy
      change parityOf (vecXor x.2 y.2) = false
      rw [par_add, hx, hy]
      rfl
    · intro x y t
      apply Prod.ext
      · simp only [cliffMul, beta_left, beta_right, Bool.xor_assoc,
          Bool.xor_left_comm, Bool.xor_comm]
      · funext i
        exact Bool.xor_assoc _ _ _
    · intro x
      simp [cliffMul, cliffOne, z, zr, zero_add_vec, vr]
      rfl
    · intro x
      simp only [cliffMul, cliffInv, cliffOne, self_add]
      cases x.1 <;> cases cliffBeta x.2 x.2 <;> exact ⟨rfl, rfl⟩
    · exact fun h => Bool.noConfusion (congrArg Prod.fst h)
    · apply Prod.ext <;> simp [cliffMul, cliffZ0, cliffOne, z, zero_add_vec]
    · intro x
      apply Prod.ext <;> simp [cliffMul, cliffZ0, z, zr, zero_add_vec, vr, Bool.xor_comm]
    · rintro ⟨a,u⟩
      cases a <;> simp [CliffElem, cliffOne, cliffZ0]
    · constructor
      · intro h
        by_contra hb
        obtain ⟨u,v,hu,hv,he⟩ := skew_witness (show 3 ≤ b by omega)
        have eq := congrArg Prod.fst (h (false,u) (false,v) hu hv)
        exact he (by simpa [cliffMul] using eq)
      · intro hb x y hx hy
        have e := commute x y hx hy
        rw [small_inter hb _ _ hx hy] at e
        exact e
    · rintro hb ⟨s, hs, hm⟩
      have sq (u : Fin b → Bool) (hu : IsEvenVec u) :
          (s (fun _ => false)).1 = cliffBeta u u := by
        have e := congrArg Prod.fst (hm u u hu hu)
        simpa [self_add, cliffMul, hs u hu] using e
      obtain ⟨u,hu,he⟩ := square_witness hb
      have e := sq _ (par_zero b)
      rw [z, sq u hu, he] at e
      contradiction
  · refine ⟨(false, ![true,true,false]), (false, ![false,true,true]), rfl, rfl,
      ?_, ?_, ?_, ?_⟩
    all_goals
      apply Prod.ext
      · rfl
      · funext i
        fin_cases i <;> rfl
  · intro ps
    simp [spinPi1Nontrivial]
  · intro ps
    have bd (h : IsOrthPart ps) :
        dimBD ps = 0 ↔ ∀ p ∈ ps, p.1 % 2 = 1 ∧ p.2 = 1 := by
      unfold dimBD
      rw [fold_zero]
      apply forall_congr'
      intro p
      apply forall_congr'
      intro hp
      have hr := (h p hp).2.1
      by_cases ho : p.1 % 2 = 1 <;> simp [ho, pred_term hr, succ_term hr]
    refine ⟨?_, ?_, bd, ?_⟩
    · rintro ⟨hne,h⟩
      constructor
      · intro e
        obtain _ | ⟨p,ps⟩ := ps
        · contradiction
        have hp := h p (by simp)
        simp only [dimA, List.map_cons, List.foldr_cons] at e
        have hs : p.2 ≤ p.2 * p.2 := by simpa using Nat.mul_le_mul_left p.2 hp.2
        have hr : p.2 = 1 := by omega
        cases ps with
        | nil => exact ⟨p.1, by simp [← hr], hp.1⟩
        | cons q qs =>
          have hq := (h q (by simp)).2
          have hpos := Nat.mul_pos hq hq
          simp only [List.map_cons, List.foldr_cons] at e
          omega
      · rintro ⟨a,rfl,_⟩
        rfl
    · intro h
      unfold dimC
      rw [fold_zero]
      apply forall_congr'
      intro p
      apply forall_congr'
      intro hp
      have hr := (h p hp).2.1
      rcases Nat.mod_two_eq_zero_or_one p.1 with ho | ho <;>
        simp [ho, pred_term hr, succ_term hr]
    · intro h e
      by_contra! hn
      have ht : spinPi1Nontrivial ps = true := by simpa using hn
      simp only [spinPi1Nontrivial, List.any_eq_true, decide_eq_true_eq] at ht
      obtain ⟨p,hp,hr⟩ := ht
      have := ((bd h).mp e p (List.mem_filter.mp hp).1).2
      omega
