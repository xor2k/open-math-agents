import OMAStatements.S_mo_95088
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic

open OMA.S_mo_95088

namespace WedgeProof

private lemma sorted (I : List Nat) : StrictlySorted I ↔ I.Pairwise (· < ·) := by
  induction I with
  | nil => simp [StrictlySorted]
  | cons a I ih =>
    rw [List.pairwise_cons, ← ih]
    cases I with
    | nil => simp [StrictlySorted]
    | cons b I =>
      rw [StrictlySorted]
      refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨h.1 b (by simp), h.2⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact Nat.lt_trans h.1 (List.pairwise_cons.mp (ih.mp h.2) |>.1 x hx)

private def sg (n : Nat) : Int := if n % 2 = 0 then 1 else -1

private lemma act (n : Nat) (s : Int) :
    sg n * s = if n % 2 = 0 then s else -s := by
  unfold sg
  split <;> simp

private lemma sg_add (m n : Nat) : sg (m + n) = sg m * sg n := by
  unfold sg
  split_ifs <;> first | decide | omega

private def inv (I J : List Nat) : Nat :=
  (I.map fun a => J.countP (fun b => decide (b < a))).sum

private lemma inv_cons (a : Nat) (I J : List Nat) :
    inv (a :: I) J = J.countP (fun b => decide (b < a)) + inv I J := by
  simp [inv]

private lemma inv_left {I J L : List Nat} (p : L.Perm (I ++ J)) (K : List Nat) :
    inv L K = inv I K + inv J K := by
  unfold inv
  rw [(p.map _).sum_eq, List.map_append, List.sum_append]

private lemma inv_right {I J L : List Nat} (p : L.Perm (I ++ J)) (K : List Nat) :
    inv K L = inv K I + inv K J := by
  induction K with
  | nil => simp [inv]
  | cons a K ih =>
    rw [inv_cons, inv_cons, inv_cons, p.countP_eq, List.countP_append, ih]
    omega

private lemma inv_small {a : Nat} {J : List Nat} (h : ∀ b ∈ J, a < b) :
    inv [a] J = 0 ∧ inv J [a] = J.length := by
  induction J with
  | nil => simp [inv]
  | cons b J ih =>
    have hab := h b (by simp)
    obtain ⟨hl, hr⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [inv_cons b, hr]
    simp [inv, List.countP_cons, hab, Nat.not_lt_of_ge (Nat.le_of_lt hab),
      Nat.add_comm] at hl ⊢
    exact hl

private lemma inv_pair {a : Nat} {J : List Nat} (h : a ∉ J) :
    inv [a] J + inv J [a] = J.length := by
  induction J with
  | nil => simp [inv]
  | cons b J ih =>
    simp only [List.mem_cons, not_or] at h
    specialize ih h.2
    rw [inv_cons b]
    rcases Nat.lt_or_gt_of_ne h.1 with hlt | hlt
    · simp [inv, List.countP_cons, hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)] at ih ⊢
      omega
    · simp [inv, List.countP_cons, hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)] at ih ⊢
      omega

private lemma inv_pair_sum {I J : List Nat} (h : (I ++ J).Nodup) :
    inv I J + inv J I = I.length * J.length := by
  induction I with
  | nil => simp [inv]
  | cons a I ih =>
    rw [List.cons_append, List.nodup_cons] at h
    have e := inv_pair (a := a) (J := J) (fun ha => h.1 (List.mem_append_right _ ha))
    have p : (a :: I).Perm ([a] ++ I) := .refl _
    rw [inv_left p, inv_right p, List.length_cons, Nat.succ_mul]
    specialize ih h.2
    omega

private def Cert (L : List Nat) (n : Nat) : Option (Int × List Nat) → Prop
  | none => ¬ L.Nodup
  | some (s, K) => K.Pairwise (· < ·) ∧ K.Perm L ∧ s = sg n

private lemma unique {L : List Nat} {n : Nat} {x y : Option (Int × List Nat)}
    (hx : Cert L n x) (hy : Cert L n y) : x = y := by
  rcases x with _ | ⟨s, I⟩ <;> rcases y with _ | ⟨t, J⟩ <;> simp only [Cert] at hx hy
  · rfl
  · exact (hx (hy.2.1.nodup_iff.mp hy.1.nodup)).elim
  · exact (hy (hx.2.1.nodup_iff.mp hx.1.nodup)).elim
  · have e := (hx.2.1.trans hy.2.1.symm).eq_of_pairwise
      (fun _ _ _ _ hij hji => by omega) hx.1 hy.1
    rw [e, hx.2.2, hy.2.2]

private lemma extend {a : Nat} {L M : List Nat} {n : Nat}
    {o : Option (Int × List Nat)} (h : Cert L n o)
    (lt : ∀ x ∈ L, a < x) (p : (a :: L).Perm M) (k : Nat) :
    Cert M (k + n) (o.map fun q => (sg k * q.1, a :: q.2)) := by
  rcases o with _ | ⟨s, K⟩ <;> simp only [Cert, Option.map_none, Option.map_some] at h ⊢
  · exact fun hm => h (List.nodup_cons.mp (p.nodup_iff.mpr hm)).2
  · exact ⟨List.pairwise_cons.mpr ⟨fun x hx => lt x (h.2.1.mem_iff.mp hx), h.1⟩,
      (h.2.1.cons a).trans p, by rw [h.2.2, sg_add]⟩

private lemma certify (I J : List Nat) (hi : I.Pairwise (· < ·)) (hj : J.Pairwise (· < ·)) :
    Cert (I ++ J) (inv I J) (extMulBasis I J) := by
  induction I generalizing J with
  | nil => simp [extMulBasis, Cert, hj, inv, sg]
  | cons a I ih =>
    induction J with
    | nil => simp [extMulBasis, Cert, hi, inv, sg]
    | cons b J jh =>
      obtain ⟨ai, si⟩ := List.pairwise_cons.mp hi
      obtain ⟨bj, sj⟩ := List.pairwise_cons.mp hj
      rw [extMulBasis]
      split
      · rename_i hab
        have lt : ∀ x ∈ b :: J, a < x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hab
          · exact Nat.lt_trans hab (bj x hx)
        have p : (a :: I).Perm ([a] ++ I) := .refl _
        rw [inv_left p, (inv_small lt).1, List.cons_append]
        have e := extend (ih _ si hj)
          (a := a) (fun x hx => (List.mem_append.mp hx).elim (ai x) (lt x))
          (.refl _) 0
        generalize extMulBasis I (b :: J) = o at e ⊢
        rcases o with _ | ⟨s, K⟩ <;> simpa only [Option.map_none, Option.map_some,
          show sg 0 = 1 from rfl, Int.one_mul] using e
      · split
        · rename_i _ hba
          have lt : ∀ x ∈ a :: I, b < x := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hba
            · exact Nat.lt_trans hba (ai x hx)
          have p : (b :: J).Perm ([b] ++ J) := .refl _
          rw [inv_right p, (inv_small lt).2]
          have e := extend (jh sj)
            (a := b) (fun x hx => (List.mem_append.mp hx).elim (lt x) (bj x))
            List.perm_middle.symm (a :: I).length
          generalize extMulBasis (a :: I) J = o at e ⊢
          rcases o with _ | ⟨s, K⟩ <;> simpa only [Option.map_none, Option.map_some, act] using e
        · rename_i hab hba
          have : a = b := by omega
          subst b
          simp [Cert]

private lemma cert (I J : List Nat) (hi : StrictlySorted I) (hj : StrictlySorted J) :
    Cert (I ++ J) (inv I J) (extMulBasis I J) :=
  certify I J ((sorted I).mp hi) ((sorted J).mp hj)

private lemma assoc (I J K : List Nat) (hi : StrictlySorted I)
    (hj : StrictlySorted J) (hk : StrictlySorted K) :
    extMulOpt (extMulBasis I J) K = extMulOptR I (extMulBasis J K) := by
  apply unique (L := I ++ J ++ K) (n := inv I J + (inv I K + inv J K))
  · have h := cert I J hi hj
    unfold extMulOpt
    generalize extMulBasis I J = o at h ⊢
    rcases o with _ | ⟨s, L⟩
    · exact fun hn => h (List.nodup_append.mp hn).1
    simp only [Cert] at h
    have d := certify L K h.1 ((sorted K).mp hk)
    have p := h.2.1.append_right K
    rw [inv_left h.2.1] at d
    dsimp only
    generalize extMulBasis L K = z at d ⊢
    rcases z with _ | ⟨t, M⟩
    · exact fun hn => d (p.nodup_iff.mpr hn)
    simp only [Cert] at d ⊢
    exact ⟨d.1, d.2.1.trans p, by rw [h.2.2, d.2.2, ← sg_add]⟩
  · rw [List.append_assoc, ← Nat.add_assoc]
    have h := cert J K hj hk
    unfold extMulOptR
    generalize extMulBasis J K = o at h ⊢
    rcases o with _ | ⟨s, L⟩
    · exact fun hn => h (List.nodup_append.mp hn).2.1
    simp only [Cert] at h
    have d := certify I L ((sorted I).mp hi) h.1
    have p := h.2.1.append_left I
    rw [inv_right h.2.1] at d
    dsimp only
    generalize extMulBasis I L = z at d ⊢
    rcases z with _ | ⟨t, M⟩
    · exact fun hn => d (p.nodup_iff.mpr hn)
    simp only [Cert] at d ⊢
    exact ⟨d.1, d.2.1.trans p, by rw [h.2.2, d.2.2, ← sg_add]⟩

private lemma deg (I : List Nat) : totalDeg I = I.sum := by
  induction I <;> simp_all [totalDeg]

private lemma parity {I : List Nat} (h : AllOdd I) :
    totalDeg I % 2 = I.length % 2 := by
  induction I with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (List.Mem.head _)
    specialize ih (fun d hd => h d (List.Mem.tail a hd))
    rw [totalDeg, List.length_cons]
    omega

private lemma failed (I J : List Nat) (hi : StrictlySorted I) (hj : StrictlySorted J) :
    extMulBasis I J = none ↔ ¬ (I ++ J).Nodup := by
  have h := cert I J hi hj
  cases e : extMulBasis I J with
  | none => rw [e] at h; exact iff_of_true rfl h
  | some p =>
    rcases p with ⟨s, K⟩
    rw [e, Cert] at h
    simp [h.2.1.nodup_iff.mp h.1.nodup]

private lemma primitive (v : List Nat → Int) :
    IsPrimitive v ↔ ∀ I : List Nat, StrictlySorted I → I.length ≠ 1 → v I = 0 := by
  constructor
  · intro hv I hI hlen
    rcases I with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact hv.1
    · exact absurd rfl hlen
    · rw [StrictlySorted] at hI
      have h := hv.2 [a] (b :: t) (by simp [StrictlySorted]) hI.2 (by simp) (by simp)
      simpa [coprodCoeff, extMulBasis, hI.1] using h
  · intro hv
    refine ⟨hv [] (by simp [StrictlySorted]) (by simp), ?_⟩
    intro A B hA hB ha hb
    have h := cert A B hA hB
    unfold coprodCoeff
    cases e : extMulBasis A B with
    | none => rfl
    | some p =>
      rcases p with ⟨s, K⟩
      rw [e, Cert] at h
      have he := h.2.1.length_eq
      rw [List.length_append] at he
      have := List.length_pos_of_ne_nil ha
      have := List.length_pos_of_ne_nil hb
      change s * v K = 0
      rw [hv K ((sorted K).mpr h.1) (by omega), Int.mul_zero]

private def eval (v : List Nat → Int) : Option (Int × List Nat) → Int
  | none => 0
  | some (s, K) => s * v K

private lemma coassoc (v : List Nat → Int) (A B C : List Nat)
    (hA : StrictlySorted A) (hB : StrictlySorted B) (hC : StrictlySorted C) :
    (match extMulBasis A B with
     | none => 0
     | some (s, AB) => s * coprodCoeff v AB C) =
    (match extMulBasis B C with
     | none => 0
     | some (s, BC) => s * coprodCoeff v A BC) := by
  trans eval v (extMulOpt (extMulBasis A B) C)
  · cases extMulBasis A B with
    | none => rfl
    | some p =>
      rcases p with ⟨s, L⟩
      simp only [extMulOpt, coprodCoeff]
      cases extMulBasis L C <;> simp [eval, Int.mul_assoc]
  · rw [assoc A B C hA hB hC]
    cases extMulBasis B C with
    | none => rfl
    | some p =>
      rcases p with ⟨s, L⟩
      simp only [extMulOptR, coprodCoeff]
      rcases extMulBasis A L with _ | ⟨t, M⟩
      · simp [eval]
      · change t * s * v M = s * (t * v M)
        rw [Int.mul_comm t s, Int.mul_assoc]

end WedgeProof

open WedgeProof

theorem OMA.solution : type_of% @OMA.S_mo_95088.main := by
  refine ⟨?_, ?_, ⟨primitive, coassoc⟩, ?_⟩
  · intro I J hi hj
    have h := cert I J hi hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s K e
      rw [e, Cert] at h
      refine ⟨(sorted K).mpr h.1, ?_, ?_, ?_⟩
      · rw [h.2.1.length_eq, List.length_append]
      · rw [deg, deg, deg, h.2.1.sum_eq, List.sum_append]
      · rw [h.2.2]
        unfold sg
        split <;> simp
    · rw [failed I J hi hj, failed J I hj hi, List.perm_append_comm.nodup_iff]
    · intro oi oj s K e
      rw [e, Cert] at h
      apply unique (cert J I hj hi)
      rw [Cert]
      refine ⟨h.1, h.2.1.trans List.perm_append_comm, ?_⟩
      have hm : (totalDeg I * totalDeg J) % 2 = (I.length * J.length) % 2 := by
        rw [Nat.mul_mod, parity oi, parity oj, ← Nat.mul_mod]
      rw [hm, ← act, ← inv_pair_sum (h.2.1.nodup_iff.mp h.1.nodup), h.2.2,
        sg_add, Int.mul_comm (sg (inv I J)), Int.mul_assoc]
      have hs : sg (inv I J) * sg (inv I J) = 1 := by
        unfold sg
        split <;> rfl
      rw [hs, Int.mul_one]
    · intro hn
      cases I with
      | nil => contradiction
      | cons a t => simp [extMulBasis]
  · intro I J K hi hj hk
    refine ⟨by simp [extMulBasis], ?_, assoc I J K hi hj hk⟩
    cases I <;> simp [extMulBasis]
  · constructor <;> simp only [Prod.mk.injEq] <;> decide
