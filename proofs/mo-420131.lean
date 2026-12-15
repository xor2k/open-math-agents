import OMAStatements.S_mo_420131
import Mathlib

open OMA.S_mo_420131

namespace FiberProof

lemma smooth {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (a x y : K) (ha : a ≠ 0) (h : y ^ 2 = x ^ 3 + a * x) :
    3 * x ^ 2 + a ≠ 0 ∨ -(2 * y) ≠ 0 := by
  by_contra! hbad
  obtain ⟨hd, hy⟩ := hbad
  have hy0 := (mul_eq_zero.mp (neg_eq_zero.mp hy)).resolve_left h2
  subst y
  have hx : x ≠ 0 := by
    intro hx
    subst x
    simp [ha] at hd
  apply mul_ne_zero (mul_ne_zero h2 ha) hx
  linear_combination -3 * h - x * hd

lemma twice {K : Type} [Field K] [DecidableEq K] (q : EPoint K) :
    tauP (tauP q) = q := by
  have h := (eOrbSetoid K).iseqv.symm (Or.inr rfl : (eOrbSetoid K).r q (tauP q))
  rcases h with h | h
  · rw [h, h]
  · exact h.symm

lemma nofix {K : Type} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    (q : EPoint K) : tauP q ≠ q := by
  cases q with
  | infty => simp [tauP]
  | affine x y h =>
    by_cases hx : x = 0
    · simp [tauP, hx]
    simp only [tauP, hx, ↓reduceDIte, ne_eq, EPoint.affine.injEq]
    rintro ⟨he, hf⟩
    have hs : x ^ 2 = -1 := by
      linear_combination -x * he - (inv_mul_cancel₀ hx)
    have hi : x⁻¹ = -x := by linear_combination -he
    rw [hi, neg_sq, hs] at hf
    have hy : y = 0 := (mul_eq_zero.mp (show 2 * y = 0 by linear_combination -hf)).resolve_left h2
    subst y
    apply mul_ne_zero h2 hx
    linear_combination h + x * hs

lemma sumFin (n : ℕ) (f : Fin n → ℤ) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma row (v : ℕ) (hv : 1 ≤ v) (i : Fin v) :
    finSum v (fun j => kodairaInter v i j) = 0 := by
  by_cases h1 : v = 1
  · subst v
    simp [sumFin,kodairaInter]
  by_cases h2 : v = 2
  · subst v
    fin_cases i <;> decide
  haveI : NeZero v := ⟨by omega⟩
  have ho : (1 : Fin v).val = 1 := by
    change 1 % v = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hne : (1 : Fin v) ≠ 0 := by
    intro he
    rw [he, Fin.val_zero] at ho
    contradiction
  have hplus : i + 1 ≠ i := by simpa using hne
  have hminus : i - 1 ≠ i := by simpa [sub_eq_add_neg] using hne
  have hdiff : i + 1 ≠ i - 1 := by
    intro he
    have e : (1 : Fin v) + 1 = 0 := by
      apply add_left_cancel (a := i)
      rw [← add_assoc, he, sub_add_cancel, add_zero]
    have := congrArg Fin.val e
    rw [Fin.val_add, ho, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    contradiction
  have form (j : Fin v) : kodairaInter v i j =
      (if i = j then (-2 : ℤ) else 0) + (if i + 1 = j then 1 else 0) +
      (if i - 1 = j then 1 else 0) := by
    have adj : neronAdj v i j ↔ i + 1 = j ∨ i - 1 = j := by
      rw [sub_eq_iff_eq_add, eq_comm (a := i) (b := j + 1)]
      simp only [neronAdj, Fin.ext_iff, Fin.val_add, ho]
    simp only [kodairaInter, h1, h2, if_false, adj]
    split_ifs <;> first | norm_num; done | grind
  rw [sumFin]
  simp [form, Finset.sum_add_distrib]

end FiberProof

open FiberProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_420131.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y h
      simpa [sub_eq_add_neg] using smooth h2 (-1) x y (by simp) (by simpa [sub_eq_add_neg] using h)
    · intro x y h
      exact smooth h2 4 x y (by convert mul_ne_zero h2 h2 using 1 <;> ring) h
    · rintro ⟨q,t⟩
      simp [involution, twice, nofix h2]
    · intro t ht
      constructor
      · intro a b h
        have e : Quotient.mk (surfOrbSetoid K) (a,t) = Quotient.mk _ (b,t) :=
          congrArg Subtype.val h
        rcases Quotient.exact e with e | e
        · exact congrArg Prod.fst e
        · have hn : t = -t := congrArg Prod.snd e
          exact (mul_ne_zero h2 ht (by linear_combination hn)).elim
      · rintro ⟨s,hs⟩
        obtain ⟨⟨q,r⟩,rfl⟩ := Quotient.exists_rep s
        change r ^ 2 = t ^ 2 at hs
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with rfl | rfl
        · exact ⟨q,rfl⟩
        · refine ⟨tauP q, Subtype.ext (Quotient.sound ?_)⟩
          exact Or.inr (by simp [involution, twice])
    · constructor
      · intro a b h
        obtain ⟨x,rfl⟩ := Quotient.exists_rep a
        obtain ⟨y,rfl⟩ := Quotient.exists_rep b
        have e : Quotient.mk (surfOrbSetoid K) (x,0) = Quotient.mk _ (y,0) :=
          congrArg Subtype.val h
        apply Quotient.sound
        rcases Quotient.exact e with e | e
        · exact Or.inl (congrArg Prod.fst e)
        · exact Or.inr (congrArg Prod.fst e)
      · rintro ⟨s,hs⟩
        obtain ⟨⟨q,r⟩,rfl⟩ := Quotient.exists_rep s
        change r ^ 2 = 0 at hs
        have := sq_eq_zero_iff.mp hs
        subst r
        exact ⟨Quotient.mk _ q,rfl⟩
    · intro x y t hx h
      dsimp only
      rw [inv_neg, inv_inv]
      refine ⟨by ring, ?_, ?_, by ring, ?_⟩
      · field_simp
        <;> ring
      · rw [mul_pow, h]
        field_simp
        <;> ring
      · field_simp
        <;> ring
  · intro K _ m hm E A z hz hm0
    let S := prodCyclicSetoid hm0 A z hz.1
    refine ⟨fun k p h => A.act_free k p.1 (congrArg Prod.fst h), ?_, ?_⟩
    · intro t ht
      constructor
      · intro a b h
        have e : Quotient.mk S (a,t) = Quotient.mk S (b,t) := congrArg Subtype.val h
        obtain ⟨k,hk,he⟩ := Quotient.exact e
        have ht' : t = z ^ k * t := congrArg Prod.snd he
        have hk0 : k = 0 := by
          by_contra hn
          apply hz.2.1 k (Nat.pos_of_ne_zero hn) hk
          exact mul_right_cancel₀ ht (ht'.symm.trans (one_mul t).symm)
        subst k
        have hb : b = A.act 0 a := congrArg Prod.fst he
        exact (hb.trans (A.act_zero a)).symm
      · rintro ⟨s,hs⟩
        obtain ⟨⟨q,r⟩,rfl⟩ := Quotient.exists_rep s
        change r ^ m = t ^ m at hs
        have hr : r ≠ 0 := by
          intro h
          rw [h, zero_pow hm0.ne'] at hs
          exact pow_ne_zero m ht hs.symm
        obtain ⟨k,hk,he⟩ := hz.2.2 (t / r) (by rw [div_pow, hs, div_self (pow_ne_zero m ht)])
        refine ⟨A.act k q, Subtype.ext (Eq.symm (Quotient.sound ⟨k,hk,?_⟩))⟩
        exact Prod.ext rfl ((div_eq_iff hr).mp he)
    · constructor
      · intro a b h
        obtain ⟨x,rfl⟩ := Quotient.exists_rep a
        obtain ⟨y,rfl⟩ := Quotient.exists_rep b
        have e : Quotient.mk S (x,0) = Quotient.mk S (y,0) := congrArg Subtype.val h
        obtain ⟨k,hk,he⟩ := Quotient.exact e
        exact Quotient.sound ⟨k,hk,congrArg Prod.fst he⟩
      · rintro ⟨s,hs⟩
        obtain ⟨⟨q,r⟩,rfl⟩ := Quotient.exists_rep s
        change r ^ m = 0 at hs
        have hr : r = 0 := by by_contra hn; exact pow_ne_zero m hn hs
        subst r
        exact ⟨Quotient.mk _ q,rfl⟩
  · intro m v hm hv
    have hm' : 0 < m := by omega
    have hn := Nat.mul_pos hm' hv
    let rot := fun (k : ℕ) (i : Fin (m*v)) =>
      (⟨(i.val + k*v) % (m*v), Nat.mod_lt _ hn⟩ : Fin (m*v))
    let A : FreeCyclicAction m (Fin (m*v)) := {
      act := rot
      act_zero := by
        intro i
        exact Fin.ext (by simp [rot, Nat.mod_eq_of_lt i.isLt])
      act_add := by
        intro a b i
        apply Fin.ext
        dsimp [rot]
        rw [Nat.mod_add_mod, add_mul, add_assoc, add_comm (b*v)]
      act_period := by
        intro i
        exact Fin.ext (by simp [rot, Nat.mod_eq_of_lt i.isLt])
      act_free := by
        intro k i h
        have he : i.val + k*v ≡ i.val + 0 [MOD m*v] := by
          simpa [Nat.ModEq, rot, Nat.mod_eq_of_lt i.isLt] using congrArg Fin.val h
        exact Nat.dvd_of_mul_dvd_mul_right hv
          (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he))
    }
    refine ⟨⟨A, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro k i
      dsimp [A,rot]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left v m), Nat.add_mul_mod_self_right]
    · intro k i j h
      have step (a b : Fin (m*v)) (e : (a.val+1) % (m*v) = b.val) :
          ((rot k a).val + 1) % (m*v) = (rot k b).val := by
        dsimp [rot]
        rw [← e, Nat.mod_add_mod, Nat.mod_add_mod, add_right_comm]
      exact h.imp (step i j) (step j i)
    · intro i j h
      let d := j.val / v + m - i.val / v
      have hi : i.val / v < m := (Nat.div_lt_iff_lt_mul hv).mpr i.isLt
      have hd : i.val / v + d = j.val / v + m := Nat.add_sub_of_le (hi.le.trans (Nat.le_add_left _ _))
      have he : i.val + d*v = j.val + m*v := by
        calc
          _ = i.val % v + (i.val / v + d)*v := by
            rw [add_mul, ← add_assoc, Nat.mod_add_div' ]
          _ = _ := by rw [h, hd, add_mul, ← add_assoc, Nat.mod_add_div']
      refine ⟨d % m, Nat.mod_lt _ hm', Fin.ext ?_⟩
      dsimp [A,rot]
      rw [← Nat.mul_mod_mul_right, Nat.add_mod_mod, he, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · intro i
      refine ⟨by rw [row v hv i, mul_zero], ?_⟩
      unfold kodairaInter
      split_ifs <;> norm_num
    · simp_rw [row v hv]
      simp [sumFin]
  · intro B R _ _ V f g h m w e he
    have hu := h V.u
    rw [he, map_mul, map_pow] at hu
    haveI : Nontrivial B := ⟨V.u, 0, V.u_ne_zero⟩
    have h1 := V.ord_mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h1
    have eu := e.isUnit.map g
    obtain ⟨d,hd⟩ := eu.exists_right_inv
    have dn : d ≠ 0 := by intro h0; simp [h0] at hd
    have hu' := V.ord_mul _ _ eu.ne_zero dn
    rw [hd] at hu'
    have hp : ∀ n : ℕ, g w ^ n ≠ 0 → V.ord (g w ^ n) = n * V.ord (g w) := by
      intro n
      induction n with
      | zero => simp; omega
      | succ n ih =>
        rw [pow_succ]
        intro hn
        have ha := left_ne_zero_of_mul hn
        rw [V.ord_mul _ _ ha (right_ne_zero_of_mul hn), ih ha, Nat.succ_mul]
    have hn : g w ^ m ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hu
      exact V.u_ne_zero hu.symm
    have hv := V.ord_mul _ _ hn eu.ne_zero
    rw [hu, V.ord_u, hp m hn] at hv
    exact Nat.eq_one_of_dvd_one ⟨V.ord (g w), by omega⟩
