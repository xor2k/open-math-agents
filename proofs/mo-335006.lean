import OMAStatements.S_mo_335006
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Mo335006Helper

open OMA.S_mo_335006

private lemma inComm_isTranslation {q : Nat} (hq : Nat.Prime q) {g : AffElem q}
    (hg : InCommSubgroup hq g) : IsTranslation g := by
  let _ : Fact q.Prime := ⟨hq⟩
  induction hg with
  | one => rfl
  | of_comm hcomm =>
    rcases hcomm with ⟨u, v, huv⟩
    rename_i k
    have ha : (affMul hq u v).a.val = (affMul hq (affMul hq k v) u).a.val :=
      congrArg (fun x => x.a.val) huv
    simp only [affMul] at ha
    have hz : ((u.a.val : ZMod q) * (v.a.val : ZMod q)) =
        ((k.a.val : ZMod q) * (v.a.val : ZMod q)) * (u.a.val : ZMod q) := by
      have hcast := congrArg (Nat.cast (R := ZMod q)) ha
      simpa [ZMod.natCast_mod] using hcast
    have hu0 : (u.a.val : ZMod q) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact u.ha (Nat.eq_zero_of_dvd_of_lt h0 u.a.isLt)
    have hv0 : (v.a.val : ZMod q) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact v.ha (Nat.eq_zero_of_dvd_of_lt h0 v.a.isLt)
    have hz1 : (1 : ZMod q) * ((v.a.val : ZMod q) * (u.a.val : ZMod q)) =
        (k.a.val : ZMod q) * ((v.a.val : ZMod q) * (u.a.val : ZMod q)) := by
      calc (1 : ZMod q) * ((v.a.val : ZMod q) * (u.a.val : ZMod q))
          = (u.a.val : ZMod q) * (v.a.val : ZMod q) := by ring
        _ = ((k.a.val : ZMod q) * (v.a.val : ZMod q)) * (u.a.val : ZMod q) := hz
        _ = (k.a.val : ZMod q) * ((v.a.val : ZMod q) * (u.a.val : ZMod q)) := by ring
    have hvu0 : (v.a.val : ZMod q) * (u.a.val : ZMod q) ≠ 0 := mul_ne_zero hv0 hu0
    have hk1 : (1 : ZMod q) = (k.a.val : ZMod q) := mul_right_cancel₀ hvu0 hz1
    have hval := congrArg ZMod.val hk1
    rw [ZMod.val_one, ZMod.val_natCast, Nat.mod_eq_of_lt k.a.isLt] at hval
    exact hval.symm
  | mul _ _ ih1 ih2 =>
    unfold IsTranslation at ih1 ih2
    simp only [IsTranslation, affMul, ih1, ih2, mul_one, Nat.mod_eq_of_lt hq.one_lt]

private lemma translation_isCommutator {q : Nat} (hq : Nat.Prime q) (hq2 : q % 2 = 1)
    {k : AffElem q} (hk : IsTranslation k) : IsCommutator hq k := by
  have h2lt : 2 < q := by
    have := hq.two_le
    omega
  let g : AffElem q := ⟨⟨2, h2lt⟩, ⟨0, hq.pos⟩, Nat.succ_ne_zero 1⟩
  let h : AffElem q := ⟨⟨1, hq.one_lt⟩, k.b, Nat.one_ne_zero⟩
  refine ⟨g, h, ?_⟩
  have hka : k.a.val = 1 := hk
  simp only [affMul, g, h]
  congr 1
  · apply Fin.ext
    simp [hka, Nat.mod_eq_of_lt h2lt]
  · apply Fin.ext
    simp [hka, two_mul]

private lemma affActIter_val {q : Nat} (hq : Nat.Prime q) {g : AffElem q}
    (ha : g.a.val = 1) :
    ∀ (n : Nat) (x : Fin q), (affActIter hq g n x).val = (x.val + n * g.b.val) % q
  | 0, x => by simp [affActIter, Nat.mod_eq_of_lt x.isLt]
  | n + 1, x => by
    have ih := affActIter_val hq ha n x
    simp only [affActIter, affAct, ha, one_mul, ih, Nat.mod_add_mod]
    congr 1
    ring

private lemma part1_proof : Part1 := by
  intro q hq hq2 g
  refine ⟨⟨inComm_isTranslation hq, fun hg => ?_⟩, translation_isCommutator hq hq2⟩
  exact InCommSubgroup.of_comm (translation_isCommutator hq hq2 hg)

private lemma part2_proof : Part2 := by
  intro q hq hq2 g hg hb
  have ha : g.a.val = 1 := inComm_isTranslation hq hg
  let _ : Fact q.Prime := ⟨hq⟩
  have hb0 : (g.b.val : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hb (Nat.eq_zero_of_dvd_of_lt h0 g.b.isLt)
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    let z : ZMod q := ((y.val : ZMod q) - (x.val : ZMod q)) * (g.b.val : ZMod q)⁻¹
    refine ⟨z.val, ZMod.val_lt z, ?_⟩
    apply Fin.ext
    rw [affActIter_val hq ha]
    have hz : ((x.val + z.val * g.b.val : Nat) : ZMod q) = (y.val : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val z]
      dsimp [z]
      rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one, add_sub_cancel]
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt] at hval
    exact hval
  · intro x
    apply Fin.ext
    rw [affActIter_val hq ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
  · intro x n hn0 hnq heq
    have hval := congrArg Fin.val heq
    rw [affActIter_val hq ha] at hval
    have hz : ((x.val + n * g.b.val : Nat) : ZMod q) = (x.val : ZMod q) := by
      have h1 := congrArg (Nat.cast (R := ZMod q)) hval
      simpa [ZMod.natCast_mod] using h1
    push_cast at hz
    have hmul : (n : ZMod q) * (g.b.val : ZMod q) = 0 := by
      have := congrArg (fun t => t - (x.val : ZMod q)) hz
      simpa using this
    rcases mul_eq_zero.mp hmul with hn | hbzero
    · rw [ZMod.natCast_eq_zero_iff] at hn
      exact Nat.not_dvd_of_pos_of_lt hn0 hnq hn
    · exact hb0 hbzero

private lemma sumFinNat_add_const :
    ∀ {r : Nat} (e : Fin r → Nat), (∀ i, 1 ≤ e i) →
      sumFinNat (fun i => e i - 1) + r = sumFinNat e
  | 0, _, _ => rfl
  | r + 1, e, he => by
    simp only [sumFinNat]
    have ih := sumFinNat_add_const (fun i : Fin r => e i.castSucc) (fun i => he i.castSucc)
    have hlast := he (Fin.last r)
    omega

private lemma part3_proof : Part3 := by
  intro q g hq hodd hg
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, g = a + 1 := ⟨g - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = b + 1 := ⟨q - 1, by omega⟩
  have hbase : 2 * (a + 1) - 2 = 2 * a := by omega
  have hbase' : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
  have hprod : (b + 1) * (2 * a) = 2 * a + 2 * (b * a) := by ring
  have hsingle : (b + 1) * a = a + b * a := by ring
  have hcoeff : (2 * a + 1) * b = 2 * (b * a) + b := by ring
  simp only [Nat.add_sub_cancel, hbase, hbase', hprod, hsingle, hcoeff, mul_assoc]
  refine ⟨?_, ?_⟩
  · intro u hu hu1
    omega
  · intro r g' e hr hg' he hsum hrh
    have hs := sumFinNat_add_const e he
    rw [hsum] at hs
    have hram : sumFinNat (fun i => e i - 1) = b + 1 - r := by omega
    rw [hram] at hrh
    have hdim : 2 * (g' - (a + 1)) = 2 * (b * a) + (b + 1 - r) := by omega
    refine ⟨hram, hdim, ?_, ?_⟩
    · omega
    · intro hr'
      subst r
      rw [Nat.add_sub_cancel] at hdim
      let k := b / 2
      have hb : b = 2 * k := by
        dsimp [k]
        omega
      have hba : b * a = 2 * (k * a) := by rw [hb, mul_assoc]
      have hpr : (2 * a + 1) * k = 2 * (k * a) + k := by ring
      have hfull : (b + 1) * (a + 1) = a + 1 + b * a + b := by ring
      change g' = (b + 1) * (a + 1) - k ∧
        g' - (a + 1) = (2 * a + 1) * k ∧
        g' - (a + 1) - b * a = k
      rw [hfull, hpr]
      omega

private lemma part4_proof : Part4 := by
  refine ⟨?_, ?_⟩
  · intro V W SV SW pull push q hq hpp
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    have hinv : ∀ v : V, SV.smul (q : ℚ)⁻¹ (push.toFun (pull.toFun v)) = v := by
      intro v
      rw [hpp v, SV.smul_smul, inv_mul_cancel₀ hq_ne, SV.one_smul]
    refine ⟨?_, ?_⟩
    · intro v₁ v₂ heq
      have h1 := congrArg (fun w => SV.smul (q : ℚ)⁻¹ (push.toFun w)) heq
      rw [hinv v₁, hinv v₂] at h1
      exact h1
    · intro w
      let v : V := SV.smul (q : ℚ)⁻¹ (push.toFun w)
      let p : W := SW.add (SW.neg (pull.toFun v)) w
      have hw : w = SW.add (pull.toFun v) p := by
        dsimp [p]
        rw [← SW.add_assoc, SW.add_neg, SW.zero_add]
      have hp : push.toFun p = SV.zero := by
        dsimp [p]
        rw [push.map_add, push.map_neg, hpp v]
        dsimp [v]
        rw [SV.smul_smul, mul_inv_cancel₀ hq_ne, SV.one_smul, SV.neg_add]
      refine ⟨v, p, hw, hp, ?_⟩
      intro v' p' hw' hp'
      have hv' : v' = v := by
        have hpush := congrArg push.toFun hw'
        rw [push.map_add, hpp v', hp', SV.add_zero] at hpush
        have hsm := congrArg (SV.smul (q : ℚ)⁻¹) hpush
        rw [SV.smul_smul, inv_mul_cancel₀ hq_ne, SV.one_smul] at hsm
        exact hsm.symm
      refine ⟨hv', ?_⟩
      subst hv'
      have h1 : SW.add (pull.toFun v) p' = SW.add (pull.toFun v) p := hw'.symm.trans hw
      have h2 := congrArg (SW.add (SW.neg (pull.toFun v))) h1
      rw [← SW.add_assoc, ← SW.add_assoc, SW.neg_add, SW.zero_add, SW.zero_add] at h2
      exact h2
  · intro q hq
    refine ⟨fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩, ?_, ?_⟩
    · intro x
      simp [Nat.mul_mod_right]
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl⟩
      intro h
      have := congrArg Fin.val h
      simp at this

end Mo335006Helper

theorem OMA.solution : type_of% @OMA.S_mo_335006.main :=
  ⟨Mo335006Helper.part1_proof, Mo335006Helper.part2_proof,
   Mo335006Helper.part3_proof, Mo335006Helper.part4_proof⟩
