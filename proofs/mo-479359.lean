import OMAStatements.S_mo_479359
import Mathlib.Data.Nat.Init

open OMA.S_mo_479359

namespace RowProof

private theorem lower {R M : Nat → Type} {gR : GrRing R} {gM : GrMod gR M}
    {F : Nat → ∀ n, M n → Prop} (h : MultDescFilt gR gM F)
    {p t n : Nat} {x : M n} (hp : p ≤ t) (hx : F t n x) : F p n x := by
  induction t, hp using Nat.le_induction with
  | base => exact hx
  | succ t _ ih => exact ih (h.desc t n hx)

private theorem transport {R M : Nat → Type} {gR : GrRing R} (gM : GrMod gR M)
    (F : Nat → ∀ n, M n → Prop) {i j : Nat} (e : i = j) (p : Nat) (x y : M j)
    (h : F p j (gM.ab.add x (gM.ab.neg y))) :
    F p i (gM.ab.add (e ▸ x) (gM.ab.neg (e ▸ y))) := by
  cases e
  exact h

private theorem survive {R : Nat → Type} {gR : GrRing R} {E : Nat → Nat → Nat → Type}
    (S : SpecSeqData R gR E) (n : Nat) (b : E 2 0 n)
    (hin : ∀ r p (x : E r p n), 2 ≤ r → S.imD r p n x → x = (S.ab r p n).zero 0)
    (hb : b ≠ (S.ab 2 0 n).zero 0) (r : Nat) (hr : 2 ≤ r)
    (k : Nat) (c : R k) (hc : c ≠ gR.ab.zero k) :
    S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0 := by
  rw [← S.proj_smul]
  induction r, hr using Nat.le_induction with
  | base =>
    rw [S.proj_two]
    exact S.e2_free k n c b hc hb
  | succ r hr ih =>
    intro h
    apply ih
    exact ((S.proj_succ_zero_iff r (k + 0) n (S.smul c b) hr).mp h).elim
      id (hin r (k + 0) _ hr)

end RowProof

theorem OMA.solution : type_of% @OMA.S_mo_479359.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R M gR gM F h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q n x hx
      exact RowProof.lower h (show n - (q + 1) ≤ n - q by omega) hx
    · exact fun q n => h.zero_mem (n - q) n
    · exact fun q n x y hx hy => h.add_mem (n - q) n hx hy
    · intro q k n r x hx
      exact RowProof.lower h (show k + n - q ≤ k + (n - q) by omega)
        (h.mult k (n - q) n r hx)
    · intro p q x
      unfold rowFilt
      constructor
      · rw [show p + q - q = p by omega]
      · intro hq
        rw [show p + q - (q - 1) = p + 1 by omega]
    · intro k p q r x y hxy
      unfold GrEquiv at *
      apply RowProof.transport gM F (Nat.add_assoc k p q) (k + p + 1)
        (gM.smul r x) (gM.smul r y)
      rw [← gM.smul_neg, ← gM.smul_add]
      exact h.mult k (p + 1) (p + q) r hxy
    · intro n a ha k r hr he
      apply ha k r hr
      rw [he]
      exact h.zero_mem _ _
  · intro R H B gR gH gB piStar iStar hmul hpi
    have vanish : ∀ {k n} (r : R k) (a : H n), 1 ≤ k →
        iStar (gH.mul (piStar r) a) = gB.ab.zero (k + n) := by
      intro k n r a hk
      rw [hmul, hpi r hk, gB.zero_mul]
    refine ⟨vanish, ?_⟩
    intro gBMod k n r a hk hne hlin
    exact hne ((hlin r a).symm.trans (vanish r a hk))
  · intro R gR E S
    refine ⟨?_, RowProof.survive S⟩
    intro n b htop
    apply RowProof.survive S n b
    intro r p x hr
    exact S.imD_vanish_of_row_zero r p n x hr
      (S.row_zero_prop r (n + r - 1) hr (htop _ (by omega)))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, ?_⟩, ?_⟩
    · intro h
      exact (by decide : (1 : Int) ≠ 0) (congrArg PolyT.val h)
    · intro n x
      rfl
    · intro k n r x
      change borelD (k + n) (borelMod.smul r x) = borelMod.smul r (borelD n x)
      simp only [borelD, borelMod, Int.mul_zero]
    · intro n r
      rfl
    · intro n r hr h
      cases n with
      | zero => exact h
      | succ m =>
        obtain ⟨y, hy⟩ := h
        have hv : r.val = 0 := congrArg BorelCochain.c0 hy.symm
        apply hr
        cases r
        congr 1
    · rintro ⟨y, hy⟩
      have hv : y.c3 = 1 := congrArg BorelCochain.c2 hy
      rw [y.hc3 (Or.inr (by decide))] at hv
      exact (by decide : (0 : Int) ≠ 1) hv
    · exact ⟨⟨0, 0, 1, fun _ => rfl, fun _ => rfl, fun h => ((by decide : ¬ (3 % 2 = 0 ∨ 3 < 3)) h).elim⟩, rfl⟩
