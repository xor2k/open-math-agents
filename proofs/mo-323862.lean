import OMAStatements.S_mo_323862
import Mathlib.Data.Int.Basic

open OMA.S_mo_323862

namespace TateProof

variable {K M Q : Type}

private lemma cancelNeg (G : AbGroup M) (x y : M) :
    G.add (G.add x (G.neg y)) y = x := by
  rw [G.add_assoc, G.add_left_neg, G.add_zero]

private lemma cancelRight (G : AbGroup M) (x y z : M)
    (h : G.add x z = G.add y z) : x = y := by
  have e := congrArg (fun t => G.add t (G.neg z)) h
  rw [G.add_assoc, G.add_assoc, G.add_comm z (G.neg z),
    G.add_left_neg, G.add_zero, G.add_zero] at e
  exact e

private lemma fiber (S : ConnectedEtaleSES K M Q) (x y : M)
    (h : S.proj.toFun x = S.proj.toFun y) :
    ∃ k, S.GM.add (S.incl.toFun k) y = x := by
  have e := cancelNeg S.GM x y
  obtain ⟨k, hk⟩ := S.exact_at_M (S.GM.add x (S.GM.neg y)) (by
    apply cancelRight S.GQ _ _ (S.proj.toFun y)
    rw [← S.proj.map_add, e, S.GQ.zero_add, h])
  exact ⟨k, by rw [hk, e]⟩

private lemma divZero (q : Int) : IntDiv q 0 :=
  ⟨0, (Int.mul_zero q).symm⟩

private lemma notOne {q : Int} (hq : 1 < q) (h : IntDiv q 1) : False :=
  (Int.not_le.mpr hq) (Int.le_of_dvd (by decide : (0 : Int) < 1) h)

private lemma diff {q c x y : Int} (hx : IntDiv q x) (hy : IntDiv q y) :
    IntDiv q ((c + x) - (c + y)) := by
  have e : c + x - (c + y) = x - y := by omega
  rw [e]
  exact Int.dvd_sub (show q ∣ x from hx) (show q ∣ y from hy)

private lemma splitDiff (q : Int) (v : Int × Int) :
    cmL2Split q v ↔ IntDiv q (v.1 - v.2) := by
  constructor
  · rintro ⟨c, w, hw, rfl⟩
    exact diff hw.1 hw.2
  · intro h
    refine ⟨v.2, (v.1 - v.2, 0), ⟨h, divZero q⟩, ?_⟩
    apply Prod.ext <;> dsimp <;> omega

end TateProof

open TateProof

theorem OMA.solution : type_of% @OMA.S_mo_323862.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K₁ M₁ Q₁ K₂ M₂ Q₂ D
    refine ⟨?_, ?_, ?_⟩
    · intro a b h
      apply D.ses₁.incl_inj
      apply D.fTot_inj
      rw [D.comm_left, D.comm_left, h]
    · constructor
      · intro sur
        constructor
        · intro a b h
          obtain ⟨x, hx⟩ := D.ses₁.proj_surj a
          obtain ⟨y, hy⟩ := D.ses₁.proj_surj b
          obtain ⟨k, hk⟩ := fiber D.ses₂ (D.fTot.toFun x) (D.fTot.toFun y)
            (by rw [D.comm_right, D.comm_right, hx, hy, h])
          obtain ⟨l, hl⟩ := sur k
          have e : D.ses₁.GM.add (D.ses₁.incl.toFun l) y = x := by
            apply D.fTot_inj
            rw [D.fTot.map_add, D.comm_left, hl, hk]
          rw [← hx, ← e, D.ses₁.proj.map_add, D.ses₁.proj_incl, D.ses₁.GQ.zero_add, hy]
        · rintro m ⟨q, hq⟩
          obtain ⟨x, hx⟩ := D.ses₁.proj_surj q
          obtain ⟨k, hk⟩ := fiber D.ses₂ m (D.fTot.toFun x)
            (by rw [D.comm_right, hx, hq])
          obtain ⟨l, hl⟩ := sur k
          exact ⟨D.ses₁.GM.add (D.ses₁.incl.toFun l) x, by
            rw [D.fTot.map_add, D.comm_left, hl, hk]⟩
      · rintro ⟨inj, lift⟩ k
        obtain ⟨m, hm⟩ := lift (D.ses₂.incl.toFun k)
          ⟨D.ses₁.GQ.zero, by rw [D.fEt.map_zero, D.ses₂.proj_incl]⟩
        obtain ⟨l, hl⟩ := D.ses₁.exact_at_M m (by
          apply inj
          rw [← D.comm_right, hm, D.ses₂.proj_incl, D.fEt.map_zero])
        exact ⟨l, D.ses₂.incl_inj _ _ (by rw [← D.comm_left, hl, hm])⟩
    · intro h₁ h₂
      constructor
      · intro sur m
        obtain ⟨k, hk⟩ := D.ses₂.exact_at_M m (h₂ _)
        obtain ⟨l, hl⟩ := sur k
        exact ⟨D.ses₁.incl.toFun l, by rw [D.comm_left, hl, hk]⟩
      · intro sur k
        obtain ⟨m, hm⟩ := sur (D.ses₂.incl.toFun k)
        obtain ⟨l, hl⟩ := D.ses₁.exact_at_M m (h₁ _)
        exact ⟨l, D.ses₂.incl_inj _ _ (by rw [← D.comm_left, hl, hm])⟩
  · intro q hq
    refine ⟨?_, splitDiff q, ?_, ?_, fun _ _ h => h.2, fun _ h => h.2,
      divZero q, fun h => notOne hq h.1⟩
    · intro v h
      exact ⟨0, v, h, by simp⟩
    · intro a
      rw [splitDiff]
      change IntDiv q (a - 0) ↔ IntDiv q a ∧ IntDiv q 0
      rw [Int.sub_zero]
      exact ⟨fun h => ⟨h, divZero q⟩, fun h => h.1⟩
    · intro b
      exact ⟨b, b, (0, 0), ⟨divZero q, divZero q⟩, by simp⟩
  · intro g q hg hq
    let j : Fin g := ⟨0, hg⟩
    have incl : ∀ v, cmL1Dim g q v → cmL2Dim g q v := by
      intro v h
      exact ⟨0, v, h, fun i => (Int.zero_add _).symm, fun i => (Int.zero_add _).symm⟩
    refine ⟨incl, ⟨?_, fun h => notOne hq (h.1 j)⟩, ?_⟩
    · exact ⟨1, (fun _ => 0, fun _ => 0),
        ⟨fun _ => divZero q, fun _ => divZero q⟩, fun _ => rfl, fun _ => rfl⟩
    · intro u
      refine ⟨?_, incl _⟩
      rintro ⟨c, w, hw, hx, hy⟩
      refine ⟨?_, fun _ => divZero q⟩
      intro i
      have h := diff (c := c) (hw.1 i) (hw.2 j)
      rw [← hx i, ← hy j] at h
      simpa using h
