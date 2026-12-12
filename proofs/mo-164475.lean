import OMAStatements.S_mo_164475
import Mathlib.Data.Fintype.Basic

namespace OMA.Helper_mo_164475

open OMA.S_mo_164475

private theorem inv_mul_eq_one {G : Type} (g : GrpData G) (a b : G) :
    g.mul (g.inv a) b = g.one ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (g.mul a) h
    rw [← g.mul_assoc, g.mul_inv, g.one_mul, g.mul_one] at h'
    exact h'.symm
  · rintro rfl
    exact g.inv_mul a

private theorem inv_one {G : Type} (g : GrpData G) : g.inv g.one = g.one := by
  have h := g.inv_mul g.one
  rwa [g.mul_one] at h

private theorem inv_mul_rev {G : Type} (g : GrpData G) (a b : G) :
    g.inv (g.mul a b) = g.mul (g.inv b) (g.inv a) := by
  have h : g.mul (g.mul a b) (g.mul (g.inv b) (g.inv a)) = g.one := by
    rw [g.mul_assoc a, ← g.mul_assoc b, g.mul_inv, g.one_mul, g.mul_inv]
  have h' := congrArg (g.mul (g.inv (g.mul a b))) h
  rw [← g.mul_assoc, g.inv_mul, g.one_mul, g.mul_one] at h'
  exact h'.symm

private theorem hom_one {G H : Type} {gG : GrpData G} {gH : GrpData H} {f : G → H}
    (hf : GrpHom gG gH f) : f gG.one = gH.one := by
  have h := hf.map_mul gG.one gG.one
  rw [gG.one_mul] at h
  have h' := congrArg (gH.mul (gH.inv (f gG.one))) h
  rw [gH.inv_mul, ← gH.mul_assoc, gH.inv_mul, gH.one_mul] at h'
  exact h'.symm

private theorem hom_inv {G H : Type} {gG : GrpData G} {gH : GrpData H} {f : G → H}
    (hf : GrpHom gG gH f) (a : G) : f (gG.inv a) = gH.inv (f a) := by
  have h := hf.map_mul (gG.inv a) a
  rw [gG.inv_mul, hom_one hf] at h
  have h' := congrArg (fun x => gH.mul x (gH.inv (f a))) h
  rw [gH.mul_assoc, gH.mul_inv, gH.mul_one, gH.one_mul] at h'
  exact h'.symm

private theorem act_inv_act {G B : Type} {g : GrpData G} {act : G → B → B}
    (hact : GrpAct g act) (a : G) (x : B) : act (g.inv a) (act a x) = x := by
  rw [← hact.act_mul, g.inv_mul, hact.act_one]

private theorem act_act_inv {G B : Type} {g : GrpData G} {act : G → B → B}
    (hact : GrpAct g act) (a : G) (x : B) : act a (act (g.inv a) x) = x := by
  rw [← hact.act_mul, g.mul_inv, hact.act_one]

private theorem subgrp_homKer {G Ω : Type} {gG : GrpData G} {gΩ : GrpData Ω} {κ : G → Ω}
    (hκ : GrpHom gG gΩ κ) : Subgrp gG (HomKer gΩ κ) where
  one_mem := hom_one hκ
  mul_mem ha hb := by
    change κ (gG.mul _ _) = gΩ.one
    rw [hκ.map_mul, ha, hb, gΩ.one_mul]
  inv_mem ha := by
    change κ (gG.inv _) = gΩ.one
    rw [hom_inv hκ, ha, inv_one]

private theorem subgrp_pointFix {G B : Type} {g : GrpData G} {act : G → B → B}
    (hact : GrpAct g act) (S : B → Prop) : Subgrp g (PointFix act S) where
  one_mem x _ := hact.act_one x
  mul_mem ha hb x hx := by
    rw [hact.act_mul, hb x hx, ha x hx]
  inv_mem ha x hx := by
    calc
      act (g.inv _) x = act (g.inv _) (act _ x) := by rw [ha x hx]
      _ = x := act_inv_act hact _ x

private theorem subgrp_inter {G : Type} {g : GrpData G} {H K : G → Prop}
    (hH : Subgrp g H) (hK : Subgrp g K) : Subgrp g (fun a => H a ∧ K a) where
  one_mem := ⟨hH.one_mem, hK.one_mem⟩
  mul_mem ha hb := ⟨hH.mul_mem ha.1 hb.1, hK.mul_mem ha.2 hb.2⟩
  inv_mem ha := ⟨hH.inv_mem ha.1, hK.inv_mem ha.2⟩

private theorem sameCoset_subgrp_ker {G Ω : Type} {gG : GrpData G} {gΩ : GrpData Ω}
    {H : G → Prop} {κ : G → Ω} (hH : Subgrp gG H) (hκ : GrpHom gG gΩ κ)
    {a b : G} (ha : H a) (hb : H b) :
    SameCoset gG (fun x => H x ∧ HomKer gΩ κ x) a b ↔ κ a = κ b := by
  change (H (gG.mul (gG.inv a) b) ∧ κ (gG.mul (gG.inv a) b) = gΩ.one) ↔ κ a = κ b
  rw [hκ.map_mul, hom_inv hκ, inv_mul_eq_one]
  exact ⟨And.right, fun h => ⟨hH.mul_mem (hH.inv_mem ha) hb, h⟩⟩

private theorem shift_at {n : Nat} {hn : 0 < n} (k i : Fin n) (t : Fin n → Int) :
    cycShift n hn k t i = t ((cycGrp n hn).mul i ((cycGrp n hn).inv k)) := by
  apply congrArg t
  apply Fin.ext
  exact (Nat.add_mod_mod _ _ _).symm

private theorem shift_fixed_forward {n : Nat} {hn : 0 < n} {t : Fin n → Int}
    {k : Fin n} (h : cycShift n hn k t = t) (i : Fin n) :
    t ((cycGrp n hn).mul i k) = t i := by
  let g := cycGrp n hn
  have hi := congrFun h (g.mul i k)
  rw [shift_at] at hi
  change t (g.mul (g.mul i k) (g.inv k)) = t (g.mul i k) at hi
  rw [g.mul_assoc, g.mul_inv, g.mul_one] at hi
  exact hi.symm

private theorem shift_unique_zero {n : Nat} {hn : 0 < n} (k : Fin n)
    (a b : Int) (hab : b ≠ a)
    (h : cycShift n hn k (fun i => if i.val = 0 then a else b) =
      fun i => if i.val = 0 then a else b) : k = ⟨0, hn⟩ := by
  let g := cycGrp n hn
  have hz := shift_fixed_forward h g.one
  change (if (g.mul g.one k).val = 0 then a else b) =
    (if g.one.val = 0 then a else b) at hz
  rw [g.one_mul] at hz
  change (if k.val = 0 then a else b) = a at hz
  apply Fin.ext
  change k.val = 0
  split at hz
  · assumption
  · exact (hab hz).elim

end OMA.Helper_mo_164475

open OMA.Helper_mo_164475 OMA.S_mo_164475 in
theorem OMA.solution : type_of% @OMA.S_mo_164475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G Ω B gG gΩ κ act G' N S hκ hact hG' hsurj
    have hKer := subgrp_homKer hκ
    have hGS := subgrp_pointFix hact S
    refine ⟨subgrp_inter hG' hKer, hGS, subgrp_inter hGS hKer, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb
      exact sameCoset_subgrp_ker hG' hκ ha hb
    · intro a b ha hb
      exact sameCoset_subgrp_ker hGS hκ ha hb
    · intro a _
      obtain ⟨b, hb, hba⟩ := hsurj (κ a)
      refine ⟨b, hb, hba, ?_⟩
      intro c hc hca
      exact (sameCoset_subgrp_ker hG' hκ hb hc).2 (hba.trans hca.symm)
    · intro a b a' b' ha hb ha' hb' h₁ h₂
      constructor
      · exact (sameCoset_subgrp_ker hGS hκ ha hb).trans
          ((by rw [h₁, h₂] : κ a = κ b ↔ κ a' = κ b').trans
            (sameCoset_subgrp_ker hG' hκ ha' hb').symm)
      · rw [hκ.map_mul, hκ.map_mul, h₁, h₂]
    · intro hN ω
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨b, p, hbN, hbS, hp, rfl⟩ := hN a ha
        refine ⟨b, hbN, hbS, ?_⟩
        rw [hκ.map_mul, hp.2, gΩ.mul_one]
      · rintro ⟨b, _, hb, h⟩
        exact ⟨b, hb, h⟩
  · intro W Ω A gW gΩ α hα act a0 g hact hpara
    have hSnd : GrpHom g gΩ Prod.snd := ⟨fun _ _ => rfl⟩
    have hprod (w : W) (ω : Ω) : g.mul (w, gΩ.one) (gW.one, ω) = (w, ω) := by
      apply Prod.ext
      · change gW.mul w (α gΩ.one gW.one) = w
        rw [hα.act_one, gW.mul_one]
      · exact gΩ.one_mul ω
    have hpoint (w : W) (y : A) (hy : a0 y) (hwy : a0 (act (w, gΩ.one) y)) :
        act (w, gΩ.one) y = y := by
      apply hpara.2 w (fun z => z = y) _ _ y rfl
      · rintro z rfl
        exact hy
      · rintro z rfl
        exact hwy
    have hsplit (S : A → Prop) (hS : ∀ x, S x → a0 x) (w : W) (ω : Ω) :
        PointFix act S (w, ω) ↔
          PointFix act S (w, gΩ.one) ∧ PointFix act S (gW.one, ω) := by
      constructor
      · intro h
        have hω : PointFix act S (gW.one, ω) := by
          intro x hx
          have he : act (w, gΩ.one) (act (gW.one, ω) x) = x := by
            rw [← hact.act_mul, hprod, h x hx]
          have hwy : a0 (act (w, gΩ.one) (act (gW.one, ω) x)) := he.symm ▸ hS x hx
          exact (hpoint w _ (hpara.1 ω x (hS x hx)) hwy).symm.trans he
        refine ⟨?_, hω⟩
        intro x hx
        calc
          act (w, gΩ.one) x = act (w, gΩ.one) (act (gW.one, ω) x) := by rw [hω x hx]
          _ = act (w, ω) x := by rw [← hact.act_mul, hprod]
          _ = x := h x hx
      · rintro ⟨hw, hω⟩ x hx
        rw [← hprod, hact.act_mul, hω x hx, hw x hx]
    have himage (S : A → Prop) (hS : ∀ x, S x → a0 x) (ω : Ω) :
        (∃ x : W × Ω, PointFix act S x ∧ x.2 = ω) ↔ PointFix act S (gW.one, ω) := by
      constructor
      · rintro ⟨⟨w, η⟩, hw, rfl⟩
        exact ((hsplit S hS w η).1 hw).2
      · intro hω
        exact ⟨(gW.one, ω), hω, rfl⟩
    refine ⟨?_, ?_⟩
    · intro S hS
      refine ⟨hsplit S hS, ?_, himage S hS⟩
      intro x y hx hy
      exact sameCoset_subgrp_ker (subgrp_pointFix hact S) hSnd hx hy
    · intro S w hS wS ω
      let a : W × Ω := (w, gΩ.one)
      apply Iff.trans _ (himage S hS ω)
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨g.mul (g.inv a) (g.mul x a), ?_, ?_⟩
        · intro z hz
          have hm : wS (act a z) := by
            change S (act (g.inv a) (act a z))
            rwa [act_inv_act hact]
          rw [hact.act_mul, hact.act_mul, hx (act a z) hm, act_inv_act hact]
        · change gΩ.mul (gΩ.inv gΩ.one) (gΩ.mul x.2 gΩ.one) = x.2
          rw [inv_one, gΩ.one_mul, gΩ.mul_one]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨g.mul a (g.mul x (g.inv a)), ?_, ?_⟩
        · intro z hz
          change S (act (g.inv a) z) at hz
          rw [hact.act_mul, hact.act_mul, hx _ hz, act_act_inv hact]
        · change gΩ.mul gΩ.one (gΩ.mul x.2 (gΩ.inv gΩ.one)) = x.2
          rw [inv_one, gΩ.one_mul, gΩ.mul_one]
  · intro n hn
    let g := cycGrp n hn
    have hcomm (a b : Fin n) : g.mul a b = g.mul b a := by
      apply Fin.ext
      change (a.val + b.val) % n = (b.val + a.val) % n
      rw [Nat.add_comm]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro t
        funext i
        rw [shift_at]
        change t (g.mul i (g.inv g.one)) = t i
        rw [inv_one, g.mul_one]
      · intro a b t
        funext i
        simp only [shift_at]
        change t (g.mul i (g.inv (g.mul a b))) =
          t (g.mul (g.mul i (g.inv a)) (g.inv b))
        rw [inv_mul_rev, hcomm (g.inv b) (g.inv a), g.mul_assoc]
    · constructor
      · intro i
        show g.mul i g.one = i
        exact g.mul_one i
      · intro a b i
        change g.mul i (g.mul a b) = g.mul (g.mul i b) a
        rw [g.mul_assoc, hcomm a b]
    · intro t k ht i
      change (0 < t i) ↔ (0 < t (g.mul i k))
      rw [shift_fixed_forward ht i]
    · intro k
      rfl
    · intro k hk
      exact shift_unique_zero k 1 0 (by decide) hk
    · intro _
      constructor
      · intro k i
        change (0 < (if i.val = 0 then (2 : Int) else 1)) ↔
          (0 < (if (g.mul i k).val = 0 then (2 : Int) else 1))
        split <;> split <;> decide
      · intro k hk
        exact shift_unique_zero k 2 1 (by decide) hk
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      rintro ⟨a, s⟩ ⟨b, t⟩
      have ha' : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb' : b % 2 = 0 ∨ b % 2 = 1 := by omega
      cases s <;> cases t <;> dsimp [pgl2WeylGrp, boolGrp, pgl2Kappa] <;>
        rcases ha' with ha | ha <;> rcases hb' with hb | hb <;>
        simp [Int.add_emod, Int.sub_emod, ha, hb]
    · constructor
      · intro x
        dsimp [pgl2WeylGrp, pgl2Act]
        omega
      · rintro ⟨a, s⟩ ⟨b, t⟩ x
        cases s <;> cases t <;> dsimp [pgl2WeylGrp, pgl2Act] <;> omega
    · rintro ⟨m, s⟩ hw
      have h := hw 0 rfl
      have hm : m = 0 := by
        cases s <;> dsimp [pgl2Act] at h <;> omega
      subst m
      rfl
    · intro b
      cases b
      · refine ⟨(0, true), ?_, rfl⟩
        intro t ht
        cases ht
        rfl
      · refine ⟨(1, false), ?_, rfl⟩
        intro t ht
        cases ht
        rfl
    · refine ⟨by decide, ?_⟩
      intro b
      cases b
      · refine ⟨(0, true), ?_, rfl⟩
        intro t ht
        cases ht
        rfl
      · refine ⟨(3, false), ?_, rfl⟩
        intro t ht
        cases ht
        rfl
    · rintro ⟨m, s⟩ hw
      have h₀ := hw 0 (Or.inl rfl)
      have h₂ := hw 2 (Or.inr (Or.inl rfl))
      cases s <;> dsimp [pgl2Act] at h₀ h₂
      · omega
      · have hm : m = 0 := by omega
        subst m
        rfl
    · refine ⟨?_, rfl, ?_⟩
      · intro x
        dsimp [pgl2TwoAlcoves, pgl2Act]
        omega
      · intro h
        have h₀ := h 0 (Or.inl rfl)
        dsimp [pgl2Act] at h₀
        omega
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [funext_iff]
      decide
    · simp only [funext_iff]
      decide
    · unfold SetStab barySupport
      decide
    · simp only [funext_iff]
      decide
    · intro k
      rfl
