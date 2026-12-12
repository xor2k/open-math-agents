import OMAStatements.S_mo_352639

namespace OMA.S_mo_352639_proof

open OMA.S_mo_352639

section Extension

variable {G H : Type} {gG : Grp G} {gH : Grp H}
variable (ext : CentralZ2Ext G H gG gH)

private lemma incl_inj {a b : Bool} (h : ext.incl a = ext.incl b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (ext.incl_true_ne (h.symm.trans ext.incl_false))
  · exact False.elim (ext.incl_true_ne (h.trans ext.incl_false))
  · rfl

private lemma shift_inj {a b : Bool} {x : H}
    (h : gH.mul (ext.incl a) x = gH.mul (ext.incl b) x) : a = b := by
  apply incl_inj ext
  have e := congrArg (fun t => gH.mul t (gH.inv x)) h
  change gH.mul (gH.mul (ext.incl a) x) (gH.inv x) =
    gH.mul (gH.mul (ext.incl b) x) (gH.inv x) at e
  simpa only [gH.mul_assoc, gH.mul_inv, gH.mul_one] using e

private lemma shift_mul (a b : Bool) (x y : H) :
    gH.mul (gH.mul (ext.incl a) x) (gH.mul (ext.incl b) y) =
      gH.mul (ext.incl (xor a b)) (gH.mul x y) := by
  rw [gH.mul_assoc, ← gH.mul_assoc x (ext.incl b) y, ← ext.incl_central b x,
    gH.mul_assoc (ext.incl b) x y, ← gH.mul_assoc, ext.incl_mul]

private lemma factor {x y : H} (h : ext.proj x = ext.proj y) :
    ∃ b, x = gH.mul (ext.incl b) y := by
  obtain ⟨b, hb⟩ := ext.ker_exact (gH.mul x (gH.inv y)) (by
    rw [ext.proj_mul, ext.proj_inv, h, gG.mul_inv])
  refine ⟨b, ?_⟩
  have e := congrArg (fun t => gH.mul t y) hb
  change gH.mul (gH.mul x (gH.inv y)) y = gH.mul (ext.incl b) y at e
  simpa only [gH.mul_assoc, gH.inv_mul, gH.mul_one] using e

private lemma factor_family {I : Type} {s t : I → I → H}
    (h : ∀ i j, ext.proj (t i j) = ext.proj (s i j)) :
    ∃ b : I → I → Bool, ∀ i j, t i j = gH.mul (ext.incl (b i j)) (s i j) :=
  ⟨fun i j => Classical.choose (factor ext (h i j)),
    fun i j => Classical.choose_spec (factor ext (h i j))⟩

private lemma xor_four (a b c d : Bool) (h : xor d b = xor a c) :
    xor (xor a b) (xor c d) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma xor_eq_iff (a b c w : Bool) :
    xor (xor a b) w = c ↔ w = xor b (xor c a) := by
  cases a <;> cases b <;> cases c <;> cases w <;> decide

private lemma obstruction {I : Type} {cov : CechCover I} (c : Cech1Cocycle gG cov) :
    ∃ w : I → I → I → Bool,
      IsW2Obstruction gG gH ext c w ∧ IsZ2Cocycle cov w ∧
        (Nonempty (FlagDoubleCoverLift gG gH ext c) ↔ IsZ2Coboundary cov w) := by
  classical
  let s : I → I → H := fun i j => ext.sec (c.g i j)
  have hs (i j : I) : ext.proj (s i j) = c.g i j := ext.proj_sec _
  have hsdiag (i : I) : s i i = gH.one := by
    dsimp [s]
    rw [c.diag, ext.sec_one]
  have hf (i j k : I) (h : cov.ov3 i j k) :
      ∃ z, gH.mul (s i j) (s j k) = gH.mul (ext.incl z) (s i k) := by
    apply factor ext
    rw [ext.proj_mul, hs, hs, hs, c.cocycle i j k h]
  let w : I → I → I → Bool := fun i j k =>
    if h : cov.ov3 i j k then Classical.choose (hf i j k h) else false
  have hw (i j k : I) (h : cov.ov3 i j k) :
      gH.mul (s i j) (s j k) = gH.mul (ext.incl (w i j k)) (s i k) := by
    simpa only [w, dif_pos h] using Classical.choose_spec (hf i j k h)
  have hmul (b : I → I → Bool) (i j k : I) (h : cov.ov3 i j k) :
      gH.mul (gH.mul (ext.incl (b i j)) (s i j))
          (gH.mul (ext.incl (b j k)) (s j k)) =
        gH.mul (ext.incl (xor (xor (b i j) (b j k)) (w i j k))) (s i k) := by
    rw [shift_mul ext, hw i j k h, ← gH.mul_assoc, ext.incl_mul]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j k h
    change ext.incl (w i j k) = gH.mul (gH.mul (s i j) (s j k)) (gH.inv (s i k))
    rw [hw i j k h, gH.mul_assoc, gH.mul_inv, gH.mul_one]
  · intro i j k l hjkl hikl hijl hijk
    have hl : gH.mul (gH.mul (s i j) (s j k)) (s k l) =
        gH.mul (ext.incl (xor (w i j k) (w i k l))) (s i l) := by
      rw [hw i j k hijk, gH.mul_assoc, hw i k l hikl, ← gH.mul_assoc, ext.incl_mul]
    have hr : gH.mul (gH.mul (s i j) (s j k)) (s k l) =
        gH.mul (ext.incl (xor (w j k l) (w i j l))) (s i l) := by
      rw [gH.mul_assoc, hw j k l hjkl, ← gH.mul_assoc (s i j),
        ← ext.incl_central (w j k l) (s i j), gH.mul_assoc (ext.incl (w j k l)),
        hw i j l hijl, ← gH.mul_assoc, ext.incl_mul]
    exact xor_four _ _ _ _ (shift_inj ext (hl.symm.trans hr))
  · constructor
    · rintro ⟨L⟩
      obtain ⟨b, hb⟩ := factor_family ext
        (fun i j => (L.proj_eq i j).trans (hs i j).symm)
      refine ⟨b, ?_, ?_⟩
      · intro i
        have e := hb i i
        rw [L.diag, hsdiag, gH.mul_one, ← ext.incl_false] at e
        exact incl_inj ext e.symm
      · intro i j k h
        have e := L.cocycle i j k h
        rw [hb i j, hb j k, hb i k, hmul b i j k h] at e
        exact (xor_eq_iff _ _ _ _).mp (shift_inj ext e)
    · rintro ⟨b, hd, hb⟩
      exact ⟨{
        gtilde := fun i j => gH.mul (ext.incl (b i j)) (s i j)
        proj_eq := fun i j => by rw [ext.proj_mul, ext.proj_incl, hs, gG.one_mul]
        diag := fun i => by rw [hd, ext.incl_false, hsdiag, gH.one_mul]
        cocycle := fun i j k h => by
          rw [hmul b i j k h, (xor_eq_iff _ _ _ _).mpr (hb i j k h)]
      }⟩

private lemma gauge {I : Type} {cov : CechCover I} {c : Cech1Cocycle gG cov}
    (L₁ L₂ : FlagDoubleCoverLift gG gH ext c) :
    ∃ z : Cech1Cocycle z2Grp cov,
      (∀ i j : I, L₂.gtilde i j = gH.mul (ext.incl (z.g i j)) (L₁.gtilde i j)) ∧
      (LiftEquivalent gG gH ext L₁ L₂ ↔
        ∃ b : I → Bool, ∀ i j : I, z.g i j = xor (b i) (b j)) := by
  obtain ⟨f, hf⟩ := factor_family ext
    (fun i j => (L₂.proj_eq i j).trans (L₁.proj_eq i j).symm)
  let z : Cech1Cocycle z2Grp cov := {
    g := f
    diag := fun i => by
      have e := hf i i
      rw [L₂.diag, L₁.diag, gH.mul_one, ← ext.incl_false] at e
      exact incl_inj ext e.symm
    cocycle := fun i j k h => by
      have e := L₂.cocycle i j k h
      rw [hf i j, hf j k, hf i k, shift_mul ext, L₁.cocycle i j k h] at e
      exact shift_inj ext e
  }
  refine ⟨z, hf, ?_⟩
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun i j => shift_inj ext ((hf i j).symm.trans (hb i j))⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun i j => (hf i j).trans
      (congrArg (fun a => gH.mul (ext.incl a) (L₁.gtilde i j)) (hb i j))⟩

private def asSpin {I : Type} {cov : CechCover I} {c : Cech1Cocycle gG cov}
    (L : FlagDoubleCoverLift gG gH ext c) : PrincipalSpinBundle gG gH ext c where
  trans := L.gtilde
  proj_trans := L.proj_eq
  diag := L.diag
  cocycle := L.cocycle
  right_action_equivariant i j x h := (gH.mul_assoc (L.gtilde i j) x h).symm

end Extension

private lemma rp2_parity
    (a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : Bool) :
    xor (xor a12 (xor a02 a01))
    (xor (xor a23 (xor a03 a02))
    (xor (xor a34 (xor a04 a03))
    (xor (xor a45 (xor a05 a04))
    (xor (xor a15 (xor a05 a01))
    (xor (xor a24 (xor a14 a12))
    (xor (xor a35 (xor a25 a23))
    (xor (xor a34 (xor a14 a13))
    (xor (xor a45 (xor a25 a24))
         (xor a35 (xor a15 a13)))))))))) = false := by
  calc
    _ = xor (xor a01 a01) (xor (xor a02 a02) (xor (xor a03 a03)
        (xor (xor a04 a04) (xor (xor a05 a05) (xor (xor a12 a12)
        (xor (xor a13 a13) (xor (xor a14 a14) (xor (xor a15 a15)
        (xor (xor a23 a23) (xor (xor a24 a24) (xor (xor a25 a25)
        (xor (xor a34 a34) (xor (xor a35 a35) (xor a45 a45)))))))))))))) := by
      letI : Std.Associative (xor : Bool → Bool → Bool) := ⟨Bool.xor_assoc⟩
      letI : Std.Commutative (xor : Bool → Bool → Bool) := ⟨Bool.xor_comm⟩
      ac_rfl
    _ = false := by simp only [Bool.xor_self, Bool.false_xor]

private lemma rp2_no_cob (w : Fin 6 → Fin 6 → Fin 6 → Bool)
    (hw : IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w) :
    ¬ IsZ2Coboundary rp2Cover w := by
  rintro ⟨b, _, hb⟩
  have value (i j k : Fin 6) (h : rp2Cover.ov3 i j k) (v : Bool)
      (e : z4Grp.mul
        (z4Grp.mul (z4Ext.sec (witnessNonSpinCocycle.g i j))
          (z4Ext.sec (witnessNonSpinCocycle.g j k)))
        (z4Grp.inv (z4Ext.sec (witnessNonSpinCocycle.g i k))) = z4Ext.incl v) :
      xor (b j k) (xor (b i k) (b i j)) = v :=
    (hb i j k h).symm.trans (incl_inj z4Ext ((hw i j k h).trans e))
  have e012 := value 0 1 2 rfl false rfl
  have e023 := value 0 2 3 rfl false rfl
  have e034 := value 0 3 4 rfl true rfl
  have e045 := value 0 4 5 rfl false rfl
  have e015 := value 0 1 5 rfl false rfl
  have e124 := value 1 2 4 rfl false rfl
  have e235 := value 2 3 5 rfl false rfl
  have e134 := value 1 3 4 rfl false rfl
  have e245 := value 2 4 5 rfl false rfl
  have e135 := value 1 3 5 rfl false rfl
  have e := rp2_parity (b 0 1) (b 0 2) (b 0 3) (b 0 4) (b 0 5)
    (b 1 2) (b 1 3) (b 1 4) (b 1 5) (b 2 3) (b 2 4) (b 2 5)
    (b 3 4) (b 3 5) (b 4 5)
  rw [e012, e023, e034, e045, e015, e124, e235, e134, e245, e135] at e
  exact (by decide : true ≠ false) e

end OMA.S_mo_352639_proof

open OMA.S_mo_352639 OMA.S_mo_352639_proof in
theorem OMA.solution : type_of% @OMA.S_mo_352639.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H gG gH ext I cov c
    exact obstruction ext c
  · intro GLP GLPt SO Spin BPlus gGL gGLt gSO gSpin gB setup I cov cSO cGL
    refine ⟨fun i j => setup.gs_on_SO (cSO.g i j), ?_, ?_, gauge setup.extSO⟩
    · intro P
      exact ⟨{
        gtilde := fun i j => setup.inclSpin (P.trans i j)
        proj_eq := fun i j => by
          change setup.extGL.proj (setup.inclSpin (P.trans i j)) = setup.inclSO (cSO.g i j)
          rw [setup.incl_compat, P.proj_trans]
        diag := fun i => by rw [P.diag, setup.inclSpin_one]
        cocycle := fun i j k h => by rw [← setup.inclSpin_mul, P.cocycle i j k h]
      }⟩
    · exact fun L => ⟨asSpin setup.extSO L⟩
  · intro GLP GLPt W gGL gGLt gW extGL rho hrho_one hrho_mul I cov cGL L
    exact ⟨{
      g := fun i j => rho (L.gtilde i j)
      diag := fun i => by rw [L.diag, hrho_one]
      cocycle := fun i j k h => by rw [← hrho_mul, L.cocycle i j k h]
    }, fun _ _ => rfl⟩
  · let trivialLift : FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessSpinCocycle := {
      gtilde := fun _ _ => 0
      proj_eq := fun _ _ => rfl
      diag := fun _ => rfl
      cocycle := fun _ _ _ _ => rfl
    }
    obtain ⟨w, hw, _, hlift⟩ := obstruction z4Ext witnessNonSpinCocycle
    have noLift : ¬ Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessNonSpinCocycle) :=
      fun h => rp2_no_cob w hw (hlift.mp h)
    refine ⟨⟨trivialLift⟩, ⟨asSpin z4Ext trivialLift⟩, rp2_no_cob, noLift, ?_⟩
    rintro ⟨P⟩
    exact noLift ⟨{
      gtilde := P.trans
      proj_eq := P.proj_trans
      diag := P.diag
      cocycle := P.cocycle
    }⟩
