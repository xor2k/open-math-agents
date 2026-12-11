import OMAStatements.S_mo_450038
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open OMA.S_mo_450038

theorem OMA.solution : type_of% @OMA.S_mo_450038.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M V mul one inv actM actV mu xi
      _ _ hinv_mul hmul_inv hone_actM hmul_actM hone_actV hmul_actV hmu
    have hMleft (g : G) (m : M) : actM (inv g) (actM g m) = m := by
      rw [← hmul_actM, hinv_mul, hone_actM]
    have hMright (g : G) (m : M) : actM g (actM (inv g) m) = m := by
      rw [← hmul_actM, hmul_inv, hone_actM]
    have hVleft (g : G) (v : V) : actV (inv g) (actV g v) = v := by
      rw [← hmul_actV, hinv_mul, hone_actV]
    refine ⟨?_, ?_⟩
    · intro m eta g hg hmu_m
      refine ⟨?_, hMright g m, hg⟩
      rw [hmu, hmu_m, ← hg, hVleft]
    · intro m1 m2 eta1 eta2 g1 g2 hg1 _ hg2 _
      constructor
      · rintro ⟨g, hm, heta⟩
        refine ⟨mul (inv g2) (mul g g1), ?_, ?_⟩
        · simp only [hmul_actV, hg1, heta]
          rw [← hg2, hVleft]
        · simp only [hmul_actM, hMright, hm]
      · rintro ⟨h, hh, hm⟩
        refine ⟨mul g2 (mul h (inv g1)), ?_, ?_⟩
        · simp only [hmul_actM, hm, hMright]
        · simp only [hmul_actV]
          rw [← hg1, hVleft, hh, hg2]
  · intro g add smul bracket xi hxi_add hxi_smul hbr_addL hbr_addR hbr_smulL _
      hbr_skew hbr_alt hbr_jac
    have h0 (x : g) : xi (smul 0 x) = 0 := by
      rw [hxi_smul, zero_mul]
    have haddL (x y z : g) : kksForm bracket xi (add x y) z =
        kksForm bracket xi x z + kksForm bracket xi y z := by
      simp only [kksForm, hbr_addL, hxi_add]
    have haddR (x y z : g) : kksForm bracket xi x (add y z) =
        kksForm bracket xi x y + kksForm bracket xi x z := by
      simp only [kksForm, hbr_addR, hxi_add]
    have hskew (x y : g) : kksForm bracket xi x y = -kksForm bracket xi y x := by
      have h : kksForm bracket xi x y + kksForm bracket xi y x = 0 := by
        simp only [kksForm, ← hxi_add, hbr_skew, h0]
      linarith
    have hjac (x y z : g) :
        kksForm bracket xi (bracket x y) z +
        kksForm bracket xi (bracket y z) x +
        kksForm bracket xi (bracket z x) y = 0 := by
      simp only [kksForm, ← hxi_add, hbr_jac, h0]
    refine ⟨?_, hskew, hjac, ?_, ?_, ?_⟩
    · intro x
      simp only [kksForm, hbr_alt, h0]
    · intro x y hx hy
      refine ⟨?_, ?_, ?_⟩
      · intro w
        rw [haddL, hx w, hy w, add_zero]
      · intro c w
        have h : xi (bracket x w) = 0 := hx w
        simp only [kksForm, hbr_smulL, hxi_smul, h, mul_zero]
      · intro w
        have hj := hjac x y w
        rw [hskew (bracket y w) x, hx (bracket y w),
          hskew (bracket w x) y, hy (bracket w x)] at hj
        simpa using hj
    · intro x y z hx
      have hj := hjac x y z
      rw [hskew (bracket y z) x, hx (bracket y z)] at hj
      have hz : kksForm bracket xi (bracket z x) y +
          kksForm bracket xi (bracket x z) y = 0 := by
        rw [← haddL]
        simp only [kksForm, hbr_skew, hbr_smulL, h0]
      rw [hskew (bracket x z) y] at hz
      linarith
    · intro B hB b1 b2 r1 r2 hb1 hb2 hr1 hr2
      rw [haddL, haddR, haddR, hB b1 b2 hb1 hb2,
        hskew b1 r2, hr2 b1, hr1 b2, hr1 r2]
      simp
  · have hsl2 (X : ℚ × ℚ × ℚ) :
        (∀ Y, kksForm sl2Bracket sl2Xi X Y = 0) ↔
          (X.2.1 = 0 ∧ X.2.2 = 0) := by
      constructor
      · intro h
        have hb := h (0, 0, 1)
        have hc := h (0, 1, 0)
        norm_num [kksForm, sl2Bracket, sl2Xi] at hb hc
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hb, hc⟩ Y
        simp [kksForm, sl2Bracket, sl2Xi, hb, hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hsl2, ?_, ?_, ?_⟩
    · intro u
      funext i
      fin_cases i <;> simp [so3Bracket] <;> ring
    · intro u v w i
      fin_cases i <;> simp [so3Bracket] <;> ring
    · intro u
      constructor
      · intro h
        have h1 := h (fun i => if i = 0 then 1 else 0)
        have h2 := h (fun i => if i = 1 then 1 else 0)
        norm_num [kksForm, so3Bracket, so3Xi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩ v
        simp [kksForm, so3Bracket, so3Xi, h0, h1]
    · intro B he3 hclosed hiso u hu
      have h := hiso u (so3Bracket so3E3 u) hu (hclosed so3E3 u he3 hu)
      simp [so3Xi, so3Bracket, so3E3] at h
      have sq0 := mul_self_nonneg (u 0)
      have sq1 := mul_self_nonneg (u 1)
      exact ⟨mul_self_eq_zero.mp (by linarith), mul_self_eq_zero.mp (by linarith)⟩
    · intro X Y i j
      fin_cases i <;> fin_cases j <;> simp [mat2Mul, sl2Mat, sl2Bracket] <;> ring
    · intro X
      simp only [sl2Bracket, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    · intro X Y Z
      simp only [sl2Bracket, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    · intro X Y hX hY
      change X.2.2 = 0 at hX
      change Y.2.2 = 0 at hY
      simp [inBorel, sl2Bracket, sl2Xi, hX, hY]
    · intro X h
      exact ((hsl2 X).mp h).2
    · refine ⟨(0, 1, 0), rfl, ?_⟩
      intro h
      have hb := ((hsl2 (0, 1, 0)).mp h).1
      norm_num at hb
