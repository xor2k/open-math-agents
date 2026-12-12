import OMAStatements.S_mo_422879
import Mathlib.Tactic

namespace OMA.P_mo_422879

private lemma sq_cube {R : Type} [CommRing R] (hchar : ∀ r : R, r + r = 0)
    (sq : R → R) (hmul : ∀ a b, sq (a * b) = sq a * b + a * sq b)
    (z : R) (hz : sq z = z ^ 2) : sq (z ^ 3) = z ^ 4 := by
  have hcube : z ^ 3 = z * (z * z) := by ring
  have hzero : z ^ 2 * z + z * z ^ 2 = 0 := by
    rw [mul_comm z (z ^ 2), hchar]
  rw [hcube, hmul, hmul, hz, hzero, mul_zero, add_zero]
  ring

private lemma massey_exact {C D : Type} [AddCommGroup C] [Ring D]
    (mulC : C → C → C) (dC εC : C → C)
    (dD : D →+ D) (εD : D →+* D) (φ : C → D)
    (hεD2 : ∀ x, εD (εD x) = x)
    (hdεD : ∀ x, dD (εD x) = -εD (dD x))
    (hdD_mul : ∀ x y, dD (x * y) = dD x * y + εD x * dD y)
    (hφ_add : ∀ x y, φ (x + y) = φ x + φ y)
    (hφ_mul : ∀ x y, φ (mulC x y) = φ x * φ y)
    (hφ_d : ∀ x, φ (dC x) = dD (φ x))
    (hφ_ε : ∀ x, φ (εC x) = εD (φ x))
    {a b c s t : C}
    (hb : dC b = 0) (hs : dC s = mulC a b) (ht : dC t = mulC b c)
    {u v : D} (hu : φ a = dD u) (hv : φ c = dD v) :
    ∃ w : D, φ (mulC s c - mulC (εC a) t) = dD w := by
  have hφ0 : φ 0 = 0 := by
    have h := hφ_add 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let F : C →+ D :=
    { toFun := φ, map_zero' := hφ0, map_add' := hφ_add }
  have hφ_sub (x y : C) : φ (x - y) = φ x - φ y := F.map_sub x y
  have hdb : dD (φ b) = 0 := by rw [← hφ_d, hb, hφ0]
  have hds : dD (φ s) = φ a * φ b := by rw [← hφ_d, hs, hφ_mul]
  have hdt : dD (φ t) = φ b * φ c := by rw [← hφ_d, ht, hφ_mul]
  let p := φ s - u * φ b
  have hp : dD p = 0 := by
    rw [show p = φ s - u * φ b from rfl, map_sub, hds, hdD_mul, hdb, mul_zero,
      add_zero, hu, sub_self]
  have hfirst : dD (εD p * v) = p * φ c := by
    rw [hdD_mul, hdεD, hp, map_zero, neg_zero, zero_mul, zero_add, hεD2, ← hv]
  have hsecond : dD (εD u * φ t) = -εD (φ a) * φ t + u * (φ b * φ c) := by
    rw [hdD_mul, hdεD, hεD2, ← hu, hdt]
  refine ⟨εD p * v + εD u * φ t, ?_⟩
  rw [map_add, hfirst, hsecond, hφ_sub, hφ_mul, hφ_mul, hφ_ε]
  dsimp only [p]
  noncomm_ring

end OMA.P_mo_422879

theorem OMA.solution : type_of% @OMA.S_mo_422879.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ φ θX θY hnat h0 x hx
    rw [hnat, hx, h0]
  · intro R _ hchar sq x y hadd hmul hx hy
    rw [hadd, OMA.P_mo_422879.sq_cube hchar sq hmul x hx,
      OMA.P_mo_422879.sq_cube hchar sq hmul y hy]
  · decide
  · intro C D _ _ dC εC dD εD φ _ hεC2 hdεC hdC_mul _ hεD2 hdεD hdD_mul hφd hφε
      a b c s t ha hb hc hs ht
    refine ⟨?_, ?_⟩
    · rw [map_sub, hdC_mul, hdC_mul, hs, hc, mul_zero, add_zero, hdεC, ha,
        map_zero, neg_zero, zero_mul, zero_add, hεC2, ht, mul_assoc, sub_self]
    · rintro ⟨u, hu⟩ ⟨v, hv⟩
      exact OMA.P_mo_422879.massey_exact (· * ·) dC εC dD εD φ
        hεD2 hdεD hdD_mul φ.map_add φ.map_mul hφd hφε hb hs ht hu hv
  · dsimp only
    let mulB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x y i =>
        match i.1 with
        | 0 => x 0 * y 0
        | 6 => x 0 * y 6 + x 6 * y 0 + x 1 * y 2
        | 7 => x 0 * y 7 + x 7 * y 0 + x 2 * y 3
        | 8 => x 0 * y 8 + x 8 * y 0 + x 4 * y 3
        | _ => x 0 * y i + x i * y 0
    let dB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x i =>
        match i.1 with
        | 6 => x 4
        | 7 => x 5
        | _ => 0
    let oneB : Fin 9 → ZMod 2 := fun i => if i = 0 then 1 else 0
    let aB : Fin 9 → ZMod 2 := fun i => if i = 1 then 1 else 0
    let bB : Fin 9 → ZMod 2 := fun i => if i = 2 then 1 else 0
    let cB : Fin 9 → ZMod 2 := fun i => if i = 3 then 1 else 0
    let sB : Fin 9 → ZMod 2 := fun i => if i = 4 then 1 else 0
    let tB : Fin 9 → ZMod 2 := fun i => if i = 5 then 1 else 0
    let mB : Fin 9 → ZMod 2 := fun i => if i = 8 then 1 else 0
    let I : (Fin 9 → ZMod 2) → Prop :=
      fun x => dB x = 0 ∧ x 0 = 0 ∧ x 2 = 0 ∧ x 8 = 0
    have v0 : (0 : Fin 9).val = 0 := rfl
    have v1 : (1 : Fin 9).val = 1 := rfl
    have v2 : (2 : Fin 9).val = 2 := rfl
    have v3 : (3 : Fin 9).val = 3 := rfl
    have v4 : (4 : Fin 9).val = 4 := rfl
    have v6 : (6 : Fin 9).val = 6 := rfl
    have v7 : (7 : Fin 9).val = 7 := rfl
    have v8 : (8 : Fin 9).val = 8 := rfl
    have hassoc : ∀ x y z, mulB (mulB x y) z = mulB x (mulB y z) := by
      intro x y z
      funext i
      fin_cases i <;> simp only [mulB, v0, v1, v2, v3, v4, v6, v7, v8] <;> ring
    have hone : ∀ x, mulB oneB x = x ∧ mulB x oneB = x := by
      intro x
      constructor <;> (funext i; fin_cases i <;> simp [mulB, oneB])
    have hd2 : ∀ x, dB (dB x) = 0 := by
      intro x
      funext i
      fin_cases i <;> rfl
    have hleib : ∀ x y, dB (mulB x y) = mulB (dB x) y + mulB x (dB y) := by
      intro x y
      funext i
      fin_cases i <;> simp [dB, mulB] <;> ring
    have hI_ideal : ∀ x y, I x → dB y = 0 → I (mulB x y) ∧ I (mulB y x) := by
      rintro x y ⟨hdx, hx0, hx2, hx8⟩ hdy
      have hx4 : x 4 = 0 := congr_fun hdx 6
      have hx5 : x 5 = 0 := congr_fun hdx 7
      have hy4 : y 4 = 0 := congr_fun hdy 6
      have hy5 : y 5 = 0 := congr_fun hdy 7
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · funext i
        fin_cases i <;> simp [dB, mulB, hx4, hx5, hy4, hy5]
      · simp [mulB, hx0]
      · simp [mulB, hx0, hx2]
      · simp [mulB, hx0, hx8, hx4]
      · funext i
        fin_cases i <;> simp [dB, mulB, hx4, hx5, hy4, hy5]
      · simp [mulB, hx0]
      · simp [mulB, hx0, hx2]
      · simp [mulB, hx0, hx8, hy4]
    have hsq : ∀ x, dB x = 0 → x 0 = 0 → ∃ w, dB w = mulB x x := by
      intro x hdx hx0
      have hx4 : x 4 = 0 := congr_fun hdx 6
      refine ⟨fun i => match i.1 with | 4 => x 1 * x 2 | 5 => x 2 * x 3 | _ => 0, ?_⟩
      funext i
      fin_cases i <;> simp [dB, mulB, hx0, hx4]
    have hda : dB aB = 0 := by decide
    have hdb : dB bB = 0 := by decide
    have hdc : dB cB = 0 := by decide
    have hds : dB sB = mulB aB bB := by decide
    have hdt : dB tB = mulB bB cB := by decide
    have hm : mulB sB cB - mulB aB tB = mB := by decide
    have hIa : I aB := by refine ⟨hda, ?_, ?_, ?_⟩ <;> decide
    have hIc : I cB := by refine ⟨hdc, ?_, ?_, ?_⟩ <;> decide
    have hdm : dB mB = 0 := by decide
    have hnIm : ¬ I mB := by
      rintro ⟨_, _, _, hm8⟩
      exact (by decide : (1 : ZMod 2) ≠ 0) hm8
    refine ⟨hassoc, hone, hd2, hleib, hI_ideal, hsq, hda, hdb, hdc, hds, hdt, hm,
      hIa, hIc, hdm, hnIm, ?_⟩
    intro D _ dD εD φ _ hεD2 hdεD hdD_mul hφ_add hφ_mul hφ_d hφ_ε H
    obtain ⟨u, hu⟩ := (H aB hda).mpr hIa
    obtain ⟨v, hv⟩ := (H cB hdc).mpr hIc
    have hφid (x : Fin 9 → ZMod 2) : φ (id x) = εD (φ x) := hφ_ε x
    obtain ⟨w, hw⟩ := OMA.P_mo_422879.massey_exact mulB dB id dD εD φ
      hεD2 hdεD hdD_mul hφ_add hφ_mul hφ_d hφid hdb hds hdt hu hv
    rw [id_eq, hm] at hw
    exact hnIm ((H mB hdm).mp ⟨w, hw⟩)
