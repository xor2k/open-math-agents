import OMAStatements.S_mo_62762

noncomputable section

open Matrix

private abbrev K := ZMod 2
private abbrev S := PowerSeries K
private abbrev D := K × S

private abbrev residue : S →+* K := PowerSeries.constantCoeff

local instance : Module D K := Module.compHom K (RingHom.fst K S)

local instance : Module Dᵐᵒᵖ K :=
  Module.compHom K
    ((residue.comp (RingHom.snd K S)).fromOpposite (fun _ _ => mul_comm _ _))

local instance : SMulCommClass D Dᵐᵒᵖ K where
  smul_comm a b x := by
    change a.1 * (residue b.unop.2 * x) = residue b.unop.2 * (a.1 * x)
    exact mul_left_comm _ _ _

-- The upper-right entry is a bimodule whose right action factors through the constant term.
private abbrev R := TrivSqZeroExt D K

private def entry (a : K) (m : K) (b : S) : R := ((a, b), m)
private def top (r : R) : K := r.fst.1
private def off (r : R) : K := r.snd
private def bot (r : R) : S := r.fst.2

@[simp] private theorem top_entry (a m b) : top (entry a m b) = a := rfl
@[simp] private theorem off_entry (a m b) : off (entry a m b) = m := rfl
@[simp] private theorem bot_entry (a m b) : bot (entry a m b) = b := rfl

private theorem eq_entry (r : R) : r = entry (top r) (off r) (bot r) :=
  TrivSqZeroExt.ext (Prod.eta _) rfl

private theorem entry_mul (a m : K) (b : S) (r : R) :
    entry a m b * r =
      entry (a * top r) (a * off r + m * residue (bot r)) (b * bot r) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rfl
  change a * off r + residue (bot r) * m = a * off r + m * residue (bot r)
  rw [mul_comm (residue (bot r)) m]

private theorem row_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (u v : Fin n → K) (w : Fin n → S) (j : Fin n) :
    ((fun i => entry (u i) (v i) (w i)) ᵥ* A) j =
      entry ((u ᵥ* A.map top) j)
        ((u ᵥ* A.map off) j + (v ᵥ* (A.map bot).map residue) j)
        ((w ᵥ* A.map bot) j) := by
  apply TrivSqZeroExt.ext
  · simp only [vecMul, dotProduct, TrivSqZeroExt.fst_sum, entry,
      TrivSqZeroExt.fst_mk, Matrix.map_apply]
    apply Prod.ext
    · exact map_sum (RingHom.fst K S) _ _
    · exact map_sum (RingHom.snd K S) _ _
  · simp only [vecMul, dotProduct, TrivSqZeroExt.snd_sum, entry_mul, Matrix.map_apply]
    simp only [entry, TrivSqZeroExt.snd_mk, Finset.sum_add_distrib]

-- Injectivity first tests the square-zero part, which detects the residue matrix.
private theorem leftCoHopfian : OMA.S_mo_62762.LeftCoHopfianForFree R := by
  intro n A h y
  let P := A.map top
  let Q := A.map off
  let B := A.map bot
  let C := B.map residue
  have hC : IsUnit C := by
    apply Matrix.vecMul_injective_iff_isUnit.mp
    intro v v' hv
    have he : (fun i => entry 0 (v i) 0) = (fun i => entry 0 (v' i) 0) := by
      apply h
      funext j
      simp only [row_entry]
      rw [show (v ᵥ* C) j = (v' ᵥ* C) j from congrFun hv j]
    exact funext fun j => congrArg off (congrFun he j)
  have sC := Matrix.vecMul_surjective_iff_isUnit.mpr hC
  have hB : IsUnit B := by
    apply (Matrix.isUnit_iff_isUnit_det B).mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [residue.map_det B]
    exact (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hP : IsUnit P := by
    apply (Matrix.isUnit_iff_isUnit_det P).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hp
    obtain ⟨u, hu, huz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hp
    obtain ⟨v, hv⟩ := sC (-(u ᵥ* Q))
    have he : (fun i => entry (u i) (v i) 0) = (fun _ => entry 0 0 0) := by
      apply h
      change ((fun i => entry (u i) (v i) ((0 : Fin n → S) i)) ᵥ* A) = (0 ᵥ* A)
      rw [zero_vecMul]
      funext j
      rw [row_entry, zero_vecMul, show (u ᵥ* P) j = 0 from congrFun huz j,
        show (v ᵥ* C) j = -((u ᵥ* Q) j) from congrFun hv j, add_neg_cancel]
      rfl
    exact hu (funext fun j => congrArg top (congrFun he j))
  obtain ⟨u, hu⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hP (fun i => top (y i))
  obtain ⟨w, hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hB (fun i => bot (y i))
  obtain ⟨v, hv⟩ := sC ((fun i => off (y i)) - (u ᵥ* Q))
  refine ⟨fun i => entry (u i) (v i) (w i), funext fun j => ?_⟩
  change ((fun i => entry (u i) (v i) (w i)) ᵥ* A) j = y j
  rw [row_entry, show (u ᵥ* P) j = top (y j) from congrFun hu j,
    show (w ᵥ* B) j = bot (y j) from congrFun hw j,
    show (v ᵥ* C) j = off (y j) - (u ᵥ* Q) j from congrFun hv j,
    ← add_sub_assoc, add_sub_cancel_left]
  exact (eq_entry (y j)).symm

-- Left multiplication by the diagonal element acts by the shift on the bottom coordinate.
private theorem not_rightCoHopfian : ¬ OMA.S_mo_62762.RightCoHopfianForFree R := by
  intro h
  let a := entry 1 0 PowerSeries.X
  let A : Matrix (Fin 1) (Fin 1) R := fun _ _ => a
  have act (v : Fin 1 → R) :
      (A *ᵥ v) 0 = entry (top (v 0)) (off (v 0)) (PowerSeries.X * bot (v 0)) := by
    simp [A, a, Matrix.mulVec, dotProduct, entry_mul]
  have ha : Function.Injective (fun v => A *ᵥ v) := by
    intro v w hEq
    have h0 := congrFun hEq (0 : Fin 1)
    change (A *ᵥ v) 0 = (A *ᵥ w) 0 at h0
    rw [act, act] at h0
    have ht := congrArg top h0
    have hm := congrArg off h0
    have hb := congrArg bot h0
    simp only [top_entry] at ht
    simp only [off_entry] at hm
    simp only [bot_entry] at hb
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    calc
      v 0 = entry (top (v 0)) (off (v 0)) (bot (v 0)) := eq_entry _
      _ = entry (top (w 0)) (off (w 0)) (bot (w 0)) := by
        rw [ht, hm, mul_left_cancel₀ PowerSeries.X_ne_zero hb]
      _ = w 0 := (eq_entry _).symm
  obtain ⟨v, hv⟩ := h 1 A ha (fun _ => 1)
  have h0 : (A *ᵥ v) 0 = 1 := congrFun hv 0
  rw [act] at h0
  have hb : PowerSeries.X * bot (v 0) = 1 := congrArg bot h0
  have hr := congrArg residue hb
  simp at hr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62762.main) := by
  intro h
  exact not_rightCoHopfian ((h R).mp leftCoHopfian)

end
