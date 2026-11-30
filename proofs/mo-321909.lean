import OMAStatements.S_mo_321909
import Mathlib

namespace H321909
open CategoryTheory CategoryTheory.Limits

noncomputable section

def B := Fin 4 → Bool

instance : CompleteLattice B := inferInstanceAs (CompleteLattice (Fin 4 → Bool))
instance : SmallCategory B := Preorder.smallCategory B

def jf : Fin 7 → B
  | 0 => ![true, false, false, false]
  | 1 => ![false, true, false, false]
  | 2 => ![false, false, true, false]
  | 3 => ![false, false, false, true]
  | 4 => ![true, false, true, false]
  | 5 => ![true, true, true, false]
  | 6 => ![true, true, true, true]

def A := Fin 7

instance : Preorder A := Preorder.lift jf

def ev (f : B) (i : Fin 4) : Bool := f i

lemma Ble (f g : B) : f ≤ g ↔ ∀ i, ev f i = true → ev g i = true := by
  show (∀ i, f i ≤ g i) ↔ _
  exact forall_congr' fun i => Bool.le_iff_imp

instance decB (f g : B) : Decidable (f ≤ g) := decidable_of_iff _ (Ble f g).symm

instance : DecidableRel (fun a b : A => a ≤ b) :=
  fun a b => decB (jf a) (jf b)

instance : Fintype A := inferInstanceAs (Fintype (Fin 7))
instance : DecidableEq A := inferInstanceAs (DecidableEq (Fin 7))

def Tf (a : Fin 7) : Fin 7 := if a = 0 then 4 else if a = 5 then 6 else a

def TA (a : A) : A := Tf a

lemma Tf_mono : ∀ a b : A, a ≤ b → TA a ≤ TA b := by decide
lemma Tf_infl : ∀ a : A, a ≤ TA a := by decide
lemma Tf_idem : ∀ a : A, TA (TA a) ≤ TA a := by decide

lemma jle (a b : A) : a ≤ b ↔ jf a ≤ jf b := Iff.rfl

def jF : A ⥤ B := (show Monotone (fun a : A => jf a) from fun a b h => h).functor

def TF : A ⥤ A := (show Monotone TA from fun a b h => Tf_mono a b h).functor

def TM : CategoryTheory.Monad A where
  toFunctor := TF
  η := { app := fun a => homOfLE (Tf_infl a) }
  μ := { app := fun a => homOfLE (Tf_idem a) }

noncomputable def Lf (b : B) : B := ⨆ (a : A) (_ : jf a ≤ b), jf (TA a)

lemma Lf_mono : Monotone Lf := fun b b' h =>
  iSup₂_mono' (fun a ha => ⟨a, ha.trans h, le_rfl⟩)

noncomputable def LF : B ⥤ B := Lf_mono.functor

noncomputable def ηL : TF ⋙ jF ⟶ jF ⋙ LF where
  app a := homOfLE (show jf (TA a) ≤ Lf (jf a) from
    le_iSup₂ (f := fun (a' : A) (_ : jf a' ≤ jf a) => jf (TA a')) a le_rfl)

instance : jF.Full where
  map_surjective {a b} f := ⟨homOfLE (show jf a ≤ jf b from leOfHom f), rfl⟩

instance : jF.Faithful where

lemma atom_ev : ∀ i k : Fin 4, ev (jf (Fin.castLE (by omega) i)) k = decide (k = i) := by decide

lemma dense : jF.IsDense where
  isDenseAt Y := ⟨Preorder.isColimitOfIsLUB _ _ (by
    refine ⟨Preorder.coconePt_mem_upperBounds _ _, fun z hz => ?_⟩
    show Y ≤ z
    rw [Ble]
    intro i hi
    have hle : jf (Fin.castLE (by omega) i) ≤ Y := by
      rw [Ble]; intro k hk
      rw [atom_ev] at hk
      simp at hk; subst hk; exact hi
    have := hz ⟨CostructuredArrow.mk (S := jF) (T := Y) (Y := (show A from Fin.castLE (by omega) i)) (homOfLE hle), rfl⟩
    rw [Ble] at this
    have h2 : ev (jf (Fin.castLE (by omega) i)) i = true := by rw [atom_ev]; simp
    exact this i h2)⟩

lemma kan : LF.IsLeftKanExtension ηL := by
  apply Functor.LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension (E := Functor.LeftExtension.mk LF ηL)
  intro Y
  exact Preorder.isColimitOfIsLUB _ _ (by
    refine ⟨Preorder.coconePt_mem_upperBounds _ _, fun z hz => ?_⟩
    show Lf Y ≤ z
    apply iSup₂_le
    intro a ha
    exact hz ⟨CostructuredArrow.mk (S := jF) (T := Y) (Y := a) (homOfLE ha), rfl⟩)

def Y0 : B := ![true, true, false, false]

lemma s1 : ∀ a : Fin 7, jf a ≤ Y0 → jf (Tf a) ≤ jf (5 : Fin 7) := by decide
lemma s2 : ∀ k : Fin 4, ev (jf (5 : Fin 7)) k = true →
    ev (jf (TA (0 : Fin 7))) k = true ∨ ev (jf (TA (1 : Fin 7))) k = true := by decide
lemma s3 : jf (0 : Fin 7) ≤ Y0 := by decide
lemma s4 : jf (1 : Fin 7) ≤ Y0 := by decide
lemma s5 : ¬ jf (6 : Fin 7) ≤ jf (5 : Fin 7) := by decide
lemma s6 : TA (5 : Fin 7) = (6 : Fin 7) := rfl

lemma le_Lf (a : A) (b : B) (h : jf a ≤ b) : jf (TA a) ≤ Lf b :=
  le_iSup₂ (f := fun (a' : A) (_ : jf a' ≤ b) => jf (TA a')) a h

lemma notmonad : ¬ ∃ M : CategoryTheory.Monad B, M.toFunctor = LF := by
  rintro ⟨M, hM⟩
  have hμ := leOfHom (M.μ.app Y0)
  rw [hM] at hμ
  change Lf (Lf Y0) ≤ Lf Y0 at hμ
  have h1 : Lf Y0 ≤ jf (5 : Fin 7) := iSup₂_le fun a ha => s1 a ha
  have h2 : jf (5 : Fin 7) ≤ Lf Y0 := by
    rw [Ble]
    intro k hk
    have e0 := (Ble _ _).mp (le_Lf (0 : Fin 7) Y0 s3)
    have e1 := (Ble _ _).mp (le_Lf (1 : Fin 7) Y0 s4)
    rcases s2 k hk with h | h
    · exact e0 k h
    · exact e1 k h
  have h3 : jf (6 : Fin 7) ≤ Lf (Lf Y0) := by
    have := le_Lf (5 : Fin 7) (Lf Y0) h2
    rwa [s6] at this
  exact s5 (h3.trans (hμ.trans h1))

end

end H321909

theorem OMA.solution : type_of% @OMA.S_mo_321909.main :=
  ⟨H321909.A, inferInstance, H321909.B, inferInstance, inferInstance, H321909.jF, inferInstance,
    inferInstance, H321909.dense, H321909.TM, H321909.LF, H321909.ηL, H321909.kan, H321909.notmonad⟩
