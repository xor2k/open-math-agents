import OMAStatements.S_mo_271421
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_271421

theorem csymm (S : ReductiveParabolicSystem) {x y : S.P}
    (h : AreConjugate S.conj x y) : AreConjugate S.conj y x := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨S.geomG.inv g, by rw [← S.conj.mul_smul, S.geomG.inv_mul_cancel, S.conj.one_smul]⟩

theorem ctrans (S : ReductiveParabolicSystem) {x y z : S.P}
    (h : AreConjugate S.conj x y) (h' : AreConjugate S.conj y z) : AreConjugate S.conj x z := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨k, rfl⟩ := h'
  exact ⟨S.geomG.mul k g, S.conj.mul_smul _ _ _⟩

theorem qs1 (S : ReductiveParabolicSystem) (h : IsQuasiSplit S) : Form1EveryMinSolvable S := by
  obtain ⟨b, hb, hf⟩ := h
  intro p hp
  obtain ⟨g, rfl⟩ := S.minFParabolic_conj b p hf (fun q _ hq => S.borel_minimal b q hb hq) hp.1 hp.2
  exact S.isBorel_of_conj g b hb

theorem qs3 (S : ReductiveParabolicSystem) (h : IsQuasiSplit S) : Form3GaloisConjClass S := by
  obtain ⟨b, hb, hf⟩ := h
  intro p hp
  obtain ⟨b', hb', hle⟩ := S.borel_le_of_parabolic p
  obtain ⟨g, hg⟩ := S.borel_conj b' b hb' hb
  have hq : S.le b (S.conj.smul g p) := hg ▸ S.conj_le g _ _ hle
  have hc : AreConjugate S.conj p (S.conj.smul g p) := ⟨g, rfl⟩
  refine ⟨S.conj.smul g p, fun γ => ?_, hc⟩
  refine S.std_conj_unique b _ _ hb ?_ hq ?_
  · have := S.gal_le γ _ _ hq
    rwa [hf γ] at this
  · exact ctrans S (S.gal_conj_preserve γ _ _ (csymm S hc)) (ctrans S (hp γ) hc)

theorem forms (S : ReductiveParabolicSystem) (T : TitsIndexData S) :
    (IsQuasiSplit S ↔ Form1EveryMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form1SomeMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T) ∧
      (IsQuasiSplit S ↔ Form3GaloisConjClass S) := by
  obtain ⟨p, hp⟩ := S.minFParabolic_exists
  have hp : IsMinFParabolic S p := hp
  refine ⟨⟨qs1 S, fun h => ⟨p, h p hp, hp.1⟩⟩,
    ⟨fun h => ⟨p, hp, qs1 S h p hp⟩, fun ⟨q, hq, hb⟩ => ⟨q, hb, hq.1⟩⟩,
    ⟨fun h => (T.minParabolic_isBorel_iff p hp).1 (qs1 S h p hp),
      fun h => ⟨p, (T.minParabolic_isBorel_iff p hp).2 h, hp.1⟩⟩, ⟨qs3 S, fun h => ?_⟩⟩
  obtain ⟨b, hb⟩ := S.borel_exists
  obtain ⟨q, hq, g, rfl⟩ := h b (fun γ => S.borel_conj _ _ (S.isBorel_of_gal γ b hb) hb)
  exact ⟨_, S.isBorel_of_conj g b hb, hq⟩

theorem lang (H : FrobGrp) (h : LangSurjective H) (B : FrobBorelVariety H) :
    ∃ b : B.Pt, B.frobPt b = b := by
  obtain ⟨b, -⟩ := B.nonempty
  obtain ⟨g, hg⟩ := B.transitive b (B.frobPt b)
  obtain ⟨k, hk⟩ := h (H.grp.inv g)
  refine ⟨B.act.smul k b, ?_⟩
  have h1 : H.frob k = H.grp.mul k (H.grp.inv g) := by
    rw [← hk, langMap, ← H.grp.mul_assoc, H.grp.mul_inv_cancel, H.grp.one_mul]
  rw [B.frob_compat, ← hg, h1, ← B.act.mul_smul, H.grp.mul_assoc, H.grp.inv_mul_cancel,
    H.grp.mul_one]

theorem tower (T : SmoothLiftingTower) (x₀ : T.pts 0) : ∃ L : TowerLimitPoint T, L.val 0 = x₀ :=
  ⟨⟨fun n => Nat.rec x₀ (fun n x => T.liftStep n x) n, fun n => T.proj_liftStep n _⟩, rfl⟩

theorem good (D : GoodReductionLocalData) : IsQuasiSplit D.sys := by
  obtain ⟨b, hb⟩ := lang _ D.langSurj D.frobBorel
  obtain ⟨L, -⟩ := tower D.borelTower (D.specialFiberToTower b hb)
  exact ⟨_, (D.integralToRationalBorel L).2⟩

def dv : List Int → Int → Int
  | [], _ => 0
  | _ :: cs, x => evalPoly cs x + x * dv cs x

theorem aux_eval (cs : List Int) (x : Int) : ∀ k : Nat,
    evalPoly (derivPolyAux k cs) x = k * evalPoly cs x + x * dv cs x := by
  induction cs with
  | nil => intro k; simp [derivPolyAux, evalPoly, dv]
  | cons c cs ih =>
    intro k
    simp only [derivPolyAux, evalPoly, dv, ih, Int.ofNat_eq_natCast]
    push_cast
    ring

theorem deriv_eval (f : List Int) (x : Int) : evalPoly (derivPoly f) x = dv f x := by
  cases f with
  | nil => rfl
  | cons c cs => simp [derivPoly, dv, aux_eval]

theorem taylor (f : List Int) (x h : Int) :
    ∃ r, evalPoly f (x + h) = evalPoly f x + h * dv f x + h ^ 2 * r := by
  induction f with
  | nil => exact ⟨0, by simp [evalPoly, dv]⟩
  | cons c cs ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨dv cs x + (x + h) * r, by simp only [evalPoly, dv, hr]; ring⟩

theorem dv_cong (f : List Int) (x h : Int) : ∃ r, dv f (x + h) = dv f x + h * r := by
  induction f with
  | nil => exact ⟨0, by simp [dv]⟩
  | cons c cs ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := taylor cs x h
    exact ⟨dv cs x + h * s + dv cs x + (x + h) * r, by simp only [dv, hr, hs]; ring⟩

theorem hensel (f : List Int) (m : Nat) (a₀ u : Int)
    (h0 : Int.ofNat m ∣ evalPoly f a₀)
    (h1 : Int.ofNat m ∣ (u * evalPoly (derivPoly f) a₀ - 1)) :
    ∃ a : Nat → Int, a 0 = a₀ ∧
      (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (a n)) ∧
      (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ (a (n + 1) - a n)) := by
  rw [deriv_eval] at h1
  simp only [Int.ofNat_eq_natCast, Nat.cast_pow] at *
  let a : Nat → Int := fun n => Nat.rec a₀ (fun _ x => x + -(u * evalPoly f x)) n
  have hs : ∀ n, a (n + 1) = a n + -(u * evalPoly f (a n)) := fun _ => rfl
  have key : ∀ n, (m : Int) ^ (n + 1) ∣ evalPoly f (a n) ∧ (m : Int) ∣ u * dv f (a n) - 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, h1⟩
      rw [zero_add, pow_one]
      exact h0
    | succ n ih =>
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := ih
      obtain ⟨r, hr⟩ := taylor f (a n) (-(u * evalPoly f (a n)))
      obtain ⟨s, hs'⟩ := dv_cong f (a n) (-(u * evalPoly f (a n)))
      rw [hs, hr, hs']
      constructor
      · refine ⟨-(c * d) + u ^ 2 * (m : Int) ^ n * c ^ 2 * r, ?_⟩
        rw [hc]
        linear_combination (-(m : Int) ^ (n + 1) * c) * hd
      · refine ⟨d - u * u * (m : Int) ^ n * c * s, ?_⟩
        rw [hc]
        linear_combination hd
  refine ⟨a, rfl, fun n => (key n).1, fun n => ?_⟩
  rw [hs, add_sub_cancel_left]
  exact (dvd_neg.2 ((key n).1.mul_left u))

abbrev U : Grp0 := ⟨Unit, (), fun _ _ => (), fun _ => (), by simp, by simp, by simp, by simp, by simp⟩

abbrev Z2 : Grp0 := ⟨Bool, false, xor, id, by decide, by decide, by decide, by decide, by decide⟩

abbrev S1 : ReductiveParabolicSystem where
  geomG := U
  gal := U
  P := Unit
  le _ _ := True
  isBorel _ := True
  top := ()
  conj := ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩
  galAct := ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩
  le_refl _ := trivial
  le_antisymm _ _ _ _ := rfl
  le_trans _ _ _ _ _ := trivial
  le_top _ := trivial
  top_fixed _ := rfl
  borel_exists := ⟨(), trivial⟩
  borel_minimal _ _ _ _ := rfl
  borel_le_of_parabolic _ := ⟨(), trivial, trivial⟩
  borel_conj _ _ _ _ := ⟨(), rfl⟩
  isBorel_of_conj _ _ _ := trivial
  isBorel_of_gal _ _ _ := trivial
  gal_le _ _ _ _ := trivial
  conj_le _ _ _ _ := trivial
  gal_conj_preserve _ _ _ _ := ⟨(), rfl⟩
  std_conj_unique _ _ _ _ _ _ _ := rfl
  minFParabolic_exists := ⟨(), fun _ => rfl, fun _ _ _ => rfl⟩
  minFParabolic_conj _ _ _ _ _ _ := ⟨(), rfl⟩

def sw : Bool → Option Bool → Option Bool := fun g x => x.map (xor g)

abbrev swAct : GrpAct Z2 (Option Bool) :=
  ⟨sw, by change ∀ x, sw false x = x; decide,
    by change ∀ g h x, sw (xor g h) x = sw g (sw h x); decide⟩

theorem fixed_none (x : Option Bool) (h : IsFixed swAct x) : x = none := by
  have key : ∀ y : Option Bool, sw true y = y → y = none := by decide
  exact key x (h true)

abbrev S2 : ReductiveParabolicSystem where
  geomG := Z2
  gal := Z2
  P := Option Bool
  le x y := y = none ∨ x = y
  isBorel x := x ≠ none
  top := none
  conj := swAct
  galAct := swAct
  le_refl _ := Or.inr rfl
  le_antisymm := by decide
  le_trans := by decide
  le_top _ := Or.inl rfl
  top_fixed _ := rfl
  borel_exists := ⟨some true, by decide⟩
  borel_minimal := by decide
  borel_le_of_parabolic := by decide
  borel_conj := by
    change ∀ x y : Option Bool, x ≠ none → y ≠ none → ∃ g : Bool, sw g x = y
    decide
  isBorel_of_conj := by
    change ∀ (g : Bool) (x : Option Bool), x ≠ none → sw g x ≠ none
    decide
  isBorel_of_gal := by
    change ∀ (g : Bool) (x : Option Bool), x ≠ none → sw g x ≠ none
    decide
  gal_le := by
    change ∀ (g : Bool) (x y : Option Bool), (y = none ∨ x = y) → (sw g y = none ∨ sw g x = sw g y)
    decide
  conj_le := by
    change ∀ (g : Bool) (x y : Option Bool), (y = none ∨ x = y) → (sw g y = none ∨ sw g x = sw g y)
    decide
  gal_conj_preserve := by
    change ∀ (g : Bool) (x y : Option Bool), (∃ k : Bool, sw k x = y) →
      ∃ k : Bool, sw k (sw g x) = sw g y
    decide
  std_conj_unique := by
    change ∀ (b x y : Option Bool), b ≠ none → (x = none ∨ b = x) → (y = none ∨ b = y) →
      (∃ k : Bool, sw k x = y) → x = y
    decide
  minFParabolic_exists := ⟨none, fun _ => rfl, fun q hq _ => fixed_none q hq⟩
  minFParabolic_conj p q hp _ hq _ := by
    rw [fixed_none p hp, fixed_none q hq]
    exact ⟨false, rfl⟩

def T1 : TitsIndexData S1 := ⟨Empty, fun _ => True, fun _ _ => ⟨fun _ a => a.elim, fun _ => trivial⟩⟩

def T2 : TitsIndexData S2 := ⟨Unit, fun _ => True, fun p hp =>
  ⟨fun h => (h (fixed_none p hp.1)).elim, fun h => (h () trivial).elim⟩⟩

theorem q1 : IsQuasiSplit S1 := ⟨(), trivial, fun _ => rfl⟩
theorem q2 : ¬ IsQuasiSplit S2 := fun ⟨b, hb, hf⟩ => hb (fixed_none b hf)

def D1 : GoodReductionLocalData where
  sys := S1
  tits := T1
  frobG := ⟨U, id, rfl, fun _ _ => rfl⟩
  langSurj _ := ⟨(), rfl⟩
  frobBorel := ⟨Unit, ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩, id, ⟨(), trivial⟩,
    fun _ _ => ⟨(), rfl⟩, fun _ _ => rfl⟩
  borelTower := ⟨fun _ => Unit, fun _ => id, fun _ => id, fun _ _ => rfl⟩
  specialFiberToTower _ _ := ()
  integralToRationalBorel _ := ⟨(), trivial, fun _ => rfl⟩

def M : GlobalReductiveModel Nat where
  badPlaces := [0, 1]
  localSys | 0 => S2 | 1 => S2 | _ + 2 => S1
  localTits | 0 => T2 | 1 => T2 | _ + 2 => T1
  goodData
    | 0, h => (h (by simp)).elim
    | 1, h => (h (by simp)).elim
    | _ + 2, _ => ⟨D1, rfl⟩

theorem glob (Place : Type 0) (M : GlobalReductiveModel Place) (v : Place)
    (hv : v ∉ M.badPlaces) :
    IsQuasiSplit (M.localSys v) ∧ Form1EveryMinSolvable (M.localSys v) ∧
      Form2NoTrivialSimpleRoot (M.localTits v) ∧ Form3GaloisConjClass (M.localSys v) := by
  obtain ⟨D, hD⟩ := M.goodData v hv
  have h : IsQuasiSplit (M.localSys v) := hD ▸ good D
  have F := forms _ (M.localTits v)
  exact ⟨h, F.1.1 h, F.2.2.1.1 h, F.2.2.2.1 h⟩

theorem qM : ∀ v : Nat, v ≠ 0 → v ≠ 1 → IsQuasiSplit (M.localSys v)
  | 0, h, _ => (h rfl).elim
  | 1, _, h => (h rfl).elim
  | _ + 2, _, _ => q1

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_271421.main := by
  exact ⟨forms, ⟨fun H => ⟨Iff.rfl, lang H⟩, tower, glob⟩, hensel,
    ⟨S1, T1, S2, T2, q1, q2⟩, M, rfl, q2, q2, qM⟩
