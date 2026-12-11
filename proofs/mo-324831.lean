import OMAStatements.S_mo_324831
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

open OMA.S_mo_324831

namespace OMA.Mo324831

private theorem cancelScalar {K : Type} [CommRing K] {a b x y : K}
    (hu : a * b = 1) (h : a * x = a * y) : x = y := by
  simpa [← mul_assoc, mul_comm b a, hu] using congrArg (b * ·) h

private theorem squareObstruction (p q : ℤ) (hq : q ≠ 0)
    (he : 2 * (p * p) = q * q) : False := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at he
    exact hq he
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have heR : (2 : ℝ) * ((p : ℝ) * p) = (q : ℝ) * q := by exact_mod_cast he
  have hs : ((q : ℝ) / p) ^ 2 = 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hpR)]
    nlinarith only [heR]
  have ha := Real.sqrt_sq_eq_abs ((q : ℝ) / p)
  rw [hs] at ha
  rcases le_total 0 ((q : ℝ) / p) with h | h
  · exact irrational_sqrt_two.ne_rational q p (by simpa [abs_of_nonneg h] using ha)
  · apply irrational_sqrt_two.ne_rational (-q) p
    simpa [abs_of_nonpos h, neg_div] using ha

private theorem selectedSucc {K : Type} [CommRing K] (n : ℕ)
    (t : Fin (n + 1) → K) (s : Fin (n + 1) → Bool) :
    prodSelected (n + 1) t s =
      prodSelected n (fun i => t i.castSucc) (fun i => s i.castSucc) *
        (if s (Fin.last n) then t (Fin.last n) else 1) := rfl

private theorem selectedFalse {K : Type} [CommRing K] (n : ℕ) (t : Fin n → K) :
    prodSelected n t (fun _ => false) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prodSelected, ih]

private theorem selectedMul {K : Type} [CommRing K] (n : ℕ)
    (t u : Fin n → K) (s : Fin n → Bool) :
    prodSelected n t s * prodSelected n u s = prodSelected n (fun i => t i * u i) s := by
  induction n with
  | zero => simp [prodSelected]
  | succ n ih =>
    simp only [prodSelected]
    split
    · rw [mul_mul_mul_comm, ih]
    · simpa only [mul_one] using ih _ _ _

private theorem selectedCompl {K : Type} [CommRing K] (n : ℕ)
    (t : Fin n → K) (s : Fin n → Bool) :
    prodSelected n t s * prodSelected n t (fun i => !s i) = prodAll n t := by
  induction n with
  | zero => simp [prodSelected, prodAll]
  | succ n ih =>
    simp only [selectedSucc, prodAll]
    rw [mul_mul_mul_comm, ih]
    rcases Bool.eq_false_or_eq_true (s (Fin.last n)) with hs | hs
    all_goals simp [hs] <;> rfl

private theorem torusInjective {K : Type} [CommRing K] (n : ℕ)
    (t u : Fin n → K) (a b ainv : K) (hu : a * ainv = 1)
    (h : torusEmbed n t a = torusEmbed n u b) : a = b ∧ t = u := by
  have hab : a = b := by
    simpa [torusEmbed, selectedFalse] using congrFun h (fun _ => false)
  subst b
  refine ⟨rfl, ?_⟩
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have hprefix : torusEmbed n (fun i => t i.castSucc) a =
        torusEmbed n (fun i => u i.castSucc) a := by
      funext s
      simpa [torusEmbed, selectedSucc] using
        congrFun h (Fin.lastCases false s)
    have hlast : a * t (Fin.last n) = a * u (Fin.last n) := by
      simpa [torusEmbed, selectedSucc, selectedFalse] using
        congrFun h (Fin.lastCases true (fun _ => false))
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact cancelScalar hu hlast
    · exact congrFun (ih _ _ hprefix) j

private theorem finFour (i : Fin 4) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨
    i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  revert i
  decide

private theorem evenEntries {K : Type} [CommRing K] (A B : Mat2 K) (i j : Fin 4) :
    evenBlock A B i j =
      (if i.val = 0 then
        if j.val = 0 then A.a else if j.val = 3 then A.b else 0
      else if i.val = 3 then
        if j.val = 0 then A.c else if j.val = 3 then A.d else 0
      else if i.val = 1 then
        if j.val = 1 then B.a else if j.val = 2 then B.b else 0
      else
        if j.val = 1 then B.c else if j.val = 2 then B.d else 0) := by
  rcases finFour i with rfl | rfl | rfl | rfl <;>
    rcases finFour j with rfl | rfl | rfl | rfl <;> rfl

private theorem entriesE1 {K : Type} [CommRing K] (i j : Fin 4) :
    cliffE1 i j = (if i.val = 1 ∧ j.val = 0 then 1 else
      if i.val = 3 ∧ j.val = 2 then 1 else 0 : K) := by
  rcases finFour i with rfl | rfl | rfl | rfl <;>
    rcases finFour j with rfl | rfl | rfl | rfl <;> rfl

private theorem entriesE2 {K : Type} [CommRing K] (i j : Fin 4) :
    cliffE2 i j = (if i.val = 2 ∧ j.val = 0 then 1 else
      if i.val = 3 ∧ j.val = 1 then -1 else 0 : K) := by
  rcases finFour i with rfl | rfl | rfl | rfl <;>
    rcases finFour j with rfl | rfl | rfl | rfl <;> rfl

private theorem entriesF1 {K : Type} [CommRing K] (i j : Fin 4) :
    cliffF1 i j = (if i.val = 0 ∧ j.val = 1 then 1 else
      if i.val = 2 ∧ j.val = 3 then 1 else 0 : K) := by
  rcases finFour i with rfl | rfl | rfl | rfl <;>
    rcases finFour j with rfl | rfl | rfl | rfl <;> rfl

private theorem entriesF2 {K : Type} [CommRing K] (i j : Fin 4) :
    cliffF2 i j = (if i.val = 0 ∧ j.val = 2 then 1 else
      if i.val = 1 ∧ j.val = 3 then -1 else 0 : K) := by
  rcases finFour i with rfl | rfl | rfl | rfl <;>
    rcases finFour j with rfl | rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 400000 in
private theorem cliffordRelations (K : Type) [CommRing K] :
    type_of% (OMA.S_mo_324831.main.2.1 K).1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    funext i j <;> rcases finFour i with rfl | rfl | rfl | rfl <;>
    rcases finFour j with rfl | rfl | rfl | rfl <;>
    simp [mat4Mul, mat4Add, mat4Zero, mat4One, entriesE1, entriesE2, entriesF1, entriesF2]

set_option maxHeartbeats 400000 in
private theorem embedOne (K : Type) [CommRing K] :
    type_of% (OMA.S_mo_324831.main.2.1 K).2.1.1 := by
  funext i j
  rcases finFour i with rfl | rfl | rfl | rfl <;>
    rcases finFour j with rfl | rfl | rfl | rfl <;>
    simp [siegelEmbed, mat2One, mat2Det, mat2Smul, evenEntries, mat4One]

set_option maxHeartbeats 400000 in
private theorem embedMul (K : Type) [CommRing K] :
    type_of% (OMA.S_mo_324831.main.2.1 K).2.1.2.1 := by
  intro g₁ g₂ l₁ l₂
  funext i j
  rcases finFour i with rfl | rfl | rfl | rfl <;>
    rcases finFour j with rfl | rfl | rfl | rfl <;>
    simp [mat4Mul, siegelEmbed, evenEntries, mat2Smul, mat2Det, mat2Mul] <;> ring

set_option maxHeartbeats 400000 in
private theorem embedRev (K : Type) [CommRing K] :
    type_of% (OMA.S_mo_324831.main.2.1 K).2.1.2.2.1 := by
  intro g lam
  funext i j
  rcases finFour i with rfl | rfl | rfl | rfl <;>
    rcases finFour j with rfl | rfl | rfl | rfl <;>
    simp [mat4Mul, siegelEmbed, evenEntries, mat2Smul, mat2Det, evenRev, mat2Adj,
      mat4Smul, mat4One] <;> ring

set_option maxHeartbeats 400000 in
private theorem embedAction (K : Type) [CommRing K] :
    type_of% (OMA.S_mo_324831.main.2.1 K).2.1.2.2.2 := by
  intro g lam
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    funext i j <;> rcases finFour i with rfl | rfl | rfl | rfl <;>
    rcases finFour j with rfl | rfl | rfl | rfl <;>
    simp [mat4Mul, siegelEmbed, evenEntries, mat2Smul, mat2Det, mat4Add, mat4Smul,
      entriesE1, entriesE2, entriesF1, entriesF2] <;> ring

set_option maxHeartbeats 400000 in
private theorem embedUnique (K : Type) [CommRing K] :
    type_of% (OMA.S_mo_324831.main.2.1 K).2.2 := by
  intro A B g h ai hu he₁ he₂ hf₁
  have hb : A.b = 0 := by
    have hh := congrFun (congrFun he₁ (⟨0, by decide⟩ : Fin 4)) (⟨2, by decide⟩ : Fin 4)
    simp [mat4Mul, evenEntries, mat4Add, mat4Smul, entriesE1, entriesE2] at hh
    simpa using hh
  have hc : A.c = 0 := by
    have hh := congrFun (congrFun hf₁ (⟨3, by decide⟩ : Fin 4)) (⟨1, by decide⟩ : Fin 4)
    simp [mat4Mul, evenEntries, mat4Add, mat4Smul, entriesF1, entriesF2] at hh
    simpa using hh
  have hBa : B.a = g.a * A.a := by
    have hh := congrFun (congrFun he₁ (⟨1, by decide⟩ : Fin 4)) (⟨0, by decide⟩ : Fin 4)
    simp [mat4Mul, evenEntries, mat4Add, mat4Smul, entriesE1, entriesE2] at hh
    simpa using hh
  have hBb : B.b = g.b * A.a := by
    have hh := congrFun (congrFun he₂ (⟨1, by decide⟩ : Fin 4)) (⟨0, by decide⟩ : Fin 4)
    simp [mat4Mul, evenEntries, mat4Add, mat4Smul, entriesE1, entriesE2] at hh
    simpa using hh
  have hBc : B.c = g.c * A.a := by
    have hh := congrFun (congrFun he₁ (⟨2, by decide⟩ : Fin 4)) (⟨0, by decide⟩ : Fin 4)
    simp [mat4Mul, evenEntries, mat4Add, mat4Smul, entriesE1, entriesE2] at hh
    simpa using hh
  have hBd : B.d = g.d * A.a := by
    have hh := congrFun (congrFun he₂ (⟨2, by decide⟩ : Fin 4)) (⟨0, by decide⟩ : Fin 4)
    simp [mat4Mul, evenEntries, mat4Add, mat4Smul, entriesE1, entriesE2] at hh
    simpa using hh
  have hd : A.d = A.a * mat2Det g := by
    have hh := congrFun (congrFun he₁ (⟨3, by decide⟩ : Fin 4)) (⟨2, by decide⟩ : Fin 4)
    simp [mat4Mul, evenEntries, mat4Add, mat4Smul, entriesE1, entriesE2] at hh
    simp [hBb, hBd] at hh
    rw [hh]
    unfold mat2Det
    ring
  have he : evenBlock A B = siegelEmbed g A.a := by
    funext i j
    rcases finFour i with rfl | rfl | rfl | rfl <;>
      rcases finFour j with rfl | rfl | rfl | rfl <;>
      simp [evenEntries, siegelEmbed, mat2Smul, hb, hc, hd, hBa, hBb, hBc, hBd, mul_comm]
  refine ⟨he, ?_⟩
  intro g' l hl
  rw [he] at hl
  have ha : l = A.a := congrFun (congrFun hl (⟨0, by decide⟩ : Fin 4)) (⟨0, by decide⟩ : Fin 4)
  subst l
  have ea : g'.a = g.a :=
    cancelScalar hu (congrFun (congrFun hl (⟨1, by decide⟩ : Fin 4)) (⟨1, by decide⟩ : Fin 4))
  have eb : g'.b = g.b :=
    cancelScalar hu (congrFun (congrFun hl (⟨1, by decide⟩ : Fin 4)) (⟨2, by decide⟩ : Fin 4))
  have ec : g'.c = g.c :=
    cancelScalar hu (congrFun (congrFun hl (⟨2, by decide⟩ : Fin 4)) (⟨1, by decide⟩ : Fin 4))
  have ed : g'.d = g.d :=
    cancelScalar hu (congrFun (congrFun hl (⟨2, by decide⟩ : Fin 4)) (⟨2, by decide⟩ : Fin 4))
  exact ⟨rfl, by cases g'; cases g; congr⟩

private theorem parityObstruction :
    type_of% OMA.S_mo_324831.main.2.2.2.1 := by
  intro K _ _ A B Ainv Binv _ ⟨c, h, hc⟩
  apply hc
  have hh := congrFun (congrFun h (⟨1, by decide⟩ : Fin 4)) (⟨2, by decide⟩ : Fin 4)
  simp [mat4Mul, evenEntries, mat4Smul, entriesE1, entriesE2, entriesF2] at hh
  simpa using hh.symm

end OMA.Mo324831

open OMA.Mo324831

theorem OMA.solution : type_of% @OMA.S_mo_324831.main := by
  refine ⟨?_, ?_, squareObstruction, ?_, ?_⟩
  · intro G Z M _ _ _ ι π s hi hii hc hp hk hs hps
    have hz (z : Z) : π (ι z) = 1 := (hk _).2 ⟨z, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q
      dsimp
      simp only [hs, hi, mul_assoc]
      rw [← mul_assoc (ι p.2), hc p.2 (s q.1), mul_assoc]
    · rintro ⟨g, z⟩ ⟨g', z'⟩ h
      change s g * ι z = s g' * ι z' at h
      have hg : g = g' := by simpa [hp, hps, hz] using congrArg π h
      subst g'
      exact congrArg (Prod.mk g) (hii _ _ (mul_left_cancel h))
    · intro m
      obtain ⟨z, hz'⟩ := (hk (s (π m)⁻¹ * m)).1 (by
        rw [hp, hps, inv_mul_cancel])
      exact ⟨(π m, z), by
        change s (π m) * ι z = m
        rw [hz', ← mul_assoc, ← hs, mul_inv_cancel]
        have hsone : s 1 = 1 := by
          apply mul_left_cancel (a := s 1)
          simpa using (hs 1 1).symm
        rw [hsone, one_mul]⟩
    · intro ν detG hν hνi hνs p
      change ν (s p.1 * ι p.2) = 1 ↔ _
      rw [hν, hνs, hνi]
  · intro K _
    exact ⟨cliffordRelations K, ⟨embedOne K, embedMul K, embedRev K, embedAction K⟩,
      embedUnique K⟩
  · exact parityObstruction
  · intro K _ n
    refine ⟨?_, ?_, torusInjective n⟩
    · intro t u a b s
      simp only [torusEmbed, mul_mul_mul_comm a, selectedMul]
    · intro t a s
      simp only [torusEmbed, mul_mul_mul_comm a, selectedCompl]
