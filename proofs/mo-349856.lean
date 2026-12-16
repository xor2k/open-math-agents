import OMAStatements.S_mo_349856
import Mathlib.Tactic.Ring

open OMA.S_mo_349856

namespace FockProof

lemma inverse (b : Nat) (y : OrbBasisElem b) : fockToOrb (orbToFock y) = y := by
  have e : y.cohom.map (finSum b) = y.sector.mults := by
    refine List.ext_getElem (by rw [List.length_map, y.hlen]) fun i hi _ => ?_
    rw [List.getElem_map]
    exact y.hdeg i _
  obtain ⟨⟨l, hl⟩, rows, _, _⟩ := y
  change rows.map (finSum b) = l at e
  subst l
  rfl

lemma dims (b : Nat) :
    symDim b 0 = 1 ∧ symDim b 1 = b ∧
    2 * symDim b 2 = b * (b + 1) ∧
    6 * symDim b 3 = b * (b + 1) * (b + 2) := by
  induction b with
  | zero => simp [symDim]
  | succ b ih =>
    obtain ⟨_, h1, h2, h3⟩ := ih
    have e1 : symDim (b+1) 1 = b+1 := by rw [symDim, h1, symDim]
    have e2 : 2 * symDim (b+1) 2 = (b+1) * (b+1+1) := by
      rw [symDim, e1, Nat.mul_add, h2]
      ring
    refine ⟨by rw [symDim], e1, e2, ?_⟩
    rw [symDim, Nat.mul_add, h3, show 6 * symDim (b+1) 2 =
      3 * (2 * symDim (b+1) 2) by ring, e2]
    ring

lemma shift (l : List Nat) (s : Nat) :
    weightedSum (s+1) l = listSum l + weightedSum s l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [weightedSum, ih, listSum, weightedSum, Nat.succ_mul]
    omega

lemma age (n : Nat) (p : CycleProfile) :
    p.ageDouble n = n * (p.symDeg - p.numCycles) := by
  have aux (l : List Nat) (s : Nat) : ageDoubleAux n s l = n * weightedSum s l := by
    induction l generalizing s with
    | nil => simp [ageDoubleAux, weightedSum]
    | cons a l ih => rw [ageDoubleAux, ih, weightedSum, Nat.mul_add]
  unfold CycleProfile.ageDouble CycleProfile.symDeg CycleProfile.numCycles
  rw [aux, shift _ 0, Nat.add_sub_cancel_left]

lemma central (l : List Nat) (s : Nat) (hs : 0 < s) : 0 < centralizerProd s l := by
  have fact (m : Nat) : 0 < natFact m := by
    induction m with
    | zero => exact Nat.zero_lt_one
    | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih
  induction l generalizing s with
  | nil => exact Nat.zero_lt_one
  | cons a l ih =>
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hs) (fact a)) (ih _ (Nat.succ_pos s))

lemma single (k s : Nat) :
    let l := List.replicate k 0 ++ [1]
    weightedSum s l = s+k ∧ listSum l = 1 ∧ centralizerProd s l = s+k := by
  induction k generalizing s with
  | zero => simp [weightedSum, listSum, centralizerProd, natFact]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, weightedSum, listSum,
      centralizerProd, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, natFact, Nat.one_mul]
    simpa only [Nat.add_right_comm s 1 k, Nat.add_assoc] using ih (s+1)

lemma positive (l : List Nat) (h : ∀ a, l.getLast? = some a → a ≠ 0)
    (hne : l ≠ []) : 0 < listSum l := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a l ih =>
    cases l with
    | nil =>
      have ha := h a rfl
      simp [listSum, Nat.pos_of_ne_zero ha]
    | cons b l =>
      have ht := ih h (by simp)
      rw [listSum]
      omega

lemma bound (p : CycleProfile) :
    p.numCycles ≤ p.symDeg ∧ (p.numCycles = p.symDeg ↔ p.mults.length ≤ 1) := by
  obtain ⟨l,h⟩ := p
  change listSum l ≤ weightedSum 1 l ∧ (listSum l = weightedSum 1 l ↔ l.length ≤ 1)
  cases l with
  | nil => simp [listSum, weightedSum]
  | cons a l =>
    cases l with
    | nil => simp [listSum, weightedSum]
    | cons b l =>
      have hp := positive (b :: l) h (by simp)
      have hs := shift (b :: l) 0
      rw [weightedSum, Nat.one_mul, shift (b :: l) 1, listSum]
      simp only [List.length_cons]
      have gt : 0 < weightedSum 1 (b :: l) := Nat.lt_of_lt_of_le hp (Nat.le.intro hs.symm)
      constructor <;> omega

def row (b m : Nat) (i : Fin (b+1)) : Nat := if i.val = b then m else 0

lemma rowSum (b m : Nat) : finSum (b+1) (row b m) = m := by
  have zero (k : Nat) (v : Fin k → Nat) (hv : ∀ i, v i = 0) : finSum k v = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [finSum, hv, ih _ (fun i => hv _)]
  rw [finSum, zero b _ (by intro i; simp [row, Nat.ne_of_lt i.isLt]), Nat.zero_add]
  simp [row]

lemma realize (b k d : Nat) (hb : 1 ≤ b) (hk : 1 ≤ k) (hd : k ≤ d) :
    ∃ x : FockMonomial b, x.order = k ∧ x.tDegree = d := by
  cases b with
  | zero => omega
  | succ b =>
    suffices ∃ p : CycleProfile, p.numCycles = k ∧ p.symDeg = d by
      obtain ⟨p,hk',hd'⟩ := this
      have e : (p.mults.map (row b)).map (finSum (b+1)) = p.mults := by
        simp [List.map_map, Function.comp_def, rowSum]
      let y : OrbBasisElem (b+1) := {
        sector := p
        cohom := p.mults.map (row b)
        hlen := List.length_map _
        hdeg := by intros; rw [List.getElem_map, rowSum] }
      exact ⟨orbToFock y, congrArg listSum e |>.trans hk',
        congrArg (weightedSum 1) e |>.trans hd'⟩
    by_cases he : k = d
    · exact ⟨untwistedProfile k hk, by simp [CycleProfile.numCycles, untwistedProfile, listSum],
        by simp [CycleProfile.symDeg, untwistedProfile, weightedSum, he]⟩
    · let j := d - k - 1
      let p : CycleProfile := {
        mults := (k-1) :: (List.replicate j 0 ++ [1])
        noTrail := by
          intro a ha
          rw [← List.cons_append, List.getLast?_concat] at ha
          cases ha
          exact Nat.one_ne_zero }
      obtain ⟨hw,hl,_⟩ := single j 2
      refine ⟨p, ?_, ?_⟩
      · simp only [p, CycleProfile.numCycles, listSum, hl]
        omega
      · simp only [p, CycleProfile.symDeg, weightedSum, Nat.one_mul]
        change k - 1 + weightedSum 2 (List.replicate j 0 ++ [1]) = d
        rw [hw]
        omega

end FockProof

open FockProof

theorem OMA.solution : type_of% @OMA.S_mo_349856.main := by
  refine ⟨⟨fun _ _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩,
    ⟨fun p => central p.mults 1 Nat.zero_lt_one, ?_, ?_, age, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, realize⟩⟩
  · intro b y
    have e := inverse b y
    exact ⟨e, congrArg (fun z => z.sector.symDeg) e,
      congrArg (fun z => z.sector.numCycles) e⟩
  · intro b
    obtain ⟨h0,h1,h2,h3⟩ := dims b
    simp only [sectorDim, h0, h1, Nat.mul_one, Nat.one_mul]
    refine ⟨True.intro, True.intro, ?_, ?_⟩
    · rw [Nat.mul_add, h2]
      ring
    · rw [Nat.mul_add, Nat.mul_add, h3]
      ring
  · intro r hr
    obtain ⟨hd,hk,hc⟩ := single (r-1) 1
    have e : 1 + (r-1) = r := by omega
    have deg : (singleCycleProfile r).symDeg = r := hd.trans e
    refine ⟨deg, hk, hc.trans e, fun n => ?_⟩
    rw [age, deg, show (singleCycleProfile r).numCycles = 1 from hk]
  · intro m hm
    simp [untwistedProfile, CycleProfile.symDeg, CycleProfile.numCycles,
      CycleProfile.centralizerOrder, weightedSum, listSum, centralizerProd]
  · intro n hn p
    have h := (bound p).1
    rw [age, Nat.mul_eq_zero]
    omega
  · intro b d hb
    have ex : ∃ x : FockMonomial b, x.tDegree = d := by
      cases d with
      | zero => exact ⟨fockEmpty b, rfl⟩
      | succ d =>
        obtain ⟨x,_,hx⟩ := realize b 1 (d+1) hb (by omega) (by omega)
        exact ⟨x,hx⟩
    obtain ⟨x,hx⟩ := ex
    refine ⟨fun m => ⟨fun _ => m, x⟩, fun _ => hx, ?_⟩
    intro m₁ m₂ h
    exact congrArg (fun z : FockWithZero b => z.zeroExp ⟨0,hb⟩) h
  · intro b x hx
    have le : x.order ≤ x.tDegree := (bound (fockToOrb x).sector).1
    have hz : x.order = 0 := by omega
    obtain ⟨rows,ht⟩ := x
    cases rows with
    | nil => rfl
    | cons v vs =>
      let p := (fockToOrb (⟨v :: vs,ht⟩ : FockMonomial b)).sector
      exact False.elim ((Nat.ne_of_gt (positive p.mults p.noTrail (by
        simp [p, fockToOrb]))) hz)
  · intro b x
    obtain ⟨h,e⟩ := bound (fockToOrb x).sector
    exact ⟨h, e.trans (by simp [fockToOrb])⟩
