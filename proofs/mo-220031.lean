import OMAStatements.S_mo_220031
import Mathlib

open OMA.S_mo_220031
namespace Cone220031

variable {r p n : ℕ} {α : Fin (r+1) → ℤ} {M : AbGroup}

local instance (G : AbGroup) : Zero G.Carrier := ⟨G.zero⟩
local instance (G : AbGroup) : Add G.Carrier := ⟨G.add⟩
local instance (G : AbGroup) : Neg G.Carrier := ⟨G.neg⟩
local instance group (G : AbGroup) : AddCommGroup G.Carrier where
  zero := G.zero
  add := G.add
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel := G.add_left_neg
  add_comm := G.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma memAux (s : Simplex r p) (j : Fin (r+1)) (k : ℕ) :
    memSimplexAux s j k = true ↔ ∃ i, i.val < k ∧ s.toFun i = j := by
  induction k with
  | zero => simp [memSimplexAux]
  | succ k ih =>
    rw [memSimplexAux]
    split
    next h =>
      split
      next e => exact iff_of_true rfl ⟨⟨k,h⟩, by simp, eq_of_beq e⟩
      next e =>
        rw [ih]
        constructor
        · rintro ⟨i,a,b⟩
          exact ⟨i, by omega, b⟩
        · rintro ⟨i,a,b⟩
          refine ⟨i, ?_, b⟩
          by_contra! h'
          have : i = ⟨k,h⟩ := Fin.ext (by simp only; omega)
          exact e (beq_iff_eq.mpr (this ▸ b))
    next h =>
      rw [ih]
      exact exists_congr fun i => and_congr_left fun _ => by omega

lemma supAux (a : Fin (r+1) → ℤ) (s : Simplex r p) (k : ℕ) :
    supportedOnAux a s k = true ↔
      ∀ j : Fin (r+1), j.val < k → a j < 0 → ∃ i, s.toFun i = j := by
  induction k with
  | zero => simp [supportedOnAux]
  | succ k ih =>
    rw [supportedOnAux]
    split
    next h =>
      rw [Bool.and_eq_true, ih]
      have hm : memSimplex s ⟨k,h⟩ = true ↔ ∃ i, s.toFun i = ⟨k,h⟩ := by
        rw [memSimplex, memAux]
        exact exists_congr fun i => and_iff_right i.isLt
      constructor
      · rintro ⟨u,v⟩ j hj e
        by_cases l : j.val < k
        · exact v j l e
        have : j = ⟨k,h⟩ := Fin.ext (by simp only; omega)
        subst j
        exact hm.mp (by simpa [e] using u)
      · intro w
        refine ⟨?_, fun j l => w j (by omega)⟩
        split
        next e => exact hm.mpr (w _ (by simp) e)
        · rfl
    next h =>
      rw [ih]
      exact forall_congr' fun j => imp_congr_left (by omega)

lemma support (a : Fin (r+1) → ℤ) (s : Simplex r p) :
    supportedOnBool a s = true ↔ SupportedOn a s := by
  rw [supportedOnBool, supAux]
  exact forall_congr' fun j => imp_iff_right j.isLt

lemma extS {s t : Simplex r p} (h : ∀ i, s.toFun i = t.toFun i) : s = t := by
  cases s
  cases t
  congr
  exact funext h

lemma inj (s : Simplex r p) : Function.Injective s.toFun :=
  StrictMono.injective (fun i j => s.strictMono i j)

lemma skip (i : Fin (n+1)) (j : Fin n) : skipIdx i j = i.succAbove j := by
  by_cases h : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, skipIdx, if_pos h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ j.castSucc from le_of_not_gt h),
      skipIdx, if_neg h]
    rfl

lemma miss (i : Fin (n+1)) (j : Fin n) : skipIdx i j ≠ i := by
  unfold skipIdx
  split <;> simp only [ne_eq, Fin.ext_iff] <;> omega

def other (i : Fin (n+1)) (j : Fin n) : Fin n :=
  if h : j.val < i.val then ⟨i.val-1, by omega⟩ else ⟨i.val, by omega⟩

lemma swap (i : Fin (n+1)) (j : Fin n) :
    skipIdx (skipIdx i j) (other i j) = i ∧ other (skipIdx i j) (other i j) = j := by
  simp only [Fin.ext_iff, skipIdx, other, apply_ite Fin.val, apply_dite Fin.val]
  split_ifs <;> omega

lemma faces (s : Simplex r (p+2)) (i : Fin (p+3)) (j : Fin (p+2)) :
    face (face s i) j = face (face s (skipIdx i j)) (other i j) := by
  apply extS
  intro k
  simp only [face]
  apply congrArg s.toFun
  simp only [Fin.ext_iff, skipIdx, other, apply_ite Fin.val, apply_dite Fin.val]
  split_ifs <;> omega

def sg {A : Type} [AddCommGroup A] (k : ℕ) (x : A) :=
  if k % 2 = 0 then x else -x

variable {A : Type} [AddCommGroup A]

lemma sg0 (k : ℕ) : sg k (0 : A) = 0 := by simp [sg]

lemma twice (k : ℕ) (x : A) : sg k (sg k x) = x := by
  unfold sg
  split <;> simp

lemma sgSum (k : ℕ) (f : Fin n → A) :
    sg k (∑ i, f i) = ∑ i, sg k (f i) := by
  by_cases h : k % 2 = 0 <;> simp [sg, h, Finset.sum_neg_distrib]

lemma signs (i : Fin (n+1)) (j : Fin n) (x : A) :
    sg i.val (sg j.val x) = -sg (skipIdx i j).val (sg (other i j).val x) := by
  simp only [skipIdx, other, apply_ite Fin.val, apply_dite Fin.val, sg]
  split_ifs <;> first | omega | simp

lemma crossSigns (i : Fin (n+1)) (j : Fin n) (x : A) :
    sg j.val (sg (other i j).val x) = -sg i.val (sg (skipIdx i j).val x) := by
  simp only [skipIdx, other, apply_ite Fin.val, apply_dite Fin.val, sg]
  split_ifs <;> first | omega | simp

lemma asSum (f : Fin n → M.Carrier) : abSum M f = ∑ i, f i := by
  induction n with
  | zero => rw [abSum, Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ n ih =>
    rw [abSum, ih, Fin.sum_univ_castSucc f]
    rfl

def valC (c : CechCochain r α p M) (s : Simplex r p) : M.Carrier :=
  if h : supportedOnBool α s = true then c s h else 0

lemma valid (c : CechCochain r α p M) (s : Simplex r p)
    (h : supportedOnBool α s = true) :
    valC c s = c s h := dif_pos h

lemma diff (c : CechCochain r α p M) (s : Simplex r (p+1)) :
    valC (cechDiff c) s = ∑ i, sg i.val (valC c (face s i)) := by
  by_cases h : supportedOnBool α s = true
  · rw [valid _ _ h, cechDiff, asSum]
    apply Finset.sum_congr rfl
    intro i _
    unfold valC
    split
    · rfl
    · exact (sg0 _).symm
  · rw [valC, dif_neg h, eq_comm]
    apply Finset.sum_eq_zero
    intro i _
    have hn : ¬ supportedOnBool α (face s i) = true := by
      intro e
      apply h
      apply (support _ _).mpr
      intro j hj
      obtain ⟨k,hk⟩ := (support _ _).mp e j hj
      exact ⟨skipIdx i k,hk⟩
    rw [valC, dif_neg hn, sg0]

lemma closed (c : CechCochain r α p M) (hc : cechDiff c = cechZero r α (p+1) M)
    (s : Simplex r (p+1)) : ∑ i, sg i.val (valC c (face s i)) = 0 := by
  rw [← diff, hc, valC]
  split <;> rfl

lemma square (c : CechCochain r α p M) :
    cechDiff (cechDiff c) = cechZero r α (p+2) M := by
  funext s h
  rw [← valid (cechDiff (cechDiff c)) s h, diff]
  change _ = (0 : M.Carrier)
  simp only [diff, sgSum]
  rw [← Fintype.sum_prod_type']
  apply Finset.sum_involution (fun x _ => (skipIdx x.1 x.2, other x.1 x.2))
  · rintro ⟨i,j⟩ _
    dsimp
    rw [faces s i j, signs i j, neg_add_cancel]
  · rintro ⟨i,j⟩ _ _ e
    exact miss i j (congrArg Prod.fst e)
  · intros; simp
  · rintro ⟨i,j⟩ _
    exact Prod.ext (swap i j).1 (swap i j).2

variable (v : Fin (r+1))

lemma insert (s : Simplex r p) (h : ∀ i, s.toFun i ≠ v) :
    ∃ t : Simplex r (p+1), ∃ i, t.toFun i = v ∧ face t i = s := by
  classical
  let P := fun k : ℕ => ∀ j : Fin (p+1), k ≤ j.val → v < s.toFun j
  have hp : ∃ k, P k := ⟨p+1, fun j e => by omega⟩
  let i : Fin (p+2) := ⟨Nat.find hp, Nat.lt_succ_of_le
    (Nat.find_min' hp (show P (p+1) from fun j e => by omega))⟩
  have hs : StrictMono (i.insertNth v s.toFun) := by
    apply (Fin.strictMono_insertNth_iff _ _ _).mpr
    refine ⟨fun a b => s.strictMono a b, ?_, fun j e => Nat.find_spec hp j e⟩
    intro j e
    by_contra! l
    apply Nat.find_min hp (show j.val < Nat.find hp from e)
    intro k hk
    exact lt_of_lt_of_le (lt_of_le_of_ne l (h j).symm)
      ((show StrictMono s.toFun from fun a b => s.strictMono a b).monotone hk)
  refine ⟨⟨i.insertNth v s.toFun, fun a b hab => hs hab⟩, i, ?_, ?_⟩
  · simp
  · apply extS
    intro j
    simp [face, skip]

lemma orderIdx (s t : Simplex r (p+1)) (i j : Fin (p+2))
    (e : s.toFun i = t.toFun j) (f : face s i = face t j) : i ≤ j := by
  by_contra! l
  let k : Fin (p+1) := ⟨j.val, by omega⟩
  have a : skipIdx i k < i := by
    simp only [skipIdx, k, Fin.lt_def, apply_ite Fin.val]
    split <;> omega
  have b : j < skipIdx j k := by
    simp [skipIdx, k, Fin.lt_def]
  have z : s.toFun (skipIdx i k) = t.toFun (skipIdx j k) :=
    congrArg (fun u => Simplex.toFun u k) f
  have y := s.strictMono _ _ a
  rw [z,e] at y
  exact (t.strictMono _ _ b).not_gt y

lemma uniqueS (s t : Simplex r (p+1)) (i j : Fin (p+2))
    (e : s.toFun i = t.toFun j) (f : face s i = face t j) : i = j ∧ s = t := by
  have eq := le_antisymm (orderIdx s t i j e f) (orderIdx t s j i e.symm f.symm)
  subst j
  refine ⟨rfl, extS fun k => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l,rfl⟩
  · exact e
  · rw [← skip]
    exact congrArg (fun u => Simplex.toFun u l) f

lemma cone (hv : 0 ≤ α v) (c : CechCochain r α (p+1) M) :
    ∃ b : CechCochain r α p M,
      (∀ s : Simplex r (p+1), ∀ i, s.toFun i = v →
        valC b (face s i) = sg i.val (valC c s)) ∧
      (∀ s : Simplex r p, ∀ i, s.toFun i = v → valC b s = 0) := by
  classical
  have aux (s : Simplex r p) : ∃ x : M.Carrier,
      (∀ t : Simplex r (p+1), ∀ i, t.toFun i = v → face t i = s →
        x = sg i.val (valC c t)) ∧ (∀ i, s.toFun i = v → x = 0) := by
    by_cases h : ∀ i, s.toFun i ≠ v
    · obtain ⟨t,i,e,f⟩ := insert v s h
      refine ⟨sg i.val (valC c t), ?_, fun j a => (h j a).elim⟩
      intro u j a b
      obtain ⟨rfl,rfl⟩ := uniqueS t u i j (e.trans a.symm) (f.trans b.symm)
      rfl
    · push Not at h
      obtain ⟨j,hj⟩ := h
      refine ⟨0, ?_, fun _ _ => rfl⟩
      rintro t i e rfl
      exact (miss i j (inj t (hj.trans e.symm))).elim
  choose g hg using aux
  let b : CechCochain r α p M := fun s _ => g s
  refine ⟨b, ?_, ?_⟩
  · intro s i e
    by_cases h : supportedOnBool α (face s i) = true
    · rw [valid b _ h]
      exact (hg _).1 s i e rfl
    have hn : ¬ supportedOnBool α s = true := by
      intro a
      apply h
      apply (support _ _).mpr
      intro j hj
      obtain ⟨k,hk⟩ := (support _ _).mp a j hj
      rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l,rfl⟩
      · rw [← hk,e] at hj
        omega
      · rw [← skip] at hk
        exact ⟨l,hk⟩
    rw [valC, dif_neg h, valC, dif_neg hn, sg0]
  · intro s i e
    unfold valC
    split
    · exact (hg s).2 i e
    · rfl

lemma contract (hv : 0 ≤ α v) (c : CechCochain r α (p+1) M)
    (hc : cechDiff c = cechZero r α (p+2) M) :
    ∃ b : CechCochain r α p M, cechDiff b = c := by
  obtain ⟨b,hb,hz⟩ := cone v hv c
  refine ⟨b, ?_⟩
  funext s h
  rw [← valid (cechDiff b) s h, ← valid c s h, diff]
  by_cases a : ∀ i, s.toFun i ≠ v
  · obtain ⟨t,i,e,rfl⟩ := insert v s a
    have d := closed c hc t
    rw [Fin.sum_univ_succAbove _ i] at d
    have u := congrArg (sg i.val) (eq_neg_of_add_eq_zero_left d)
    rw [twice] at u
    rw [u]
    have neg (x : M.Carrier) : sg i.val (-x) = -sg i.val x := by
      unfold sg
      split <;> rfl
    rw [neg, sgSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← skip, faces t i j, hb _ _ (by simp only [face, (swap i j).1, e])]
    exact crossSigns i j _
  · push Not at a
    obtain ⟨i,e⟩ := a
    rw [Fin.sum_univ_succAbove _ i, hb s i e, twice]
    suffices (∑ j, sg (i.succAbove j).val (valC b (face s (i.succAbove j)))) = 0 by
      rw [this, add_zero]
    apply Finset.sum_eq_zero
    intro j _
    rw [← skip, hz _ (other i j) (by simp only [face, (swap i j).1, e]), sg0]

lemma total {n : ℕ} (a : Fin n → ℤ) : finSum a = ∑ i, a i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc a]

lemma vanish (ha : finSum α = 0) (M : AbGroup) (p : ℕ)
    (c : CechCochain r α (p+1) M) (hc : cechDiff c = cechZero r α (p+2) M) :
    ∃ b : CechCochain r α p M, cechDiff b = c := by
  have ex : ∃ v, 0 ≤ α v := by
    by_contra! h
    rw [total] at ha
    exact (Finset.sum_neg (fun i _ => h i) Finset.univ_nonempty).ne ha
  obtain ⟨w,hw⟩ := ex
  exact contract w hw c hc

def pt : Simplex r 0 := ⟨fun _ => v, fun i j h => by omega⟩

lemma point (s : Simplex r 0) : s = pt (s.toFun 0) := by
  apply extS
  intro i
  rw [show i = 0 by omega]
  rfl

lemma edge (c : CechCochain r α 0 M) (hc : cechDiff c = cechZero r α 1 M)
    (s : Simplex r 0) : valC c s = valC c (pt v) := by
  by_cases a : ∀ i, s.toFun i ≠ v
  · obtain ⟨t,i,e,rfl⟩ := insert v s a
    have d := closed c hc t
    rw [Fin.sum_univ_two] at d
    change valC c (face t 0) + -valC c (face t 1) = 0 at d
    have u := eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact d :
      valC c (face t 0) - valC c (face t 1) = 0)
    fin_cases i
    · have z : face t 1 = pt v := (point _).trans (congrArg pt e)
      rw [← z]
      exact u
    · have z : face t 0 = pt v := (point _).trans (congrArg pt e)
      rw [← z]
      exact u.symm
  · push Not at a
    obtain ⟨i,e⟩ := a
    rw [show i = 0 by omega] at e
    rw [point s, e]

lemma full (s : Simplex r p) : supportedOnBool (fun _ => 0) s = true :=
  (support _ _).mpr fun _ h => (lt_irrefl _ h).elim

lemma trivialDegree (ha : finSum α = 0) (hn : ∃ j, α j ≠ 0)
    (c : CechCochain r α 0 M) (hc : cechDiff c = cechZero r α 1 M) :
    c = cechZero r α 0 M := by
  have ex : ∃ j, α j < 0 := by
    by_contra! h
    obtain ⟨j,hj⟩ := hn
    rw [total] at ha
    exact hj ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp ha j (Finset.mem_univ _))
  obtain ⟨j,hj⟩ := ex
  have ex' : ∃ k, 0 ≤ α k := by
    by_contra! h
    rw [total] at ha
    exact (Finset.sum_neg (fun i _ => h i) Finset.univ_nonempty).ne ha
  obtain ⟨k,hk⟩ := ex'
  have u : ¬ supportedOnBool α (pt k) = true := by
    intro e
    obtain ⟨i,hi⟩ := (support _ _).mp e j hj
    change k = j at hi
    subst k
    omega
  funext s h
  rw [← valid c s h, edge k c hc, valC, dif_neg u]
  rfl

lemma augClosed (r : ℕ) (M : AbGroup) (m : M.Carrier) :
    cechDiff (cechAug r M m) = cechZero r (fun _ => 0) 1 M := by
  funext s h
  rw [← valid (cechDiff (cechAug r M m)) s h, diff, Fin.sum_univ_two,
    valid _ _ (full _), valid _ _ (full _)]
  exact add_neg_cancel m

lemma augUnique (c : CechCochain r (fun _ => 0) 0 M)
    (hc : cechDiff c = cechZero r (fun _ => 0) 1 M) :
    ∃ m : M.Carrier, cechAug r M m = c ∧ ∀ m', cechAug r M m' = c → m' = m := by
  let s := pt (0 : Fin (r+1))
  refine ⟨valC c s, ?_, ?_⟩
  · funext t h
    exact (edge 0 c hc t).symm.trans (valid c t h)
  · intro m' e
    rw [valid c s (full s), ← e]
    rfl

lemma poly (p : PolyZ) :
    sectionAction p 1 = 0 ↔ ∃ q : PolyZ, ∀ k, p.coeff k = (mulByU q).coeff k := by
  rw [sectionAction, mul_one]
  constructor
  · intro h
    refine ⟨⟨fun k => p.coeff (k+1), p.deg, fun k hk => p.vanish _ (by omega)⟩, ?_⟩
    intro k
    cases k
    · exact h
    · rfl
  · rintro ⟨q,h⟩
    exact h 0

end Cone220031

open Cone220031

theorem OMA.solution : type_of% @OMA.S_mo_220031.main := by
  refine ⟨fun a s => support a s, fun _ _ _ _ c => square c,
    fun _ _ ha => vanish ha, fun r M => ⟨augClosed r M, fun c hc => augUnique c hc⟩,
    fun _ _ ha hn _ c hc => trivialDegree ha hn c hc,
    ⟨rfl, by change true ≠ false; decide, fun _ _ ha => vanish ha zmod2AbGroup⟩,
    poly, fun _ _ hn h => (mul_eq_zero.mp h).resolve_left hn,
    fun q h k => h (k+1), rfl, by decide⟩
