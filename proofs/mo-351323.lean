import OMAStatements.S_mo_351323
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
The coordinate count and sharp maximum are from mo-351323.R1.H2.
The free coefficients in row i have columns in
[max(f(i) - 1, f(i - 1)), f(f(i) - 1)).

Between projective simples, each nonprojective syzygy gives a distinct
strict jump of the stop map. In the cyclic case, finite global dimension
forces projectivity once the images of the stop map on residues stabilize.
Each jump contributes at least one free coefficient, or at least two in the
cyclic case.
-/

open OMA.S_mo_351323
open scoped BigOperators
namespace NakayamaCount

def lower (f : ℤ → ℤ) (i : ℤ) := max (f i - 1) (f (i-1))
def upper (f : ℤ → ℤ) (i : ℤ) := f (f i-1)
def width (f : ℤ → ℤ) (i : ℤ) := (upper f i - lower f i).toNat

private lemma end_value {K : Type} [Field K] {n : ℕ} {a : Presentation n}
    (x : homSpace K a) (r : Fin n) {j t : ℤ}
    (h : Entry a.stop (r.val + 1) j t) :
    x.val r j t = x.val r j (a.stop (r.val+1)-1) := by
  obtain ⟨hit, hti, _, hjt⟩ := h
  suffices step : ∀ k : ℕ, t + k < a.stop (r.val+1) →
      x.val r j t = x.val r j (t+k) by
    let k := (a.stop (r.val+1)-1-t).toNat
    have hk : t + (k:ℤ) = a.stop (r.val+1)-1 := by dsimp [k]; omega
    exact hk ▸ step k (by omega)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hs : t + (k:ℤ) + 1 < a.stop (r.val+1) := by omega
    rw [Nat.cast_succ, ← add_assoc]
    apply (ih (by omega)).trans
    by_cases hy : t + (k:ℤ) ≤ j
    · exact x.property.2 r j _ hy (hjt.trans_le (a.mono (by omega))) (by omega) hs
    · have hzero (v : ℤ) (hv : j < v) : x.val r j v = 0 :=
        x.property.1 r j v (fun he => (not_lt_of_ge he.2.2.1) hv)
      rw [hzero _ (by omega), hzero _ (by omega)]

private lemma end_zero {K : Type} [Field K] {n : ℕ} {a : Presentation n}
    (x : homSpace K a) (r : Fin n) (j : ℤ)
    (h : ¬ (lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1))) :
    x.val r j (a.stop (r.val+1)-1) = 0 := by
  let i : ℤ := r.val+1
  change x.val r j (a.stop i-1) = 0
  by_cases he : Entry a.stop i j (a.stop i-1)
  · obtain ⟨_,_,hj,hup⟩ := he
    have hc : j < a.stop (i-1) := by
      change ¬ (max (a.stop i-1) (a.stop (i-1)) ≤ j ∧ j < a.stop (a.stop i-1)) at h
      omega
    have hp := a.positive i
    have hc' := hc.trans_le (a.mono (show i-1 ≤ i by omega))
    have heq := end_value x r (j:=j) (t:=i)
      (show Entry a.stop i j i from ⟨le_rfl, hp, by omega, hc'⟩)
    have hstart := x.property.2 r j (i-1) (by omega) hc (by change i ≤ i-1+1; omega)
      (by change i-1+1 < a.stop i; omega)
    have hz := x.property.1 r j (i-1) (show ¬ Entry a.stop i j (i-1) from fun hh => by
      have := hh.1; omega)
    simpa [i] using heq.symm.trans ((by simpa using hstart.symm : x.val r j i = x.val r j (i-1)).trans hz)
  · exact x.property.1 _ _ _ he

abbrev Slot {n : ℕ} (a : Presentation n) (r : Fin n) :=
  Fin (width a.stop (r.val+1))

private def col {n : ℕ} (a : Presentation n) (r : Fin n) (k : Slot a r) : ℤ :=
  lower a.stop (r.val+1) + k.val

private lemma col_ok {n : ℕ} (a : Presentation n) (r : Fin n) (k : Slot a r) :
    lower a.stop (r.val+1) ≤ col a r k ∧ col a r k < upper a.stop (r.val+1) := by
  have hk := k.isLt
  unfold width at hk
  dsimp [col]
  omega

private def slotOf {n : ℕ} (a : Presentation n) (r : Fin n) (j : ℤ)
    (h : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)) : Slot a r :=
  ⟨(j-lower a.stop (r.val+1)).toNat, by unfold width; omega⟩

private noncomputable def extend {K : Type} [Field K] {n : ℕ} (a : Presentation n)
    (v : (r : Fin n) → Slot a r → K) (r : Fin n) (j t : ℤ) : K := by
  classical
  exact if h : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) then
    if Entry a.stop (r.val+1) j t then v r (slotOf a r j h) else 0 else 0

private lemma extend_mem {K : Type} [Field K] {n : ℕ} (a : Presentation n)
    (v : (r : Fin n) → Slot a r → K) : extend a v ∈ homSpace K a := by
  classical
  constructor
  · intro r j t h
    by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) <;>
      simp [extend, hb, h]
  · intro r j t htj hjt hi ht
    by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)
    · have hlow := hb.1
      unfold lower at hlow
      have hp : (r.val : ℤ)+1 ≤ t := by
        by_contra! h
        have hh := a.mono (show t ≤ (r.val+1:ℤ)-1 by omega)
        omega
      have h₁ : Entry a.stop (r.val+1) j t := ⟨hp, by omega, htj, hjt⟩
      have h₂ : Entry a.stop (r.val+1) j (t+1) :=
        ⟨hi, ht, by omega, hjt.trans_le (a.mono (by omega))⟩
      simp [extend, hb, h₁, h₂]
    · simp [extend, hb]

noncomputable def coordinates (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    homSpace K a ≃ₗ[K] ((r : Fin n) → Slot a r → K) where
  toFun x r k := x.val r (col a r k) (a.stop (r.val+1)-1)
  invFun v := ⟨extend a v, extend_mem a v⟩
  left_inv x := by
    classical
    apply Subtype.ext
    funext r j t
    change extend a (fun s k => x.val s (col a s k) (a.stop (s.val+1)-1)) r j t = x.val r j t
    by_cases he : Entry a.stop (r.val+1) j t
    · rw [end_value x r he]
      by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)
      · have hc : col a r (slotOf a r j hb) = j := by dsimp [col,slotOf]; omega
        simp [extend, hb, he, hc]
      · simp [extend, hb, end_zero x r j hb]
    · rw [x.property.1 _ _ _ he]
      by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) <;>
        simp [extend, hb, he]
  right_inv v := by
    classical
    funext r k
    have hb := col_ok a r k
    have hh := hb.1
    unfold lower at hh
    have hp := a.positive (r.val+1)
    have he : Entry a.stop (r.val+1) (col a r k) (a.stop (r.val+1)-1) :=
      ⟨by omega, by omega, by omega, hb.2⟩
    have hk : slotOf a r (col a r k) hb = k := by
      apply Fin.ext
      simp [slotOf, col]
    change extend a v r _ _ = _
    simp [extend,hb,he,hk]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    Module.finrank K (homSpace K a) = ∑ r : Fin n, width a.stop (r.val+1) := by
  rw [(coordinates K a).finrank_eq, Module.finrank_pi_fintype]
  simp [Slot]
end NakayamaCount

open OMA.S_mo_351323
open scoped BigOperators
namespace NakayamaCount

def relabel {n : ℕ} (a : Presentation n) (s : ℤ) : Presentation n where
  stop t := a.stop (t+s)-s
  mono := fun _ _ h => sub_le_sub_right (a.mono (by omega)) _
  positive t := by have h := a.positive (t+s); omega
  periodic t := by
    rw [show t+(n:ℤ)+s = t+s+n by ring, a.periodic]
    ring

private lemma width_periodic {n : ℕ} (a : Presentation n) (t : ℤ) :
    width a.stop (t+n) = width a.stop t := by
  unfold width upper lower
  rw [a.periodic, show t+n-1 = t-1+n by ring, a.periodic,
    show a.stop t+n-1 = (a.stop t-1)+n by ring, a.periodic]
  omega

private lemma width_relabel {n : ℕ} (a : Presentation n) (s t : ℤ) :
    width (relabel a s).stop t = width a.stop (t+s) := by
  simp only [width,upper,lower,relabel]
  rw [show a.stop (t+s)-s-1+s = a.stop (t+s)-1 by ring,
    show t-1+s = t+s-1 by ring]
  omega

private lemma sum_translate {n : ℕ} (g : ℤ → ℕ) (h : ∀ t : ℤ, g (t+n)=g t) (s : ℤ) :
    ∑ r : Fin n, g ((r.val:ℤ)+s) = ∑ r : Fin n, g (r.val:ℤ) := by
  cases n with
  | zero => simp
  | succ k =>
    let S (z : ℤ) := ∑ r : Fin (k+1), g ((r.val:ℤ)+z)
    have step (z : ℤ) : S (z+1) = S z := by
      unfold S
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun r : Fin (k+1) => g ((r.val:ℤ)+z))]
      simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,Fin.val_succ,Nat.cast_succ,Nat.cast_zero,zero_add]
      rw [show (k:ℤ)+(z+1)=z+(k+1:ℕ) by push_cast; ring, h]
      rw [add_comm (g z)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    have allz (z : ℤ) : S z = S 0 := by
      induction z using Int.induction_on with
      | zero => rfl
      | succ i ih => exact (step _).trans ih
      | pred i ih =>
        exact ((by simpa using step (-(i:ℤ)-1) : S (-(i:ℤ)) = S (-(i:ℤ)-1))).symm.trans ih
    simpa [S] using allz s

theorem dim_relabel (K : Type) [Field K] {n : ℕ} (a : Presentation n) (s : ℤ) :
    Module.finrank K (homSpace K (relabel a s)) = Module.finrank K (homSpace K a) := by
  rw [dimension,dimension]
  simp_rw [width_relabel]
  convert sum_translate (n:=n) (fun t => width a.stop (t+1))
    (fun t => by rw [show t+n+1=t+1+n by ring, width_periodic]) s using 1
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ring
end NakayamaCount
open OMA.S_mo_351323 NakayamaCount
open scoped BigOperators

namespace NakayamaCount

private lemma row_bound {n : ℕ} (hn : 2 ≤ n) (a : Presentation n)
    (hq : a.stop (a.stop 0) = a.stop 1) (r : Fin n) :
    width a.stop (r.val+1) ≤ n + (if r.val = 0 then 1 else 0) := by
  let i : ℤ := r.val+1
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hi' : i ≤ n := by dsimp [i]; have := r.isLt; omega
  have hperiod : a.stop (n:ℤ) = a.stop 0 + n := by simpa using a.periodic 0
  have hlo := a.mono hi
  have hhi := a.mono hi'
  have hgap := a.positive (a.stop 0)
  rw [hq] at hgap
  have hm : a.stop i - 1 ≤ lower a.stop i := le_max_left _ _
  have hp : a.stop (i-1) ≤ lower a.stop i := le_max_right _ _
  change (a.stop (a.stop i-1) - lower a.stop i).toNat ≤ _
  by_cases hsmall : a.stop i-1 ≤ n
  · have h := a.mono hsmall
    omega
  · let y : ℤ := a.stop i-1-n
    have hy : y ≤ a.stop 0 := by dsimp [y]; omega
    have h := a.mono hy
    rw [hq] at h
    have he : a.stop (a.stop i-1) = a.stop y + n := by
      convert a.periodic y using 1
      dsimp [y]
      ring_nf
    by_cases hr : r.val = 0
    · rw [if_pos hr]
      omega
    · rw [if_neg hr]
      have hi₂ : 1 ≤ i-1 := by dsimp [i]; omega
      have hb := a.mono hi₂
      omega

private lemma total_bound (n : ℕ) (hn : 2 ≤ n) :
    (∑ r : Fin n, (n + if r.val = 0 then 1 else 0)) = n^2+1 := by
  have : NeZero n := ⟨by omega⟩
  have hh (r : Fin n) : r.val = 0 ↔ r = 0 := ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
  simp_rw [hh, Finset.sum_add_distrib]
  simp [sq]

/-- One relation: the path of length n starting at vertex zero vanishes. -/
private def extreme (n : ℕ) (hn : 2 ≤ n) : Presentation n where
  stop t := ((t-1)/(n:ℤ)+2)*n
  mono := by
    intro s t hst
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Int.ediv_le_ediv
      (show 0 < (n:ℤ) by omega) (sub_le_sub_right hst 1)) 2) (by omega)
  periodic := by
    intro i
    have hp : (n:ℤ) ≠ 0 := by omega
    rw [show i+n-1 = (i-1)+(n:ℤ) by ring, Int.add_ediv_of_dvd_right (a := i-1) (dvd_refl (n:ℤ)), Int.ediv_self hp]
    ring
  positive := by
    intro i
    have h := Int.lt_ediv_add_one_mul_self (i-1) (show 0 < (n:ℤ) by omega)
    nlinarith

private lemma extreme_zero {n : ℕ} (hn : 2 ≤ n) :
    (extreme n hn).stop 0 = (n:ℤ) := by
  change (((0:ℤ)-1)/(n:ℤ)+2)*n = n
  rw [Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)]
  ring

private lemma extreme_flat {n : ℕ} (hn : 2 ≤ n) {t : ℤ} (ht : 1 ≤ t) (ht' : t ≤ n) :
    (extreme n hn).stop t = 2*(n:ℤ) := by
  change ((t-1)/(n:ℤ)+2)*n = 2*n
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

private lemma extreme_row {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    width (extreme n hn).stop (r.val+1) = n + (if r.val = 0 then 1 else 0) := by
  let a := extreme n hn
  let i : ℤ := r.val+1
  have hr := r.isLt
  have hi : a.stop i = 2*n := extreme_flat hn (by dsimp [i]; omega) (by dsimp [i]; omega)
  have hend : a.stop (2*n-1) = 3*n := by
    have h := a.periodic ((n:ℤ)-1)
    have hx : a.stop ((n:ℤ)-1) = 2*n := extreme_flat hn (by omega) (by omega)
    rw [show (n:ℤ)-1+n = 2*n-1 by ring, hx] at h
    omega
  change (a.stop (a.stop i-1) - max (a.stop i-1) (a.stop (i-1))).toNat = _
  rw [hi,hend]
  by_cases h0 : r.val = 0
  · rw [if_pos h0, show i-1=0 by dsimp [i]; omega, extreme_zero hn]; omega
  · rw [if_neg h0, extreme_flat hn (show 1 ≤ i-1 by dsimp [i]; omega)
      (show i-1 ≤ n by dsimp [i]; omega)]
    omega

end NakayamaCount

private theorem sharpMaximum : maximumQuestion := by
  intro K _ n hn
  constructor
  · rintro a ⟨s,hs⟩
    let b := relabel a s
    have hq : b.stop (b.stop 0) = b.stop 1 := by
      simpa [b,relabel,add_comm 1 s] using congrArg (fun y : ℤ => y-s) hs
    rw [← dim_relabel K a s, dimension]
    exact (Finset.sum_le_sum (fun r _ => row_bound hn b hq r)).trans_eq (total_bound n hn)
  · refine ⟨extreme n hn, ⟨0, ?_⟩, ?_⟩
    · simp only [zero_add]
      rw [extreme_zero hn, extreme_flat hn (by omega) le_rfl, extreme_flat hn le_rfl (by omega)]
    · rw [dimension]
      exact (Finset.sum_congr rfl (fun r _ => extreme_row hn r)).trans (total_bound n hn)

namespace NakayamaCount

private def projective (f : ℤ → ℤ) (p : ℤ × ℤ) : Prop :=
  p.1 = p.2 ∨ p.2 = f p.1

/-- The interval syzygy formula sends a zero interval to a projective interval. -/
private def next (f : ℤ → ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2, f p.1)

private lemma next_projective {f : ℤ → ℤ} {p : ℤ × ℤ} (h : projective f p) :
    projective f (next f p) := by
  rcases h with h | h
  · exact Or.inr (congrArg f h)
  · exact Or.inl h

private lemma iterate_next_projective {f : ℤ → ℤ} (k : ℕ) {p : ℤ × ℤ}
    (h : projective f p) : projective f ((next f)^[k] p) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact next_projective ih

private lemma syzygy_projective {f : ℤ → ℤ} {p : ℤ × ℤ} (h : projective f p) :
    projective f (syzygy f p) := by
  by_cases hz : p.1 = p.2
  · simpa [syzygy, hz] using h
  · simpa [syzygy, hz, next] using next_projective h

private lemma iterate_projective_iff (f : ℤ → ℤ) (d : ℕ) (p : ℤ × ℤ) :
    projective f ((next f)^[d] p) ↔ projective f ((syzygy f)^[d] p) := by
  have he : (next f)^[d] p = (syzygy f)^[d] p ∨
      (projective f ((next f)^[d] p) ∧ projective f ((syzygy f)^[d] p)) := by
    induction d with
    | zero => exact Or.inl rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases ih with he | ⟨hl, hr⟩
      · rw [he]
        let q := (syzygy f)^[d] p
        change next f q = syzygy f q ∨ (projective f (next f q) ∧ projective f (syzygy f q))
        by_cases hz : q.1 = q.2
        · exact Or.inr ⟨next_projective (Or.inl hz), syzygy_projective (Or.inl hz)⟩
        · exact Or.inl (by simp [next, syzygy, hz])
      · exact Or.inr ⟨next_projective hl, syzygy_projective hr⟩
  rcases he with he | ⟨hl, hr⟩
  · rw [he]
  · exact iff_of_true hl hr

private lemma iterate_next_even (f : ℤ → ℤ) (k : ℕ) (p : ℤ × ℤ) :
    (next f)^[2*k] p = (f^[k] p.1, f^[k] p.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    rfl

private def valid (f : ℤ → ℤ) (p : ℤ × ℤ) : Prop :=
  p.1 ≤ p.2 ∧ p.2 ≤ f p.1

private lemma iterate_next_valid {f : ℤ → ℤ} (hf : Monotone f) (d : ℕ)
    {p : ℤ × ℤ} (hp : valid f p) : valid f ((next f)^[d] p) := by
  induction d with
  | zero => exact hp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.2, hf ih.1⟩

private lemma active_of_valid {f : ℤ → ℤ} {p : ℤ × ℤ} (hp : valid f p)
    (hq : ¬ projective f p) : p.1 < p.2 ∧ p.2 < f p.1 :=
  ⟨lt_of_le_of_ne hp.1 (fun h => hq (Or.inl h)),
   lt_of_le_of_ne hp.2 (fun h => hq (Or.inr h))⟩

private lemma not_projective_of_active {f : ℤ → ℤ} {p : ℤ × ℤ}
    (h : p.1 < p.2 ∧ p.2 < f p.1) : ¬ projective f p :=
  fun hp => hp.elim h.1.ne h.2.ne

private lemma simple_valid {n : ℕ} (a : Presentation n) (i : ℤ) :
    valid a.stop (i,i+1) := by
  have hi := a.positive i
  constructor <;> dsimp <;> omega

private lemma globalDimLE_iff {n d : ℕ} (a : Presentation n) :
    globalDimLE a d ↔ ∀ i : ℤ, projective a.stop ((next a.stop)^[d] (i,i+1)) :=
  forall_congr' fun i => (iterate_projective_iff a.stop d (i,i+1)).symm

private lemma globalDimLE_mono {n d e : ℕ} (a : Presentation n) (hde : d ≤ e)
    (hd : globalDimLE a d) : globalDimLE a e := by
  rw [globalDimLE_iff] at hd ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
  intro i
  rw [add_comm, Function.iterate_add_apply]
  exact iterate_next_projective k (hd i)

private def row {n : ℕ} (r : Fin n) : ℤ := (r.val : ℤ) + 1

private def residue {n : ℕ} (hn : 0 < n) (i : ℤ) : Fin n :=
  ⟨((i-1) % (n:ℤ)).toNat, by
    have := Int.emod_lt_of_pos (i-1) (show (0:ℤ) < n by omega)
    omega⟩

private lemma row_residue {n : ℕ} (hn : 0 < n) (i : ℤ) :
    row (residue hn i) = (i-1) % (n:ℤ) + 1 := by
  have := Int.emod_nonneg (i-1) (show (n:ℤ) ≠ 0 by omega)
  change (((i-1) % (n:ℤ)).toNat : ℤ) + 1 = _
  omega

private lemma row_residue_of_bounds {n : ℕ} (hn : 0 < n) {i : ℤ}
    (hi : 1 ≤ i) (hi' : i ≤ n) : row (residue hn i) = i := by
  rw [row_residue, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private lemma row_decompose {n : ℕ} (hn : 0 < n) (i : ℤ) :
    row (residue hn i) + (n:ℤ)*((i-1)/(n:ℤ)) = i := by
  rw [row_residue]
  have := Int.mul_ediv_add_emod (i-1) (n:ℤ)
  omega

private lemma residue_add_mul {n : ℕ} (hn : 0 < n) (i k : ℤ) :
    residue hn (i+(n:ℤ)*k) = residue hn i := by
  apply Fin.ext
  change ((i+(n:ℤ)*k-1) % (n:ℤ)).toNat = ((i-1) % (n:ℤ)).toNat
  rw [show i+(n:ℤ)*k-1 = (i-1)+(n:ℤ)*k by ring, Int.add_mul_emod_self_left]

private lemma stop_add_mul {n : ℕ} (a : Presentation n) (i k : ℤ) :
    a.stop (i+(n:ℤ)*k) = a.stop i+(n:ℤ)*k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [show i+(n:ℤ)*((j:ℤ)+1) = (i+(n:ℤ)*j)+n by ring, a.periodic, ih]
    ring
  | pred j ih =>
    have hp := a.periodic (i+(n:ℤ)*(-(j:ℤ)-1))
    rw [show i+(n:ℤ)*(-(j:ℤ)-1)+n = i+(n:ℤ)*(-(j:ℤ)) by ring, ih] at hp
    change a.stop (i+(n:ℤ)*(-(j:ℤ)-1)) = a.stop i+(n:ℤ)*(-(j:ℤ)-1)
    calc
      _ = a.stop i+(n:ℤ)*(-(j:ℤ))-n := by omega
      _ = _ := by ring

private def induced {n : ℕ} (hn : 0 < n) (a : Presentation n) (r : Fin n) : Fin n :=
  residue hn (a.stop (row r))

private lemma induced_residue {n : ℕ} (hn : 0 < n) (a : Presentation n) (i : ℤ) :
    induced hn a (residue hn i) = residue hn (a.stop i) := by
  let k := (i-1)/(n:ℤ)
  calc
    _ = residue hn (a.stop (row (residue hn i)) + (n:ℤ)*k) :=
      (residue_add_mul hn _ _).symm
    _ = residue hn (a.stop (row (residue hn i) + (n:ℤ)*k)) := by rw [stop_add_mul]
    _ = _ := by rw [row_decompose]

private lemma stop_inj_of_induced {n : ℕ} (hn : 0 < n) (a : Presentation n)
    {T : Finset (Fin n)} (h : Set.InjOn (induced hn a) ↑T) {x y : ℤ}
    (hx : residue hn x ∈ T) (hy : residue hn y ∈ T) (he : a.stop x = a.stop y) :
    x = y := by
  have hr := h hx hy (by rw [induced_residue, induced_residue, he])
  have hx' := row_decompose hn x
  have hy' := row_decompose hn y
  have hv : a.stop (row (residue hn x)) + (n:ℤ)*((x-1)/(n:ℤ)) =
      a.stop (row (residue hn y)) + (n:ℤ)*((y-1)/(n:ℤ)) := by
    rw [← stop_add_mul, ← stop_add_mul, hx', hy', he]
  rw [hr] at hx' hv
  omega

private lemma jump_exists {f : ℤ → ℤ} (hf : Monotone f) {s t : ℤ}
    (hst : f s < f t) :
    ∃ j, s < j ∧ j ≤ t ∧ f (j-1) < f j ∧ f j = f t := by
  have hst' : s ≤ t := le_of_lt (lt_of_not_ge (fun h => hst.not_ge (hf h)))
  revert hst
  induction t, hst' using Int.leInduction with
  | base => exact fun h => (lt_irrefl _ h).elim
  | succ t ht ih =>
    intro hst
    by_cases h : f t < f (t+1)
    · exact ⟨t+1, by omega, le_rfl, by simpa using h, rfl⟩
    · have he := le_antisymm (hf (show t ≤ t+1 by omega)) (le_of_not_gt h)
      obtain ⟨j, h₁, h₂, h₃, h₄⟩ := ih (by rwa [← he] at hst)
      exact ⟨j, h₁, h₂.trans (by omega), h₃, h₄.trans he⟩

private def jumps {n : ℕ} (a : Presentation n) : Finset (Fin n) :=
  Finset.univ.filter fun r => a.stop (row r-1) < a.stop (row r)

private lemma mem_jumps {n : ℕ} (a : Presentation n) (r : Fin n) :
    r ∈ jumps a ↔ a.stop (row r-1) < a.stop (row r) := by
  simp [jumps]

private lemma width_at_jump {n : ℕ} {a : Presentation n} {i : ℤ}
    (h : a.stop (i-1) < a.stop i) :
    width a.stop i = (a.stop (a.stop i-1) - (a.stop i-1)).toNat := by
  unfold width upper lower
  rw [max_eq_left (by omega)]

private lemma width_sum_ge {K : Type} [Field K] {n l : ℕ} (a : Presentation n)
    (hl : ∀ t : ℤ, t+(l:ℤ) ≤ a.stop t) :
    (jumps a).card * l ≤ Module.finrank K (homSpace K a) := by
  rw [dimension]
  calc
    (jumps a).card * l = ∑ r ∈ jumps a, (l : ℕ) :=
      (Finset.sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ r ∈ jumps a, width a.stop (row r) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [width_at_jump ((mem_jumps a r).mp hr)]
      have := hl (a.stop (row r)-1)
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma induced_image_le_jumps {n : ℕ} (hn : 0 < n) (a : Presentation n) :
    (Finset.univ.image (induced hn a)).card ≤ (jumps a).card := by
  suffices hs : Finset.univ.image (induced hn a) ⊆ (jumps a).image (induced hn a) from
    (Finset.card_le_card hs).trans Finset.card_image_le
  intro r hr
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
  let i := row u
  have hp := a.periodic (i-n)
  have hlt : a.stop (i-n) < a.stop i := by
    rw [show i-(n:ℤ)+n = i by ring] at hp
    omega
  obtain ⟨j, _, _, hj, he⟩ := jump_exists a.mono hlt
  let v := residue hn j
  have hdec : row v + (n:ℤ)*((j-1)/(n:ℤ)) = j := row_decompose hn j
  have hj' : a.stop (row v-1) < a.stop (row v) := by
    rw [← hdec, show row v+(n:ℤ)*((j-1)/(n:ℤ))-1 =
      (row v-1)+(n:ℤ)*((j-1)/(n:ℤ)) by ring, stop_add_mul, stop_add_mul] at hj
    exact lt_of_add_lt_add_right hj
  refine Finset.mem_image.mpr ⟨v, (mem_jumps a v).mpr hj', ?_⟩
  rw [show v = residue hn j from rfl, induced_residue, he]
  rfl

private def images {n : ℕ} (g : Fin n → Fin n) : ℕ → Finset (Fin n)
  | 0 => Finset.univ
  | k+1 => (images g k).image g

private lemma images_nonempty {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n) (k : ℕ) :
    (images g k).Nonempty := by
  induction k with
  | zero => exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  | succ k ih => exact ih.image _

private lemma images_decreasing {n : ℕ} (g : Fin n → Fin n) (k : ℕ) :
    images g (k+1) ⊆ images g k := by
  induction k with
  | zero => exact Finset.subset_univ _
  | succ k ih => exact Finset.image_mono g ih

private lemma images_stable {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n) :
    ∃ k ≤ (images g 1).card, images g (k+1) = images g k := by
  by_contra! h
  let r := (images g 1).card
  have step (k : ℕ) (hk : k ≤ r) : (images g (k+1)).card < (images g k).card := by
    refine lt_of_not_ge fun hc => ?_
    exact h k hk (Finset.eq_of_subset_of_card_le (images_decreasing g k) hc)
  have bound (t : ℕ) (ht : t ≤ r) : (images g (1+t)).card + t ≤ r := by
    induction t with
    | zero => simp [r]
    | succ t ih =>
      have h₁ := ih (by omega)
      have h₂ := step (1+t) (by omega)
      change (images g (1+t+1)).card + (t+1) ≤ r
      omega
  have h₁ := bound r le_rfl
  have h₂ := (images_nonempty hn g (1+r)).card_pos
  omega

private lemma mem_images {n : ℕ} (hn : 0 < n) (a : Presentation n) (k : ℕ) (x : ℤ) :
    residue hn (a.stop^[k] x) ∈ images (induced hn a) k := by
  induction k with
  | zero => exact Finset.mem_univ _
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← induced_residue hn a]
    exact Finset.mem_image_of_mem _ ih

/-- After the images on residues stabilize, the stop map is injective on their lifts.
A strictly nonprojective interval with both endpoints there stays nonprojective. -/
private lemma globalDimLE_at_stable_image {n k d : ℕ} (hn : 0 < n) (a : Presentation n)
    (hs : images (induced hn a) (k+1) = images (induced hn a) k)
    (hd : globalDimLE a d) : globalDimLE a (2*k) := by
  let T := images (induced hn a) k
  have hT : T.image (induced hn a) = T := hs
  have hinj : Set.InjOn (induced hn a) ↑T := Finset.card_image_iff.mp (congrArg Finset.card hT)
  have hclosure {x : ℤ} (hx : residue hn x ∈ T) : residue hn (a.stop x) ∈ T := by
    rw [← induced_residue hn a x, ← hT]
    exact Finset.mem_image_of_mem _ hx
  rw [globalDimLE_iff]
  intro i
  let p := (a.stop^[k] i, a.stop^[k] (i+1))
  have he : (next a.stop)^[2*k] (i,i+1) = p := iterate_next_even _ _ _
  rw [he]
  by_contra hp
  have hv : valid a.stop p := he ▸ iterate_next_valid a.mono (2*k) (simple_valid a i)
  have survive (t : ℕ) :
      let q := (next a.stop)^[t] p
      residue hn q.1 ∈ T ∧ residue hn q.2 ∈ T ∧ q.1 < q.2 ∧ q.2 < a.stop q.1 := by
    induction t with
    | zero => exact ⟨mem_images hn a k i, mem_images hn a k (i+1), active_of_valid hv hp⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨h₂, hclosure h₁, h₄, lt_of_le_of_ne (a.mono h₃.le)
        (fun h => h₃.ne (stop_inj_of_induced hn a hinj h₁ h₂ h))⟩
  have hproj := (globalDimLE_iff a).mp (globalDimLE_mono a (show d ≤ d+2*k by omega) hd) i
  rw [Function.iterate_add_apply, he] at hproj
  exact not_projective_of_active (survive d).2.2 hproj

private lemma globalDimLE_cycle (K : Type) [Field K] {n : ℕ} (hn : 0 < n)
    (a : Presentation n) (hlen : ∀ i : ℤ, i+2 ≤ a.stop i)
    (hfin : ∃ d, globalDimLE a d) :
    globalDimLE a (Module.finrank K (homSpace K a)) := by
  obtain ⟨k, hk, hs⟩ := images_stable hn (induced hn a)
  obtain ⟨d, hd⟩ := hfin
  apply globalDimLE_mono a _ (globalDimLE_at_stable_image hn a hs hd)
  have hj : (images (induced hn a) 1).card ≤ (jumps a).card := induced_image_le_jumps hn a
  have hw := width_sum_ge (K := K) (l := 2) a (by simpa using hlen)
  omega

private def jumpsThrough {n : ℕ} (a : Presentation n) (i : ℤ) : Finset (Fin n) :=
  (jumps a).filter (fun r => row r ≤ i)

private lemma jumpsThrough_lt {n : ℕ} (hn : 0 < n) (a : Presentation n) {s t : ℤ}
    (hs : 0 ≤ s) (ht : t ≤ n) (hlt : a.stop s < a.stop t) :
    (jumpsThrough a s).card < (jumpsThrough a t).card := by
  obtain ⟨j, hsj, hjt, hj, _⟩ := jump_exists a.mono hlt
  let r := residue hn j
  have hr : row r = j := row_residue_of_bounds hn (by omega) (by omega)
  have hsub : jumpsThrough a s ⊆ jumpsThrough a t := by
    intro u hu
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu₁, by omega⟩
  apply lt_of_not_ge
  intro hcard
  have he := Finset.eq_of_subset_of_card_le hsub hcard
  have hrT : r ∈ jumpsThrough a t :=
    Finset.mem_filter.mpr ⟨(mem_jumps a r).mpr (by rwa [hr]), by rwa [hr]⟩
  have hrS := Finset.mem_filter.mp (he.symm ▸ hrT)
  omega

/-- A nonprojective step between successive cuts strictly increases the number
of jumps through the first endpoint. -/
private lemma projective_between_cuts {n : ℕ} (hn : 0 < n) (a : Presentation n)
    (hcut : a.stop 0 = 1) {i : ℤ} (hi : 1 ≤ i) (hi' : i ≤ n) :
    projective a.stop ((next a.stop)^[(jumps a).card] (i,i+1)) := by
  have hend : a.stop (n:ℤ) = (n:ℤ)+1 := by simpa [hcut, add_comm] using a.periodic 0
  have hactive (d : ℕ) :
      let p := (next a.stop)^[d] (i,i+1)
      ¬ projective a.stop p →
        1 ≤ p.1 ∧ p.2 ≤ n ∧ d+1 ≤ (jumpsThrough a p.1).card := by
    induction d with
    | zero =>
      change ¬ projective a.stop (i,i+1) → 1 ≤ i ∧ i+1 ≤ (n:ℤ) ∧
        0+1 ≤ (jumpsThrough a i).card
      intro hp
      have hv : i+1 < a.stop i := (active_of_valid (simple_valid a i) hp).2
      have ha := a.mono hi'
      rw [hend] at ha
      have hlt : a.stop 0 < a.stop i := by omega
      have hcard := jumpsThrough_lt hn a (s := 0) (t := i) le_rfl hi' hlt
      exact ⟨hi, by omega, by omega⟩
    | succ d ih =>
      let p := (next a.stop)^[d] (i,i+1)
      change ¬ projective a.stop ((next a.stop)^[d+1] (i,i+1)) → _
      rw [Function.iterate_succ_apply']
      change ¬ projective a.stop (next a.stop p) →
        1 ≤ p.2 ∧ a.stop p.1 ≤ n ∧ d+1+1 ≤ (jumpsThrough a p.2).card
      intro hp
      have hprev : ¬ projective a.stop p := fun hp' => hp (next_projective hp')
      have hdata : 1 ≤ p.1 ∧ p.2 ≤ (n:ℤ) ∧ d+1 ≤ (jumpsThrough a p.1).card := ih hprev
      obtain ⟨hu, hv, hcount⟩ := hdata
      have hvalid : valid a.stop p := iterate_next_valid a.mono d (simple_valid a i)
      have hvalid' : valid a.stop (next a.stop p) := ⟨hvalid.2, a.mono hvalid.1⟩
      have hlt := (active_of_valid hvalid' hp).2
      change a.stop p.1 < a.stop p.2 at hlt
      have hcard := jumpsThrough_lt hn a (show 0 ≤ p.1 by omega) hv hlt
      have hb := a.mono hv
      rw [hend] at hb
      exact ⟨hu.trans hvalid.1, by omega, by omega⟩
  by_contra hp
  have hc := (hactive (jumps a).card hp).2.2
  have hle : (jumpsThrough a (((next a.stop)^[(jumps a).card] (i,i+1)).1)).card ≤
      (jumps a).card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

private lemma next_iterate_relabel {n : ℕ} (a : Presentation n) (s : ℤ) (d : ℕ) (p : ℤ × ℤ) :
    (next a.stop)^[d] (p.1+s,p.2+s) =
      let q := (next (relabel a s).stop)^[d] p
      (q.1+s,q.2+s) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [next, relabel]

private lemma globalDimLE_line (K : Type) [Field K] {n : ℕ} (hn : 0 < n)
    (a : Presentation n) (s₀ : ℤ) (hs₀ : a.stop s₀ = s₀+1) :
    globalDimLE a (Module.finrank K (homSpace K a)) := by
  rw [globalDimLE_iff]
  intro i
  let k := (i-s₀-1)/(n:ℤ)
  let s := s₀+(n:ℤ)*k
  have hcoord : i-s = (i-s₀-1) % (n:ℤ) + 1 := by
    have := Int.mul_ediv_add_emod (i-s₀-1) (n:ℤ)
    dsimp [s, k]
    omega
  have h₁ : 1 ≤ i-s := by
    have := Int.emod_nonneg (i-s₀-1) (show (n:ℤ) ≠ 0 by omega)
    omega
  have h₂ : i-s ≤ n := by
    have := Int.emod_lt_of_pos (i-s₀-1) (show (0:ℤ) < n by omega)
    omega
  let b := relabel a s
  have hs : a.stop s = s+1 := by
    dsimp [s]
    rw [stop_add_mul, hs₀]
    ring
  have hb : b.stop 0 = 1 := by simp [b, relabel, hs]
  have hw : (jumps b).card ≤ Module.finrank K (homSpace K a) := by
    rw [← dim_relabel K a s]
    simpa [b] using width_sum_ge (K := K) (l := 1) b
      (fun t => by have := b.positive t; omega)
  let p := (i-s,i-s+1)
  have hp : projective b.stop ((next b.stop)^[(jumps b).card] p) :=
    projective_between_cuts hn b hb h₁ h₂
  have he := next_iterate_relabel a s (jumps b).card p
  have he' : (p.1+s,p.2+s) = (i,i+1) := by dsimp [p]; congr 1 <;> ring
  rw [he'] at he
  have hproj : projective a.stop ((next a.stop)^[(jumps b).card] (i,i+1)) := by
    rw [he]
    dsimp [projective] at hp ⊢
    rcases hp with h | h
    · exact Or.inl (congrArg (· + s) h)
    · apply Or.inr
      rw [h]
      simp [b, relabel]
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hw
  rw [hl, add_comm, Function.iterate_add_apply]
  exact iterate_next_projective l hproj

end NakayamaCount

private theorem globalDimensionBound : globalDimensionQuestion := by
  intro K _ n hn a hfin
  by_cases h : ∃ s : ℤ, a.stop s = s+1
  · obtain ⟨s, hs⟩ := h
    exact NakayamaCount.globalDimLE_line K hn a s hs
  · apply NakayamaCount.globalDimLE_cycle K hn a _ hfin
    intro i
    have hp := a.positive i
    have hne : a.stop i ≠ i+1 := fun he => h ⟨i, he⟩
    omega

theorem OMA.solution : type_of% @OMA.S_mo_351323.main :=
  ⟨globalDimensionBound, sharpMaximum⟩
