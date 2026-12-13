import OMAStatements.S_mo_375294
import Mathlib
open MvPolynomial OMA.S_mo_375294
namespace Jet
noncomputable section
variable {k : Type*} [Field k] {r : ℕ}
abbrev I (r : ℕ) := Fin (r+1)
abbrev P (k : Type*) [Field k] (r : ℕ) := MvPolynomial (I r) k

def L (w : I r → k) : P k r := ∑ i, C (w i) * X i

lemma lh (w : I r → k) : (L w).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

lemma leval (p w : I r → k) : eval p (L w) = ∑ i, p i * w i := by
  simp [L, mul_comm]

lemma ld (p w : I r → k) (i : I r) : eval p (pderiv i (L w)) = w i := by
  simp [L, pderiv_X, Pi.single_apply]

lemma eu (p : I r → k) {d : ℕ} {f : P k r} (hf : f.IsHomogeneous d) :
    ∑ i, p i * eval p (pderiv i f) = (d : k) * eval p f := by
  simpa [nsmul_eq_mul] using congrArg (eval p) hf.sum_X_mul_pderiv

lemma fit (p v : I r → k) {d : ℕ} {H : P k r} (hh : H.IsHomogeneous d)
    (hu : eval p H ≠ 0) (hd : (↑(d+1) : k) ≠ 0) :
    ∃ w, ∀ i, eval p (pderiv i (H * L w)) = v i := by
  let a := (∑ i, p i * v i) / ((↑(d+1) : k) * eval p H)
  let w := fun i => (v i - a * eval p (pderiv i H)) / eval p H
  have ha : a * ((↑(d+1) : k) * eval p H) = ∑ i, p i * v i :=
    div_mul_cancel₀ _ (mul_ne_zero hd hu)
  have hw : eval p (L w) = a := by
    rw [leval]
    simp only [w, ← mul_div_assoc, mul_sub, mul_left_comm (p _) a,
      ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, eu p hh, ← ha]
    rw [div_eq_iff hu]
    push_cast
    ring
  refine ⟨w, fun i => ?_⟩
  rw [pderiv_mul, map_add, map_mul, map_mul, hw, ld]
  dsimp [w]
  field_simp
  ring

variable (M N : Matrix (I r) (I r) k) (p : I r → k)

lemma acteval (f : P k r) : eval p (linAct M f) = eval (M.mulVec p) f := by
  unfold linAct
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul, hf, aeval_X]; simp [Matrix.mulVec, dotProduct]

lemma actcomp (f : P k r) : linAct M (linAct N f) = linAct (N * M) f := by
  unfold linAct
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    simp only [map_mul, hf, aeval_X, map_sum, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

lemma chain (f : P k r) (i : I r) :
    eval p (pderiv i (linAct M f)) =
      ∑ j, eval (M.mulVec p) (pderiv j f) * M j i := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linAct]
  | add f g hf hg =>
    unfold linAct at *
    simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f t hf =>
    have e : linAct M (f * X t) = linAct M f * L (M t) := by
      simp [linAct,L]
    have b : eval p (L (M t)) = M.mulVec p t := by simp [L, Matrix.mulVec, dotProduct]
    rw [e, pderiv_mul, map_add, map_mul, map_mul, hf, b, ld, acteval]
    simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X, Pi.single_apply,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    simp [mul_right_comm _ (M _ i)]

abbrev B (r n : ℕ) := {ab : I r × I r // n ≤ ab.1.val ∧ ab.1 ≤ ab.2}

lemma seq {m : ℕ} {a b : Fin m} {i : Fin a.val} {j : Fin b.val}
    (h : a.val = b.val) (g : i.val = j.val) :
    (⟨a,i⟩ : Σ x : Fin m, Fin x.val) = ⟨b,j⟩ := by
  obtain rfl := Fin.ext h
  obtain rfl := Fin.ext g
  rfl

lemma count (r n : ℕ) :
    Fintype.card (B r n) = Nat.choose (r+2-n) 2 := by
  let e : B r n ≃ Σ i : Fin (r+2-n), Fin i.val :=
    { toFun := fun ⟨⟨a,b⟩,h⟩ => ⟨⟨b.val+1-n, by omega⟩, ⟨a.val-n, by have hab : a.val ≤ b.val := h.2; have hn : n ≤ a.val := h.1; dsimp; omega⟩⟩
      invFun := fun ⟨i,j⟩ => ⟨(⟨j.val+n, by omega⟩, ⟨i.val+n-1, by omega⟩), by simp; omega⟩
      left_inv := by
        rintro ⟨⟨a,b⟩,h⟩
        have hab : a.val ≤ b.val := h.2
        have hn : n ≤ a.val := h.1
        apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      right_inv := by
        rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
        change j < i at hj
        apply seq <;> dsimp <;> omega }
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.choose_two_right, ← Finset.sum_range_id]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun x => x) _

lemma arith (r n : ℕ) (h : n ≤ r) :
    Nat.choose (r+2-n) 2 + n*(r+1) = Nat.choose (r+2) 2 + Nat.choose n 2 := by
  apply Nat.cast_injective (R := ℚ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two, Nat.cast_sub (show n ≤ r+2 by omega)]
  push_cast
  ring

variable {n : ℕ}
def deg (x : B r n) : I r →₀ ℕ :=
  Finsupp.single x.val.1 1 + Finsupp.single x.val.2 1

lemma inj : Function.Injective (deg (r := r) (n := n)) := by
  rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩ h
  change Finsupp.single a 1 + Finsupp.single b 1 =
    (Finsupp.single c 1 + Finsupp.single d 1 : I r →₀ ℕ) at h
  change n ≤ a.val ∧ a ≤ b at ha
  change n ≤ c.val ∧ c ≤ d at hc
  have ac : a = c := by
    rcases lt_trichotomy a c with h'|h'|h'
    · have t := DFunLike.congr_fun h a
      simp [Finsupp.single_apply, h'.ne', (h'.trans_le hc.2).ne'] at t
    · exact h'
    · have t := DFunLike.congr_fun h c
      simp [Finsupp.single_apply, h'.ne', (h'.trans_le ha.2).ne'] at t
      omega
  subst c
  have t := DFunLike.congr_fun (add_left_cancel h) b
  by_cases e : b = d
  · subst d; rfl
  · simp [Ne.symm e] at t

def Q (k : Type*) [Field k] (x : B r n) : P k r := X x.val.1 * X x.val.2

lemma qh (x : B r n) : (Q k x).IsHomogeneous 2 :=
  (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)

lemma indep (c : B r n → k) (h : ∑ x, C (c x) * Q k x = 0) (x : B r n) : c x = 0 := by
  have e (y : B r n) : Q k y = monomial (deg y) 1 := by
    rw [deg, monomial_add_single, pow_one]; rfl
  have t := congrArg (coeff (deg x)) h
  simpa only [coeff_sum, e, C_mul_monomial, mul_one, coeff_monomial,
    inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true, coeff_zero] using t

lemma quart (h : n < Nat.choose (r+2) 2) (u : Fin n → I r → k) :
    ∃ f ∈ homogeneousSubmodule (I r) k 4, f ≠ 0 ∧
      ∀ j, eval (u j) f = 0 ∧ ∀ i, eval (u j) (pderiv i f) = 0 := by
  let v : B r 0 → Fin n → k := fun x j => eval (u j) (Q k x)
  have hn : ¬ LinearIndependent k v := by
    intro hi
    have t := hi.fintype_card_le_finrank
    rw [count, Nat.sub_zero, Module.finrank_pi, Fintype.card_fin] at t
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨c,hc,x,hx⟩ := hn
  let f := ∑ y, C (c y) * Q k y
  have hf : f.IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun y _ => (isHomogeneous_C _ _).mul (qh y)
  have nz : f ≠ 0 := fun e => hx (indep c e x)
  refine ⟨f*f, hf.mul hf, mul_ne_zero nz nz, fun j => ?_⟩
  have z : eval (u j) f = 0 := by
    simpa [f, Finset.sum_apply, v] using congrFun hc j
  simp [z]

lemma sep (hp : p ≠ 0) (q : I r → k) (hq : ∀ c : k, q ≠ c • p) :
    ∃ f : P k r, f.IsHomogeneous 1 ∧ eval p f ≠ 0 ∧ eval q f = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
  have : ∃ j, q j * p i ≠ q i * p j := by
    by_contra! h
    apply hq (q i / p i)
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
    exact (eq_div_iff hi).mpr (h j)
  obtain ⟨j,hj⟩ := this
  refine ⟨C (q j) * X i - C (q i) * X j, ?_, by simpa using sub_ne_zero.mpr hj,
    by simp [mul_comm]⟩
  exact ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).sub
    ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _))

variable {G : Type*} [Group G] [Fintype G]
  (ρ : G →* Matrix.GeneralLinearGroup (I r) k)

lemma orbit (hp : p ≠ 0)
    (free : ∀ g : G, g ≠ 1 → ∀ c : k, (ρ g).val.mulVec p ≠ c • p)
    {d : ℕ} (bound : 2 * Fintype.card G - 1 ≤ d) (hd : (d : k) ≠ 0)
    (v : I r → k) :
    ∃ f ∈ homogeneousSubmodule (I r) k d,
      (∀ g, linAct (ρ g).val f = f) ∧ ∀ i, eval p (pderiv i f) = v i := by
  classical
  let s := Finset.univ.erase (1 : G)
  have ex (g : G) : ∃ f : P k r, f.IsHomogeneous 1 ∧ eval p f ≠ 0 ∧
      (g ≠ 1 → eval ((ρ g).val.mulVec p) f = 0) := by
    by_cases h : g = 1
    · obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
      exact ⟨X i, isHomogeneous_X _ _, by simpa, by simp [h]⟩
    · obtain ⟨f,a,b,c⟩ := sep p hp _ (free g h)
      exact ⟨f,a,b,fun _ => c⟩
  choose F a b c using ex
  let T := ∏ g ∈ s, F g
  have ht : T.IsHomogeneous s.card := by
    simpa using IsHomogeneous.prod s F (fun _ => 1) (fun g _ => a g)
  have nt : eval p T ≠ 0 := by
    dsimp [T]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => b g
  let m := d - (s.card * 2 + 1)
  have de : d = s.card * 2 + 1 * m + 1 := by
    have sc : s.card = Fintype.card G - 1 := by simp [s]
    have := Fintype.card_pos (α := G)
    dsimp [m]
    omega
  let H := T^2 * F 1 ^ m
  have hh : H.IsHomogeneous (s.card * 2 + 1 * m) := (ht.pow 2).mul ((a 1).pow m)
  have nh : eval p H ≠ 0 := by
    simp only [H,map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ nt) (pow_ne_zero _ (b 1))
  obtain ⟨w,hw⟩ := fit p v hh nh (by rw [← de]; exact hd)
  let f := H * L w
  have hf : f.IsHomogeneous d := de.symm ▸ hh.mul (lh w)
  let A := fun g => linAct (ρ g).val f
  refine ⟨∑ g, A g, IsHomogeneous.sum _ _ _ ?_, ?_, ?_⟩
  · intro g _
    have t := hf.aeval (fun i => L ((ρ g).val i)) (fun _ => lh _)
    rw [one_mul] at t
    exact t
  · intro g
    unfold linAct
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.mulRight g)
    intro x
    change linAct _ (linAct _ f) = linAct (ρ (x*g)).val f
    rw [actcomp, map_mul, Units.val_mul]
  · intro i
    rw [map_sum, map_sum, Finset.sum_eq_single (1 : G)]
    · have e : A 1 = f := by
        simp [A,linAct,Matrix.one_apply]
      rw [e]
      exact hw i
    · intro g _ hg
      have z : eval ((ρ g).val.mulVec p) T = 0 := by
        dsimp [T]
        rw [map_prod]
        exact Finset.prod_eq_zero (show g ∈ s by simp [s,hg]) (c g hg)
      dsimp [A]
      rw [chain]
      simp [f,H,sq,z]
    · simp

lemma fixed (h : (2 : k) ≠ 0) (f : P k 2)
    (e : linAct (Matrix.of ![![(1 : k),0,0], ![0,-1,0], ![0,0,-1]]) f = f) :
    eval ![(1 : k),0,0] (pderiv 1 f) = 0 ∧ eval ![(1 : k),0,0] (pderiv 2 f) = 0 := by
  let D := Matrix.of ![![(1 : k),0,0], ![0,-1,0], ![0,0,-1]]
  let u := ![(1 : k),0,0]
  have du : D.mulVec u = u := by
    funext i
    fin_cases i <;> simp [D,u,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have t (i : Fin 3) := chain D u f i
  change linAct D f = f at e
  simp only [e,du] at t
  have aux (x : k) (hx : x = -x) : x = 0 :=
    (mul_eq_zero.mp (show 2*x = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hx)).resolve_left h
  constructor
  · apply aux
    simpa [D,I,Fin.sum_univ_succ] using t 1
  · apply aux
    simpa [D,I,Fin.sum_univ_succ] using t 2

end
end Jet
open Jet

theorem OMA.solution : type_of% @OMA.S_mo_375294.main := by
  refine ⟨?_, ⟨?_, ?_, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro k _ r d p h hd hp
    constructor
    · intro v
      obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
      cases d with
      | zero => omega
      | succ d =>
        have hh : IsHomogeneous ((X i : P k r)^d) d := by
          simpa using (isHomogeneous_X k i).pow d
        obtain ⟨w,hw⟩ := fit p v hh (by simpa using pow_ne_zero d hi) hd
        exact ⟨_, hh.mul (lh w), hw⟩
    · intro f hf hz
      have t := eu p (show f.IsHomogeneous d from hf)
      simp only [hz,mul_zero,Finset.sum_const_zero] at t
      exact (mul_eq_zero.mp t.symm).resolve_left hd
  · intro k _ r n hn hr
    refine ⟨Q k, qh, ?_, indep, count r n, arith r n hr, Nat.choose_pos hn⟩
    intro x j
    let a : Fin (r+1) := ⟨j.val, by omega⟩
    have h₁ : a ≠ x.val.1 := Fin.ne_of_val_ne (Nat.ne_of_lt (j.isLt.trans_le x.property.1))
    have h₂ : a ≠ x.val.2 := ne_of_lt (lt_of_lt_of_le
      (show a < x.val.1 from j.isLt.trans_le x.property.1) x.property.2)
    simp [Q, Pi.single_apply, show (⟨j.val, by omega⟩ : Fin (r+1)) = a from rfl,
      Ne.symm h₁, Ne.symm h₂, apply_ite (eval (Pi.single a (1 : k)))]
  · intro k _ r n h p
    exact quart h p
  · intro k _ G _ _ r d ρ p hp free bound hd
    refine ⟨orbit p ρ hp free bound hd, ?_⟩
    intro f inv hz g i
    have t := chain (ρ g⁻¹).val ((ρ g).val.mulVec p) f i
    rw [inv, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel,
      map_one, Units.val_one, Matrix.one_mulVec] at t
    simpa [hz] using t
  · intro k _ h f e
    exact fixed h f e
