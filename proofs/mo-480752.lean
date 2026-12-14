import OMAStatements.S_mo_480752
import Mathlib

open OMA.S_mo_480752
namespace FusionProof

lemma fs {r : ℕ} (f : Fin r → ℕ) : finSum f = ∑ i, f i := by
  have aux (n : ℕ) (h : n ≤ r) :
      finSumAux f n h = ∑ i : Fin n, f ⟨i.val, by omega⟩ := by
    induction n with
    | zero => simp [finSumAux]
    | succ n ih =>
      rw [finSumAux, Fin.sum_univ_castSucc, ih]
      rfl
  exact aux r le_rfl

lemma obstruction (F : FusionRing) (A : Fin F.rank) (h : AdjointProp F A) :
    ¬ Invertible F A ∧ finSum (fun k => F.N A A k) ≥ 2 ∧
    ∀ (G : GradingGroup) (g : FusionGrading F G), g.deg A = G.one := by
  obtain ⟨ne, d, p⟩ := h
  refine ⟨fun hi => ?_, ?_, fun G g => ?_⟩
  · have e := hi A
    rw [d, if_neg ne] at e
    omega
  · have u : F.N A A F.unit = 1 := by
      rw [F.frobenius_left, d, F.unit_mul_right, if_pos rfl]
    rw [fs]
    have b := Finset.sum_le_sum_of_subset (f := F.N A A)
      (Finset.subset_univ ({A, F.unit} : Finset (Fin F.rank)))
    rw [Finset.sum_pair ne, u] at b
    omega
  · have e := congrArg (G.mul (G.inv (g.deg A))) (g.deg_mul A A A p)
    rwa [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at e

def low (a b c d : ℕ) := max (max (a-b) (b-a)) (max (c-d) (d-c))

def termN (k a b c d x : ℕ) : ℕ :=
  if low a b c d ≤ x ∧ x ≤ a+b ∧ x ≤ c+d ∧
    a+b+x ≤ 2*k ∧ c+d+x ≤ 2*k ∧
    (a+b+x)%2 = 0 ∧ (c+d+x)%2 = 0 then 1 else 0

lemma shift (k L : ℕ) (f : ℕ → ℕ) (hz : ∀ i, i < L → f i = 0)
    (ht : ∀ i, k < i → f i = 0) :
    (∑ i : Fin (k+1), f i.val) = ∑ i ∈ Finset.range (k+1), f (L+i) := by
  rw [Fin.sum_univ_eq_sum_range]
  have e := Finset.sum_range_add f L (k+1)
  rw [Finset.sum_eq_zero (s := Finset.range L) (fun i hi => hz i (Finset.mem_range.mp hi)),
    zero_add] at e
  rw [← e]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  exact ht i (by simp at hi; omega)

lemma parity (a b c d t : ℕ) :
    ((a+b+(low a b c d+t))%2 = 0 ∧ (c+d+(low a b c d+t))%2 = 0) ↔
    ((a+b+c+d)%2 = 0 ∧ t%2 = 0) := by
  unfold low
  omega

set_option maxHeartbeats 2000000 in
lemma bounds (k a b c d t : ℕ) :
    (low a b c d+t ≤ a+b ∧ low a b c d+t ≤ c+d ∧
    a+b+(low a b c d+t) ≤ 2*k ∧ c+d+(low a b c d+t) ≤ 2*k) ↔
    (low a d b c+t ≤ a+d ∧ low a d b c+t ≤ b+c ∧
    a+d+(low a d b c+t) ≤ 2*k ∧ b+c+(low a d b c+t) ≤ 2*k) := by
  have mr (x y z : ℕ) : max x y + z = max (x+z) (y+z) := by omega
  have ml (x y z : ℕ) : x + max y z = max (x+y) (x+z) := by omega
  simp only [low, mr, ml, max_le_iff]
  omega

lemma sumterm (k a b c d : ℕ) :
    (∑ i : Fin (k+1), termN k a b c d i.val) =
    ∑ i ∈ Finset.range (k+1), termN k a b c d (low a b c d+i) := by
  apply shift
  · intro i hi
    simp [termN, hi.not_ge]
  · intro i hi
    unfold termN
    split <;> omega

lemma mulTerm (k : ℕ) (a b c d x : Fin (k+1)) :
    su2N k a b x * su2N k x c d = termN k a b c d x := by
  simp only [su2N, termN, low, max_le_iff]
  split_ifs <;> omega

def su (k : ℕ) : FusionRing where
  rank := k+1
  unit := 0
  dual := id
  N := su2N k
  dual_dual _ := rfl
  dual_unit := rfl
  unit_mul_left := by
    intro j l
    unfold su2N
    apply if_congr _ rfl rfl
    simp only [Fin.val_zero]
    omega
  unit_mul_right := by
    intro j l
    unfold su2N
    apply if_congr _ rfl rfl
    simp only [Fin.val_zero]
    omega
  assoc := by
    intro a b c d
    rw [fs, fs]
    have e (x : Fin (k+1)) : su2N k a x d * su2N k b c x = termN k a d b c x := by
      rw [← mulTerm]
      congr 1 <;> unfold su2N <;> split_ifs <;> omega
    simp_rw [e, mulTerm]
    rw [sumterm, sumterm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [termN, Nat.le_add_right, true_and, parity]
    have h := bounds k a b c d t
    rw [show a.val+d.val+b.val+c.val = a.val+b.val+c.val+d.val by omega]
    simp only [← and_assoc] at h ⊢
    simp only [h]
  frobenius_left := by
    intro a b c
    simp only [id, su2N]
    split_ifs <;> omega
  frobenius_right := by
    intro a b c
    simp only [id, su2N]
    split_ifs <;> omega

section
variable {n : ℕ} [NeZero n]

lemma cyc (i j k : Fin n) : cyclicN n i j k = if i+j = k then 1 else 0 := by
  simp only [cyclicN, ← Fin.val_inj, Fin.val_add]

lemma cd (i : Fin n) : cyclicDual n i = -i := by
  ext
  simp [cyclicDual, Fin.val_neg]
  split
  · subst_vars; simp
  · have z : (0 : Fin n).val = 0 := rfl
    exact Nat.mod_eq_of_lt (by omega)

lemma swapSum (a b d : Fin n) :
    (∑ x : Fin n, if a+x = d then if b = x then 1 else 0 else 0) =
      (if a+b = d then (1 : ℕ) else 0) := by
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ h
    simp [Ne.symm h]
  · simp

def cyclic (n : ℕ) [NeZero n] : FusionRing where
  rank := n
  unit := 0
  dual := fun i => -i
  N := cyclicN n
  dual_dual := neg_neg
  dual_unit := neg_zero
  unit_mul_left := by simp [cyc]
  unit_mul_right := by simp [cyc]
  assoc := by
    intro i j k l
    simp only [fs, cyc, ite_mul, zero_mul, one_mul] <;> simp [add_assoc]
    rw [swapSum]
  frobenius_left := by
    intro i j k
    simp only [cyc, neg_add_eq_iff_eq_add, eq_comm (a := k)]
  frobenius_right := by
    intro i j k
    simp only [cyc, ← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm (a := k)]

open Fin in
lemma t1 (i j k : Fin n) :
    tyN n i.castSucc j.castSucc k.castSucc = if i+j = k then 1 else 0 := by
  simp [tyN, ← Fin.val_inj, Fin.val_add]

lemma ty1 (a b : Fin n) : tyN n a.castSucc b.castSucc (Fin.last n) = 0 := by
  simp [tyN, a.isLt, b.isLt]

lemma ty2 (a c : Fin n) : tyN n a.castSucc (Fin.last n) c.castSucc = 0 := by
  simp [tyN, a.isLt, c.isLt, c.isLt.ne]

lemma ty3 (a : Fin n) : tyN n a.castSucc (Fin.last n) (Fin.last n) = 1 := by
  simp [tyN, a.isLt]

lemma ty4 (b c : Fin n) : tyN n (Fin.last n) b.castSucc c.castSucc = 0 := by
  simp [tyN, b.isLt, c.isLt, c.isLt.ne]

lemma ty5 (b : Fin n) : tyN n (Fin.last n) b.castSucc (Fin.last n) = 1 := by
  simp [tyN, b.isLt]

lemma ty6 (c : Fin n) : tyN n (Fin.last n) (Fin.last n) c.castSucc = 1 := by
  simp [tyN, c.isLt, c.isLt.ne]

lemma ty7 : tyN n (Fin.last n) (Fin.last n) (Fin.last n) = 0 := by
  simp [tyN]

lemma td (a : Fin n) : tyDual n a.castSucc = (-a).castSucc := by
  ext
  simp [tyDual, a.isLt, Fin.val_neg]
  split
  · subst_vars; simp
  · have z : (0 : Fin n).val = 0 := rfl
    exact Nat.mod_eq_of_lt (by omega)

lemma tl : tyDual n (Fin.last n) = Fin.last n := by simp [tyDual]; rfl

def ty (n : ℕ) [NeZero n] : FusionRing where
  rank := n+1
  unit := (0 : Fin n).castSucc
  dual := tyDual n
  N := tyN n
  dual_dual := by
    intro i
    cases i using Fin.lastCases <;> simp [td, tl]
  dual_unit := by rw [td, neg_zero]
  unit_mul_left := by
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
      simp only [t1, ty1, ty2, ty3] <;> simp [eq_comm]
  unit_mul_right := by
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
      simp only [t1, ty1, ty4, ty5] <;> simp [eq_comm]
  assoc := by
    intro a b c d
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
      cases c using Fin.lastCases <;> cases d using Fin.lastCases <;>
      simp only [fs, Fin.sum_univ_castSucc, t1, ty1, ty2, ty3, ty4, ty5, ty6, ty7,
        ite_mul, zero_mul, one_mul] <;> simp [add_assoc]
    · rename_i a b
      simp [← eq_sub_iff_add_eq]
      apply Finset.card_eq_one.mpr
      exact ⟨b-a, by ext; simp⟩
    · rename_i a b
      have e (x : Fin n) : a+x = b ↔ x = b-a := by rw [add_comm, eq_sub_iff_add_eq]
      simp [e]
      symm
      apply Finset.card_eq_one.mpr
      exact ⟨b-a, by ext; simp⟩
    · rw [swapSum]
  frobenius_left := by
    intro a b c
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
      cases c using Fin.lastCases <;>
      simp [td, tl, t1, ty1, ty2, ty3, ty4, ty5, ty6, ty7, neg_add_eq_iff_eq_add] <;> simp [eq_comm]
  frobenius_right := by
    intro a b c
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
      cases c using Fin.lastCases <;>
      simp [td, tl, t1, ty1, ty2, ty3, ty4, ty5, ty6, ty7, ← sub_eq_add_neg, sub_eq_iff_eq_add] <;> simp [eq_comm]
end

def rep : FusionRing where
  rank := 3
  unit := 0
  dual := id
  N := repS3N
  dual_dual _ := rfl
  dual_unit := rfl
  unit_mul_left := by decide
  unit_mul_right := by decide
  assoc := by decide
  frobenius_left := by decide
  frobenius_right := by decide

def two (m : ℕ) : FusionRing where
  rank := 2
  unit := 0
  dual := id
  N := rank2N m
  dual_dual _ := rfl
  dual_unit := rfl
  unit_mul_left := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  unit_mul_right := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  assoc := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [fs, Fin.sum_univ_two, rank2N]
  frobenius_left := by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  frobenius_right := by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

lemma classify (k : ℕ) (j : Fin (k+1)) :
    AdjointProp (su k) j ↔ j.val > 0 ∧ j.val % 2 = 0 ∧ 3*j.val ≤ 2*k := by
  change (j ≠ 0 ∧ j = j ∧ su2N k j j j ≥ 1) ↔ _
  have z : (0 : Fin (k+1)).val = 0 := rfl
  unfold su2N
  split <;> omega

lemma noIso (F : FusionRing) (r : F.rank ≤ 3) (A : Fin F.rank) (p : AdjointProp F A)
    (k : ℕ) (V : FusionRing) (hv : IsSU2Verlinde k V) (e : FusionRingIso F V) : False := by
  have eq := Fintype.card_congr (⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩ :
    Fin F.rank ≃ Fin V.rank)
  rw [Fintype.card_fin, Fintype.card_fin] at eq
  have ne : e.toFun A ≠ V.unit := by
    rw [← e.map_unit]
    exact Function.LeftInverse.injective e.left_inv |>.ne p.1
  have pos := p.2.2
  rw [← e.map_N] at pos
  generalize e.toFun A = j at ne pos
  obtain ⟨n,u,d,N,dd,du,ul,ur,asoc,fl,fr⟩ := V
  obtain ⟨hr, hu, _, hN⟩ := hv
  change n = k+1 at hr
  subst n
  change u = 0 at hu
  change j ≠ u at ne
  change N j j j ≥ 1 at pos
  change F.rank = k+1 at eq
  have h : N j j j = su2N k j j j := hN j j j
  rw [h] at pos
  unfold su2N at pos
  have nz : j.val ≠ 0 := fun h => ne ((Fin.ext h : j = 0).trans hu.symm)
  split at pos <;> omega

lemma strong (k : ℕ) (hk : k ≥ 3) :
    StrongAdjointProp (su k) ⟨2, by change 2 < k+1; omega⟩ ∧
    ∀ A, StrongAdjointProp (su k) A → A = ⟨2, by change 2 < k+1; omega⟩ := by
  refine ⟨⟨(classify k _).2 (by simp; omega), ?_⟩, ?_⟩
  · intro X h
    change Fin (k+1) at X
    have mid : 0 < X.val ∧ X.val < k := by
      by_contra hn
      apply h
      intro i
      change Fin (k+1) at i
      change su2N k X X i = if i = 0 then 1 else 0
      simp only [su2N, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> omega
    change su2N k ⟨2, by omega⟩ X X ≥ 1
    simp only [su2N]
    split <;> omega
  · intro A h
    change Fin (k+1) at A
    have p := (classify k A).1 h.1
    have q := h.2 (⟨1, by change 1 < k+1; omega⟩) (by
      intro hi
      have e := hi ⟨2, by change 2 < k+1; omega⟩
      change su2N k ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ =
        if (⟨2, by omega⟩ : Fin (k+1)) = 0 then 1 else 0 at e
      simp [su2N, Fin.ext_iff, show 4 ≤ 2*k by omega] at e)
    change su2N k A ⟨1, by omega⟩ ⟨1, by omega⟩ ≥ 1 at q
    simp only [su2N] at q
    apply Fin.ext
    change A.val = 2
    split at q <;> omega

end FusionProof
open FusionProof

theorem OMA.solution : type_of% @OMA.S_mo_480752.main := by
  have pointed (F : FusionRing) (p : Pointed F) (A : Fin F.rank) (h : AdjointProp F A) :
      False := (obstruction F A h).1 (p A)
  refine ⟨obstruction, pointed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    letI : NeZero n := ⟨by omega⟩
    have p : Pointed (cyclic n) := by
      intro i j
      change Fin n at i j
      change cyclicN n i (-i) j = if j = 0 then 1 else 0
      simp [cyc, eq_comm]
    exact ⟨cyclic n, ⟨rfl, rfl, fun i => (cd i).symm, fun _ _ _ => rfl⟩, p, pointed _ p⟩
  · intro n hn
    letI : NeZero n := ⟨by omega⟩
    refine ⟨ty n, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
    intro A h
    change Fin (n+1) at A
    have p : tyN n A A A ≥ 1 := h.2.2
    have ne : A ≠ (0 : Fin n).castSucc := h.1
    cases A using Fin.lastCases with
    | last => simp [ty7] at p
    | cast i =>
      rw [t1] at p
      split at p
      · rename_i e
        exact ne (congrArg Fin.castSucc (add_right_cancel (e.trans (zero_add i).symm)))
      · omega
  · intro k _
    refine ⟨su k, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ j => classify k j,
      ?_, fun hk _ => strong k hk⟩
    intro hk A h
    change Fin (k+1) at A
    have := (classify k A).1 h
    omega
  · intro k hk
    refine ⟨su k, rfl, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩,
      (classify k _).2 ?_, (classify k _).2 ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro e
      have : 4 = (2 : ℕ) := congrArg Fin.val e
      omega
  · have p : StrongAdjointProp rep ⟨2, by decide⟩ := by
      unfold StrongAdjointProp AdjointProp OMA.S_mo_480752.Invertible
      decide
    exact ⟨rep, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩,
      ⟨_, p⟩, noIso _ le_rfl _ p.1⟩
  · intro m hm
    have p : StrongAdjointProp (two m) ⟨1, by change 1 < 2; decide⟩ := by
      refine ⟨⟨by exact fun h => Nat.one_ne_zero (congrArg Fin.val h), rfl, hm⟩, ?_⟩
      intro X h
      change Fin 2 at X
      fin_cases X
      · exfalso
        apply h
        intro j
        change Fin 2 at j
        fin_cases j <;> rfl
      · exact hm
    exact ⟨two m, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩,
      ⟨_, p⟩, noIso _ (by change 2 ≤ 3; decide) _ p.1⟩
