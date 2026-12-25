import OMAStatements.S_mo_99352

open OMA.S_mo_99352
open scoped BigOperators

namespace OMA.P_mo_99352

open MvPolynomial

variable {K : Type} [Field K] (v : AdditiveValuation K)

lemma finiteVal {x : K} (hx : x ≠ 0) : ((v.val x).untop₀ : WithTop ℤ) = v.val x :=
  WithTop.coe_untop₀_of_ne_top ((v.val_eq_top_iff x).not.mpr hx)

lemma oneVal : v.val 1 = 0 := by
  have h := v.val_mul 1 1
  rw [mul_one, ← finiteVal v one_ne_zero, ← WithTop.coe_add, WithTop.coe_inj] at h
  rw [← finiteVal v one_ne_zero]
  have hz : (v.val 1).untop₀ = 0 := by omega
  rw [hz]
  rfl

lemma negVal (x : K) : v.val (-x) = v.val x := by
  have h := v.val_mul (-1) (-1)
  rw [neg_mul_neg, one_mul, oneVal, ← finiteVal v (neg_ne_zero.mpr one_ne_zero),
    ← WithTop.coe_add] at h
  change ((0 : ℤ) : WithTop ℤ) = _ at h
  rw [WithTop.coe_inj] at h
  have hz : (v.val (-1)).untop₀ = 0 := by omega
  rw [← neg_one_mul, v.val_mul, ← finiteVal v (neg_ne_zero.mpr one_ne_zero), hz]
  exact zero_add _

lemma powVal (x : K) (w : ℤ) (h : v.val x = w) (m : ℕ) :
    v.val (x ^ m) = ((m : ℤ) * w : ℤ) := by
  induction m with
  | zero => simpa using oneVal v
  | succ m ih => rw [pow_succ, v.val_mul, ih, h, Nat.cast_succ, add_mul, one_mul, WithTop.coe_add]

lemma prodVal {ι : Type*} (s : Finset ι) (x : ι → K) (w : ι → ℤ)
    (h : ∀ i, v.val (x i) = w i) :
    v.val (∏ i ∈ s, x i) = ((∑ i ∈ s, w i : ℤ) : WithTop ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using oneVal v
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, v.val_mul, h, ih, WithTop.coe_add]

lemma sumBound {ι : Type*} (s : Finset ι) (x : ι → K) (q : WithTop ℤ)
    (hq : q < ⊤) (h : ∀ i ∈ s, q < v.val (x i)) : q < v.val (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [v.val_zero] using hq
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (lt_min (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).trans_le (v.val_add _ _)

lemma interIncl {n : ℕ} (V W : Set (Fin n → K)) :
    tropicalize v (V ∩ W) ⊆ tropicalize v V ∩ tropicalize v W := by
  rintro w ⟨x, ⟨hx, hy⟩, h⟩
  exact ⟨⟨x, hx, h⟩, ⟨x, hy, h⟩⟩

lemma hypIncl {n : ℕ} (f : MvPolynomial (Fin n) K) :
    tropicalize v (torusZeroSet f) ⊆ tropHyp v f := by
  classical
  rintro w ⟨x, ⟨hx, he⟩, hw⟩
  by_cases hf : f = 0
  · exact Or.inl hf
  let t (d : Fin n →₀ ℕ) := f.coeff d * ∏ i, x i ^ d i
  have ht (d) : v.val (t d) = tropTerm v f w d := by
    change v.val (f.coeff d * ∏ i, x i ^ d i) = _
    rw [tropTerm, v.val_mul, prodVal v Finset.univ (fun i => x i ^ d i)
      (fun i => (d i : ℤ) * w i) (fun i => powVal v _ _ (hw i) (d i))]
  obtain ⟨a, ha, hm⟩ := f.support.exists_min_image (tropTerm v f w) (support_nonempty.mpr hf)
  refine Or.inr ⟨a, ha, ?_⟩
  by_contra hn
  have hs : (∑ i ∈ f.support.erase a, t i) + t a = 0 :=
    (Finset.sum_erase_add _ _ ha).trans ((eval_eq' x f).symm.trans he)
  have hv : v.val (∑ i ∈ f.support.erase a, t i) = v.val (t a) := by
    rw [eq_neg_of_add_eq_zero_left hs, negVal]
  have htop : v.val (t a) < ⊤ := lt_top_iff_ne_top.mpr
    ((v.val_eq_top_iff _).not.mpr (mul_ne_zero (mem_support_iff.mp ha)
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i))))
  have hb := sumBound v (f.support.erase a) t _ htop (fun b hb => by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hb
    rw [ht, ht]
    exact lt_of_le_of_ne (hm _ hmem) (fun heq => hn ⟨b, hmem, hne.symm, heq, hm⟩))
  exact (ne_of_lt hb) hv.symm

lemma failure :
    ∃ (v : AdditiveValuation ℚ) (f g : MvPolynomial (Fin 2) ℚ),
      tropicalize v (torusZeroSet f ∩ torusZeroSet g) ≠
        tropicalize v (torusZeroSet f) ∩ tropicalize v (torusZeroSet g) := by
  let u : AdditiveValuation ℚ :=
    ⟨fun x => if x = 0 then ⊤ else 0, by simp, by intro x; by_cases h : x = 0 <;> simp [h],
     by intro x y; by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy],
     by intro x y; by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
          simp [hx, hy] <;> split <;> simp⟩
  refine ⟨u, X 0 - C 1, X 0 - C 2, ?_⟩
  intro h
  have hmem : (fun _ => 0) ∈ tropicalize u (torusZeroSet (X (0 : Fin 2) - C 1)) ∩
      tropicalize u (torusZeroSet (X (0 : Fin 2) - C 2)) := by
    exact ⟨⟨fun _ => 1, ⟨by simp, by simp⟩, by simp [u]⟩,
      ⟨fun _ => 2, ⟨by simp, by simp⟩, by simp [u]⟩⟩
  obtain ⟨x, ⟨⟨_, hx⟩, ⟨_, hy⟩⟩, _⟩ := h.symm ▸ hmem
  simp at hx hy
  linarith

def Ties (a b c : ℤ) : Prop :=
  (a = b ∧ a ≤ c) ∨ (a = c ∧ a ≤ b) ∨ (b = c ∧ b ≤ a)

lemma weightSingle (w : Fin 2 → ℤ) (i : Fin 2) :
    ∑ j : Fin 2, ((Finsupp.single i 1 : Fin 2 →₀ ℕ) j : ℤ) * w j = w i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · simp

lemma linearTies (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (w : Fin 2 → ℤ) (h : w ∈ tropHyp v (linearPoly2 a b c)) :
    Ties ((v.val a).untop₀ + w 0) ((v.val b).untop₀ + w 1) (v.val c).untop₀ := by
  classical
  let p := linearPoly2 a b c
  let e (i : Fin 2) := Finsupp.single i (1 : ℕ)
  have h01 : e 0 ≠ e 1 := by
    intro he
    have hh := congrArg (fun d : Fin 2 →₀ ℕ => d 0) he
    simp [e, Finsupp.single_apply] at hh
  have h0 (i) : e i ≠ 0 := by
    intro he
    have hh := congrArg (fun d : Fin 2 →₀ ℕ => d i) he
    simp [e] at hh
  have coeff (d) : p.coeff d =
      a * (if e 0 = d then 1 else 0) + b * (if e 1 = d then 1 else 0) -
      (if 0 = d then c else 0) := by
    simp [p, e, linearPoly2, MvPolynomial.coeff_X]
  have hA : p.coeff (e 0) = a := by rw [coeff]; simp [h01.symm, (h0 0).symm]
  have hB : p.coeff (e 1) = b := by rw [coeff]; simp [h01, (h0 1).symm]
  have hC : p.coeff 0 = -c := by rw [coeff]; simp [h0]
  have supp (d) : d ∈ p.support ↔ d = e 0 ∨ d = e 1 ∨ d = 0 := by
    rw [mem_support_iff]
    by_cases hA' : d = e 0
    · simp [hA', hA, ha]
    by_cases hB' : d = e 1
    · simp [hB', hB, hb]
    by_cases hC' : d = 0
    · simp [hC', hC, hc]
    simp [coeff, hA', hB', hC', Ne.symm hA', Ne.symm hB', Ne.symm hC']
  have tA : tropTerm v p w (e 0) = (((v.val a).untop₀ + w 0 : ℤ) : WithTop ℤ) := by
    rw [tropTerm, hA, WithTop.coe_add, finiteVal v ha, weightSingle]
  have tB : tropTerm v p w (e 1) = (((v.val b).untop₀ + w 1 : ℤ) : WithTop ℤ) := by
    rw [tropTerm, hB, WithTop.coe_add, finiteVal v hb, weightSingle]
  have tC : tropTerm v p w 0 = ((v.val c).untop₀ : WithTop ℤ) := by
    simp [tropTerm, hC, negVal, finiteVal v hc]
  change p = 0 ∨ ∃ α ∈ p.support, ∃ β ∈ p.support, α ≠ β ∧
    tropTerm v p w α = tropTerm v p w β ∧
    ∀ γ ∈ p.support, tropTerm v p w α ≤ tropTerm v p w γ at h
  rcases h with hz | ⟨d, hd, d', hd', hn, he, hm⟩
  · exact (ha (by simpa [hz] using hA.symm)).elim
  have mA := hm (e 0) ((supp _).mpr (Or.inl rfl))
  have mB := hm (e 1) ((supp _).mpr (Or.inr (Or.inl rfl)))
  have mC := hm 0 ((supp _).mpr (Or.inr (Or.inr rfl)))
  rcases (supp _).mp hd with h1 | h1 | h1 <;>
    rcases (supp _).mp hd' with h2 | h2 | h2
  all_goals
    rw [h1, h2] at hn he
    first
    | exact (hn rfl).elim
    | rw [h1] at mA mB mC
      simp only [tA, tB, tC, WithTop.coe_inj, WithTop.coe_le_coe] at he mA mB mC
      unfold Ties
      omega

lemma mulApart {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : v.val (a * b) ≠ v.val (c * d)) :
    (v.val a).untop₀ + (v.val b).untop₀ ≠ (v.val c).untop₀ + (v.val d).untop₀ := by
  intro he
  apply h
  rw [v.val_mul, v.val_mul, ← finiteVal v ha, ← finiteVal v hb, ← finiteVal v hc,
    ← finiteVal v hd, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
  exact he

lemma tropicalCoords (a b c d e f x y : ℤ)
    (h01 : a + e ≠ b + d) (h02 : a + f ≠ c + d) (h12 : b + f ≠ c + e)
    (h : Ties (a + x) (b + y) c) (h' : Ties (d + x) (e + y) f) :
    x = min (b + f) (c + e) - min (a + e) (b + d) ∧
    y = min (a + f) (c + d) - min (a + e) (b + d) := by
  rcases h with h | h | h <;> rcases h' with h' | h' | h' <;>
    omega

lemma transverse (a b c d e f : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h01 : v.val (a * e) ≠ v.val (d * b)) (h12 : v.val (c * e) ≠ v.val (f * b))
    (h02 : v.val (a * f) ≠ v.val (d * c)) :
    let p := linearPoly2 a b c
    let q := linearPoly2 d e f
    tropicalize v (torusZeroSet p ∩ torusZeroSet q) =
      tropicalize v (torusZeroSet p) ∩ tropicalize v (torusZeroSet q) ∧
    tropicalize v (torusZeroSet p ∩ torusZeroSet q) = tropHyp v p ∩ tropHyp v q ∧
    ∃! w : Fin 2 → ℤ, w ∈ tropHyp v p ∩ tropHyp v q := by
  dsimp only
  let D := a * e - d * b
  let X := (c * e - f * b) / D
  let Y := (a * f - d * c) / D
  have D0 : D ≠ 0 := sub_ne_zero.mpr (fun h => h01 (congrArg v.val h))
  have X0 : X ≠ 0 := div_ne_zero (sub_ne_zero.mpr fun h => h12 (congrArg v.val h)) D0
  have Y0 : Y ≠ 0 := div_ne_zero (sub_ne_zero.mpr fun h => h02 (congrArg v.val h)) D0
  let z : Fin 2 → K := ![X, Y]
  have hz : ∀ i, z i ≠ 0 := by intro i; fin_cases i <;> assumption
  let w (i : Fin 2) : ℤ := (v.val (z i)).untop₀
  have hw : w ∈ tropicalize v (torusZeroSet (linearPoly2 a b c) ∩
      torusZeroSet (linearPoly2 d e f)) := by
    refine ⟨z, ⟨⟨hz, ?_⟩, ⟨hz, ?_⟩⟩, fun i => (finiteVal v (hz i)).symm⟩ <;>
      simp [linearPoly2, z, X, Y] <;> field_simp [D0] <;> dsimp [D] <;> ring
  have toHyp : tropicalize v (torusZeroSet (linearPoly2 a b c) ∩
      torusZeroSet (linearPoly2 d e f)) ⊆ tropHyp v (linearPoly2 a b c) ∩
      tropHyp v (linearPoly2 d e f) :=
    fun _ hx => ⟨hypIncl v _ (interIncl v _ _ hx).1, hypIncl v _ (interIncl v _ _ hx).2⟩
  have coords (s : Fin 2 → ℤ) (hs : s ∈ tropHyp v (linearPoly2 a b c) ∩
      tropHyp v (linearPoly2 d e f)) :=
    tropicalCoords _ _ _ _ _ _ _ _
      (by have hh := mulApart v ha he hd hb h01; omega)
      (by have hh := mulApart v ha hf hd hc h02; omega)
      (by have hh := mulApart v hc he hf hb h12; omega)
      (linearTies v a b c ha hb hc s hs.1) (linearTies v d e f hd he hf s hs.2)
  have unique (s) (hs : s ∈ tropHyp v (linearPoly2 a b c) ∩ tropHyp v (linearPoly2 d e f)) :
      s = w := by
    obtain ⟨s0, s1⟩ := coords s hs
    obtain ⟨w0, w1⟩ := coords w (toHyp hw)
    funext i
    fin_cases i
    · exact s0.trans w0.symm
    · exact s1.trans w1.symm
  have back : tropHyp v (linearPoly2 a b c) ∩ tropHyp v (linearPoly2 d e f) ⊆
      tropicalize v (torusZeroSet (linearPoly2 a b c) ∩ torusZeroSet (linearPoly2 d e f)) :=
    fun s hs => (unique s hs).symm ▸ hw
  exact ⟨Set.Subset.antisymm (interIncl v _ _) (fun s hs =>
    back ⟨hypIncl v _ hs.1, hypIncl v _ hs.2⟩), Set.Subset.antisymm toHyp back,
    ⟨w, toHyp hw, unique⟩⟩

end OMA.P_mo_99352

open OMA.P_mo_99352

theorem OMA.solution : type_of% @OMA.S_mo_99352.main :=
  ⟨fun _ _ v _ => interIncl v, fun _ _ v _ => hypIncl v, failure, fun _ _ v => transverse v⟩
