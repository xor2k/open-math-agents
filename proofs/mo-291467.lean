import OMAStatements.S_mo_291467
import Mathlib
open OMA.S_mo_291467

namespace Counter291467
section
open scoped BigOperators
abbrev V (d m : ℕ) := Fin d × (Fin d → Fin m)
noncomputable def c (m t : ℕ) (x : Fin m) : ℝ := (if x.val < t then 1 else 0) - (t : ℝ) / m

lemma cz {m t : ℕ} (hm : 0 < m) (ht : t < m) : ∑ x : Fin m, c m t x = 0 := by
  classical
  unfold c
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have he : (Finset.univ.filter fun x : Fin m => x.val < t) = Finset.Iio ⟨t, ht⟩ := by
    ext x
    simp [Fin.lt_def]
  rw [he, Fin.card_Iio]
  push_cast
  field_simp
  ring

lemma orth {d m : ℕ} [NeZero m] (i j : Fin d) (hij : i ≠ j)
    (g h : Fin m → ℝ) (hg : ∑ x, g x = 0) :
    ∑ f : Fin d → Fin m, g (f i) * h (f j) = 0 := by
  classical
  let S := ∑ f : Fin d → Fin m, g (f i) * h (f j)
  have he (a : Fin m) : (∑ f : Fin d → Fin m, g (f i + a) * h (f j)) = S := by
    apply Fintype.sum_equiv (Equiv.addRight (Function.update (0 : Fin d → Fin m) i a))
    intro f
    simp [Function.update, Ne.symm hij]
  have hz : (∑ a : Fin m, ∑ f : Fin d → Fin m, g (f i + a) * h (f j)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro f _
    rw [← Finset.sum_mul]
    have hh : (∑ a : Fin m, g (f i + a)) = ∑ a : Fin m, g a :=
      Fintype.sum_equiv (Equiv.addLeft (f i)) _ _ (fun _ => rfl)
    rw [hh, hg, zero_mul]
  simp_rw [he] at hz
  simpa [S, Finset.sum_const, nsmul_eq_mul, Fintype.card_fin,
    show (m : ℝ) ≠ 0 by exact_mod_cast NeZero.ne m] using hz

def graph (d : ℕ) : SimpleGraph (V d (2*d)) where
  Adj a b := (a.1 < b.1 ∧ (b.2 a.1).val < a.1.val + b.1.val) ∨
    (b.1 < a.1 ∧ (a.2 b.1).val < b.1.val + a.1.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro a; simp⟩

noncomputable def rank {d : ℕ} (a : V d (2*d)) : ℝ := (a.1.val : ℝ) / (2*d : ℕ)

noncomputable def err {d : ℕ} (a b : V d (2*d)) : ℝ :=
  if a.1 < b.1 then c (2*d) (a.1.val + b.1.val) (b.2 a.1) else 0

instance {d : ℕ} : DecidableRel (graph d).Adj := fun a b =>
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

noncomputable def w {d : ℕ} (a b : V d (2*d)) : ℝ := if (graph d).Adj a b then 1 else 0

lemma w_eq {d : ℕ} (a b : V d (2*d)) :
    w a b = rank a + rank b + err a b + err b a -
      (if a.1 = b.1 then rank a + rank b else 0) := by
  classical
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · simp [w, graph, err, rank, h, h.ne, not_lt_of_ge h.le, c, Nat.cast_add, add_div]
    <;> ring
  · simp [w, graph, err, h]
  · simp [w, graph, err, rank, h, h.ne.symm, not_lt_of_ge h.le, c, Nat.cast_add, add_div]
    <;> ring
end
end Counter291467
namespace Counter291467

section
open scoped BigOperators
variable {d : ℕ}
abbrev F (d : ℕ) := Fin d → Fin (2*d)


lemma fiber_bound (A : Finset (V d (2*d))) (i : Fin d) :
    (A.filter fun a => a.1 = i).card ≤ Fintype.card (F d) := by
  classical
  apply Finset.card_le_card_of_injOn Prod.snd (t := Finset.univ)
  · simp [Set.MapsTo]
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    exact Prod.ext (ha'.trans hb'.symm) hab

lemma c_abs {m t : ℕ} (ht : t ≤ m) (x : Fin m) : |c m t x| ≤ 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt)
  have hh : (t : ℝ) / m ≤ 1 := (div_le_one hm).2 (by exact_mod_cast ht)
  have hn : (0 : ℝ) ≤ (t : ℝ) / m := by positivity
  unfold c
  split <;> rw [abs_le] <;> constructor <;> linarith

set_option maxHeartbeats 1500000 in
lemma err_bound (q : ℕ) (hq : 0 < q) (A B : Finset (V (q^2) (2*(q^2)))) :
    |∑ b ∈ B, ∑ a ∈ A, err a b| ≤
      (q : ℝ)^3 * (Fintype.card (F (q^2)) : ℝ)^2 := by
  classical
  let d := q^2
  have hd : 0 < d := by dsimp [d]; positivity
  letI : NeZero (2*d) := ⟨by omega⟩
  let T : ℝ := Fintype.card (F d)
  let v (i : Fin d) : ℝ := (A.filter fun a => a.1 = i).card
  let u (i j : Fin d) (x : Fin (2*d)) := if i < j then c (2*d) (i.val+j.val) x else 0
  have uv (i j : Fin d) (x : Fin (2*d)) : |u i j x| ≤ 1 := by
    dsimp [u]
    split
    · apply c_abs
      have := i.isLt
      have := j.isLt
      omega
    · simp
  have uz (i j : Fin d) : ∑ x, u i j x = 0 := by
    by_cases h : i < j
    · simp only [u, if_pos h]
      apply cz (by omega)
      have := i.isLt
      have := j.isLt
      omega
    · simp [u, h]
  let S (b : V d (2*d)) : ℝ := ∑ i : Fin d, v i * u i b.1 (b.2 i)
  have hs (b : V d (2*d)) : S b = ∑ a ∈ A, err a b := by
    unfold S
    rw [← Finset.sum_fiberwise A Prod.fst (fun a => err a b)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_congr rfl (g := fun _ => u i b.1 (b.2 i))]
    · simp [v, nsmul_eq_mul]
    · intro a ha
      have he := (Finset.mem_filter.mp ha).2
      simp only [err, u, he, d]
  have hv (i : Fin d) : v i ≤ T := by
    dsimp only [v, T]
    exact_mod_cast fiber_bound A i
  have hv0 (i : Fin d) : 0 ≤ v i := by dsimp [v]; positivity
  have ht0 : 0 ≤ T := by dsimp [T]; positivity
  have hvar (j : Fin d) : (∑ f : F d, (S (j,f))^2) ≤ (d : ℝ) * T^3 := by
    simp only [S, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply le_trans (Finset.sum_le_sum (g := fun i : Fin d => T^3) ?_) ?_
    · intro i _
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · apply le_trans (Finset.sum_le_sum (g := fun _ : F d => T^2) ?_) ?_
        · intro f _
          rw [← pow_two]
          have hu := abs_le.mp (uv i j (f i))
          have h1 := mul_le_mul_of_nonneg_left hu.2 (hv0 i)
          have h2 := mul_le_mul_of_nonneg_left hu.1 (hv0 i)
          nlinarith [sq_nonneg (T - v i), mul_nonneg (sub_nonneg.mpr (hv i)) (show 0 ≤ T + v i by positivity),
            mul_nonneg (show 0 ≤ v i - v i * u i j (f i) by linarith)
              (show 0 ≤ v i + v i * u i j (f i) by linarith)]
        · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          change T * T^2 ≤ T^3
          rw [pow_succ' T 2]
      · intro l _ hl
        have he : (∑ f : F d, (v l * u l j (f l)) * (v i * u i j (f i))) = 0 := by
          simp_rw [show ∀ f : F d, (v l * u l j (f l)) * (v i * u i j (f i)) =
            (v l * v i) * (u l j (f l) * u i j (f i)) from fun _ => by ring]
          rw [← Finset.mul_sum, orth l i hl _ _ (uz l j), mul_zero]
        first | exact he | simpa only [mul_comm] using he
      · simp
    · simp [nsmul_eq_mul]
  have htotal : (∑ b : V d (2*d), (S b)^2) ≤ (d : ℝ)^2 * T^3 := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ j : Fin d, (d : ℝ) * T^3 := Finset.sum_le_sum fun j _ => hvar j
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hcard : (B.card : ℝ) ≤ (d : ℝ) * T := by
    dsimp only [T]
    exact_mod_cast (show B.card ≤ d * Fintype.card (F d) from
      (Finset.card_le_univ B).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin]))
  have hc := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) S
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  have hh : (∑ b ∈ B, S b)^2 ≤ ((q : ℝ)^3 * T^2)^2 := by
    calc
      _ ≤ (B.card : ℝ) * ∑ b ∈ B, (S b)^2 := hc
      _ ≤ ((d : ℝ) * T) * ((d : ℝ)^2 * T^3) := by
        apply mul_le_mul hcard _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ht0)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          (fun b _ _ => sq_nonneg (S b))).trans htotal
      _ = _ := by dsimp [d]; push_cast; ring
  simp_rw [← hs]
  apply le_of_not_gt
  intro hn
  have hp := mul_pos (sub_pos.mpr hn)
    (show 0 < |∑ b ∈ B, S b| + (q : ℝ)^3 * T^2 by
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_lt (by positivity) hn)
        (mul_nonneg (by positivity) (sq_nonneg T)))
  nlinarith [sq_abs (∑ b ∈ B, S b)]
end

section
open scoped BigOperators
variable {d : ℕ}

lemma rank_bounds (a : V d (2*d)) : 0 ≤ rank a ∧ rank a ≤ 1/2 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from Nat.zero_lt_of_lt a.1.isLt)
  have ha : (a.1.val : ℝ) ≤ d := by exact_mod_cast a.1.isLt.le
  unfold rank
  push_cast
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    linarith

lemma tie_bound (A B : Finset (V d (2*d))) :
    |∑ a ∈ A, ∑ b ∈ B, if a.1 = b.1 then rank a + rank b else 0| ≤
      (d : ℝ) * (Fintype.card (F d) : ℝ)^2 := by
  classical
  have hn : ∀ a b : V d (2*d), 0 ≤ (if a.1 = b.1 then rank a + rank b else 0) := by
    intro a b
    split <;> [exact add_nonneg (rank_bounds a).1 (rank_bounds b).1; exact le_rfl]
  rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hn a b)]
  have hc : (A.card : ℝ) ≤ (d : ℝ) * (Fintype.card (F d) : ℝ) := by
    exact_mod_cast (Finset.card_le_univ A).trans_eq (by simp [Fintype.card_prod, Fintype.card_fin])
  calc
    _ ≤ ∑ a ∈ A, (Fintype.card (F d) : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun b _ => ?_).trans ?_
      · linarith [(rank_bounds a).2, (rank_bounds b).2]
      · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (show (B.filter fun b => a.1 = b.1).card ≤ Fintype.card (F d) by
          simpa only [eq_comm] using fiber_bound B a.1)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((d : ℝ) * (Fintype.card (F d) : ℝ)) * (Fintype.card (F d) : ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring

noncomputable def avg (A : Finset (V d (2*d))) : ℝ := (∑ a ∈ A, rank a) / A.card

lemma density_sum {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    (A B : Finset α) :
    (G.edgeDensity A B : ℝ) =
      (∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then (1 : ℝ) else 0) / ((A.card : ℝ) * B.card) := by
  rw [SimpleGraph.edgeDensity_def]
  push_cast
  congr 1
  unfold SimpleGraph.interedges Rel.interedges
  rw [← Finset.sum_product A B (fun p : α × α => if G.Adj p.1 p.2 then (1 : ℝ) else 0),
    ← Finset.sum_filter]
  simp [nsmul_eq_mul]

set_option maxHeartbeats 1200000 in
lemma density_err (q : ℕ) (hq : 0 < q)
    (A B : Finset (V (q^2) (2*(q^2)))) (hA : 0 < A.card) (hB : 0 < B.card) :
    |((graph (q^2)).edgeDensity A B : ℝ) - (avg A + avg B)| ≤
      (3 * (q : ℝ)^3 * (Fintype.card (F (q^2)) : ℝ)^2) / ((A.card : ℝ) * B.card) := by
  classical
  have hab : 0 < (A.card : ℝ) * B.card := by positivity
  have hed : (∑ a ∈ A, ∑ b ∈ B, (rank a + rank b)) =
      (avg A + avg B) * ((A.card : ℝ) * B.card) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, avg]
    simp_rw [mul_comm (B.card : ℝ), ← Finset.sum_mul]
    rw [add_mul]
    congr 1 <;> field_simp
  rw [density_sum]
  have he (x : ℝ) : x / ((A.card : ℝ) * B.card) - (avg A + avg B) =
      (x - ∑ a ∈ A, ∑ b ∈ B, (rank a + rank b)) / ((A.card : ℝ) * B.card) := by
    rw [sub_div, hed, mul_div_cancel_right₀ _ hab.ne']
  rw [he, abs_div, abs_of_pos hab]
  apply (div_le_div_iff_of_pos_right hab).2
  change |(∑ a ∈ A, ∑ b ∈ B, w a b) - _| ≤ _
  simp only [w_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e₁ := err_bound q hq A B
  rw [Finset.sum_comm] at e₁
  have e₂ := err_bound q hq B A
  have e₃ := tie_bound A B
  have eqn : ∀ a b x y z : ℝ, a + b + x + y - z - (a+b) = x+y-z := by intros; ring
  rw [eqn]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have e₄ := abs_add_le (∑ a ∈ A, ∑ b ∈ B, err a b) (∑ a ∈ A, ∑ b ∈ B, err b a)
  push_cast at e₃
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hh : (q : ℝ)^2 ≤ (q : ℝ)^3 := by
    calc
      _ = (q : ℝ)^2 * 1 := by ring
      _ ≤ (q : ℝ)^2 * q := mul_le_mul_of_nonneg_left hqr (sq_nonneg _)
      _ = _ := by ring
  linarith only [e₁, e₂, e₃, e₄, mul_le_mul_of_nonneg_right hh (sq_nonneg (Fintype.card (F (q^2)) : ℝ))]
end

section
open scoped BigOperators
variable {d : ℕ}

lemma strip_bound (A : Finset (V d (2*d))) (l u : ℕ) :
    (A.filter fun a => l ≤ a.1.val ∧ a.1.val < u).card ≤
      (u-l) * Fintype.card (F d) := by
  classical
  calc
    _ ≤ ((Finset.Ico l u) ×ˢ (Finset.univ : Finset (F d))).card := by
      apply Finset.card_le_card_of_injOn (fun a : V d (2*d) => (a.1.val,a.2))
      · intro a ha
        simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      · intro a _ b _ hab
        exact Prod.ext (Fin.ext (congrArg Prod.fst hab)) (congrArg (fun p : ℕ × F d => p.2) hab)
    _ = _ := by simp

lemma avg_le_of {A : Finset (V d (2*d))} (hA : 0 < A.card) {x : ℝ}
    (h : ∀ a ∈ A, rank a ≤ x) : avg A ≤ x := by
  apply (div_le_iff₀ (by exact_mod_cast hA)).2
  calc
    _ ≤ ∑ _ ∈ A, x := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

lemma le_avg_of {A : Finset (V d (2*d))} (hA : 0 < A.card) {x : ℝ}
    (h : ∀ a ∈ A, x ≤ rank a) : x ≤ avg A := by
  apply (le_div_iff₀ (by exact_mod_cast hA)).2
  calc
    _ = ∑ _ ∈ A, x := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum h

set_option maxHeartbeats 1000000 in
lemma split_ranks (k g : ℕ) (hk : 0 < k) (hg : 0 < g) (hd : d = 8*k*g)
    (A : Finset (V d (2*d))) (ha : d * Fintype.card (F d) ≤ k * A.card)
    (ha0 : 0 < A.card) :
    ∃ L H : Finset (V d (2*d)), L ⊆ A ∧ H ⊆ A ∧ A.card ≤ 4*L.card ∧
        A.card ≤ 4*H.card ∧ 1/(16*(k : ℝ)) ≤ avg H - avg L := by
  classical
  let P (l : ℕ) := A.filter fun a => a.1.val < l
  have hex : ∃ l, A.card ≤ 2*(P l).card := by
    use d
    have hh : P d = A := Finset.filter_true_of_mem fun a _ => a.1.isLt
    rw [hh]
    omega
  let l := Nat.find hex
  have hl : A.card ≤ 2*(P l).card := Nat.find_spec hex
  have hl0 : 0 < l := by
    by_contra! h
    have he : l = 0 := by omega
    have hz : (P 0).card = 0 := by simp [P]
    rw [he, hz] at hl
    omega
  let L := P l
  let H := A.filter fun a => l+g ≤ a.1.val
  have hprev : 2*(P (l-1)).card < A.card := by
    have hn := Nat.find_min hex (show l-1 < l by omega)
    omega
  let M := A.filter fun a => l-1 ≤ a.1.val ∧ a.1.val < l+g
  have hm : M.card ≤ (g+1)*Fintype.card (F d) := by
    have he : l+g-(l-1) = g+1 := by omega
    simpa only [M, he] using strip_bound A (l-1) (l+g)
  have hm4 : 4*M.card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left (c := k) _ hk
    calc
      k*(4*M.card) ≤ k*(4*((g+1)*Fintype.card (F d))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
      _ ≤ k*(4*((2*g)*Fintype.card (F d))) := by
        gcongr
        omega
      _ = d * Fintype.card (F d) := by rw [hd]; ring
      _ ≤ _ := ha
  have hsplit : A.card ≤ (P (l-1)).card + M.card + H.card := by
    have he : A = (P (l-1) ∪ M) ∪ H := by
      ext a
      simp only [P, M, H, Finset.mem_union, Finset.mem_filter]
      by_cases ha' : a ∈ A
      · simp only [ha', true_and, true_iff]
        omega
      · simp [ha']
    calc
      A.card = ((P (l-1) ∪ M) ∪ H).card := congrArg Finset.card he
      _ ≤ _ := (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hL : A.card ≤ 4*L.card := by change A.card ≤ 4*(P l).card; omega
  have hH : A.card ≤ 4*H.card := by omega
  refine ⟨L, H, Finset.filter_subset _ _, Finset.filter_subset _ _, hL, hH, ?_⟩
  have hd0 : (0 : ℝ) < (2*d : ℕ) := by exact_mod_cast (show 0 < 2*d by rw [hd]; positivity)
  have h1 := avg_le_of (A := L) (x := (l : ℝ)/(2*d : ℕ)) (by omega) (by
    intro a ha'
    apply div_le_div_of_nonneg_right _ hd0.le
    exact_mod_cast (Finset.mem_filter.mp ha').2.le)
  have h2 := le_avg_of (A := H) (x := ((l : ℝ)+g)/(2*d : ℕ)) (by omega) (by
    intro a ha'
    apply div_le_div_of_nonneg_right _ hd0.le
    exact_mod_cast (Finset.mem_filter.mp ha').2)
  have hkg : (0 : ℝ) < k := by exact_mod_cast hk
  have hgg : (0 : ℝ) < g := by exact_mod_cast hg
  have he : ((l : ℝ)+g)/(2*d : ℕ) - (l : ℝ)/(2*d : ℕ) = 1/(16*(k : ℝ)) := by
    rw [← sub_div, hd]
    push_cast
    field_simp
    ring
  linarith
end

section
open scoped BigOperators

lemma density_comap {α β : Type*} (e : α ≃ β) (G : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel (G.comap e).Adj] (A B : Finset α) :
    ((G.comap e).edgeDensity A B : ℝ) =
      (G.edgeDensity (A.map e.toEmbedding) (B.map e.toEmbedding) : ℝ) := by
  simp only [density_sum, Finset.card_map, Finset.sum_map, Equiv.toEmbedding_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hh : (G.comap e).Adj a b ↔ G.Adj (e a) (e b) := Iff.rfl
  by_cases hab : G.Adj (e a) (e b)
  · rw [if_pos (hh.mpr hab), if_pos hab]
  · rw [if_neg (fun h => hab (hh.mp h)), if_neg hab]

set_option maxHeartbeats 1500000 in
lemma close (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (hb : 1536*k^3 ≤ q)
    (A B : Finset (V (q^2) (2*(q^2))))
    (hA : q^2 * Fintype.card (F (q^2)) ≤ 4*k*A.card)
    (hB : q^2 * Fintype.card (F (q^2)) ≤ k*B.card) :
    |((graph (q^2)).edgeDensity A B : ℝ) - (avg A + avg B)| ≤ 1/(128*(k : ℝ)) := by
  let T : ℝ := Fintype.card (F (q^2))
  haveI : Nonempty (Fin (2*q^2)) := ⟨⟨0, by positivity⟩⟩
  have ht : 0 < Fintype.card (F (q^2)) := Fintype.card_pos
  have hpos : 0 < q^2 * Fintype.card (F (q^2)) := by positivity
  have ha0 : 0 < A.card := by
    by_contra! h
    have hz : A.card = 0 := by omega
    simp [hz] at hA
    omega
  have hb0 : 0 < B.card := by
    by_contra! h
    have hz : B.card = 0 := by omega
    simp [hz] at hB
    omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : (0 : ℝ) < 128 * k := by positivity
  have hden : 0 < (A.card : ℝ) * B.card := by positivity
  have hAr : (q : ℝ)^2 * T ≤ 4*k*A.card := by
    dsimp only [T]
    exact_mod_cast hA
  have hBr : (q : ℝ)^2 * T ≤ k*B.card := by
    dsimp only [T]
    exact_mod_cast hB
  have hbr : (1536 : ℝ)*(k : ℝ)^3 ≤ q := by exact_mod_cast hb
  refine (density_err q hq A B ha0 hb0).trans ?_
  change 3 * (q : ℝ)^3 * T^2 / ((A.card : ℝ) * B.card) ≤ _
  apply (div_le_iff₀ hden).2
  rw [one_div, inv_mul_eq_div]
  apply (le_div_iff₀ hp).2
  apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < 4*(k : ℝ)^2 by positivity)).mp
  calc
    _ = (1536*(k : ℝ)^3) * ((q : ℝ)^3 * T^2) := by ring
    _ ≤ (q : ℝ) * ((q : ℝ)^3 * T^2) :=
      mul_le_mul_of_nonneg_right hbr (by positivity)
    _ = ((q : ℝ)^2 * T) * ((q : ℝ)^2 * T) := by ring
    _ ≤ (4*(k : ℝ)*A.card) * ((k : ℝ)*B.card) :=
      mul_le_mul hAr hBr (by positivity) (by positivity)
    _ = _ := by ring

end
end Counter291467

open Counter291467

set_option maxHeartbeats 2500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291467.main) := by
  classical
  intro h
  let eps (k : ℕ) : ℝ := 1/(128*(k : ℝ))
  have he (k : ℕ) (hk : 0 < k) : 0 < eps k := by unfold eps; positivity
  obtain ⟨K,N,hKN⟩ := h eps he
  let q := 8*K.factorial*(N+1+1536*K^3)
  have hfac := Nat.factorial_pos K
  have hqbig : N+1+1536*K^3 ≤ q := by
    have hh : 1 ≤ 8*K.factorial := by omega
    calc
      _ = 1*(N+1+1536*K^3) := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hh
  have hq : 0 < q := by omega
  let d := q^2
  let n := Fintype.card (V d (2*d))
  have hn : n = d * Fintype.card (F d) := by
    dsimp only [n]
    rw [Fintype.card_prod, Fintype.card_fin]
  have hdq : q ≤ d := by
    dsimp [d]
    nlinarith
  haveI : Nonempty (Fin (2*d)) := ⟨⟨0, by omega⟩⟩
  have ht : 0 < Fintype.card (F d) := Fintype.card_pos
  have hdn : d ≤ n := by
    rw [hn]
    simpa using Nat.mul_le_mul_left d (show 1 ≤ Fintype.card (F d) by omega)
  let e : Fin n ≃ V d (2*d) := (Fintype.equivFin _).symm
  let G := (graph d).comap e
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨k,A,B,hk,hkK,_,ha,hb,hu⟩ := hKN n (by omega) (by omega) G
  let A' := A.map e.toEmbedding
  let B' := B.map e.toEmbedding
  have ha' : n ≤ k*A'.card := by simpa [A'] using ha
  have hb' : n ≤ k*B'.card := by simpa [B'] using hb
  have ha0 : 0 < A'.card := by
    have hh : 0 < n := by omega
    by_contra! h'
    have hz : A'.card = 0 := by omega
    simp [hz] at ha'
    omega
  have hdiv : 8*k ∣ d := by
    obtain ⟨s,hs⟩ := Nat.dvd_factorial hk hkK
    refine ⟨s*(N+1+1536*K^3)*q, ?_⟩
    change q^2 = _
    conv_lhs => rw [pow_two]; lhs; dsimp only [q]; rw [hs]
    ring
  obtain ⟨g,hg⟩ := hdiv
  have hg0 : 0 < g := by
    by_contra! h'
    have hz : g = 0 := by omega
    simp [hz] at hg
    omega
  obtain ⟨L,H,hLA,hHA,hL,hH,hgap⟩ :=
    split_ranks k g hk hg0 hg A' (hn ▸ ha') ha0
  have hqk : 1536*k^3 ≤ q := by
    calc
      _ ≤ 1536*K^3 := by gcongr
      _ ≤ _ := by omega
  have hclose (C : Finset (V d (2*d))) (hc : A'.card ≤ 4*C.card) :
      |((graph d).edgeDensity C B' : ℝ) - (avg C + avg B')| ≤ eps k := by
    apply close k q hk hq hqk C B'
    · change d * Fintype.card (F d) ≤ _
      rw [← hn]
      exact ha'.trans (by simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left k hc)
    · change d * Fintype.card (F d) ≤ _
      rw [← hn]
      exact hb'
  have hep : eps k ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 128*(k : ℝ))).2
    have hh : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hunif (C : Finset (V d (2*d))) (hCA : C ⊆ A') (hC : A'.card ≤ 4*C.card) :
      |((graph d).edgeDensity C B' : ℝ) - (G.edgeDensity A B : ℝ)| < eps k := by
    let D := C.map e.symm.toEmbedding
    have hdmap : D.map e.toEmbedding = C := by
      ext x
      simp [D]
    have hDA : D ⊆ A := by
      intro x hx
      have hh : e x ∈ C := by simpa [D] using hx
      simpa [A'] using hCA hh
    have hsize : (A.card : ℝ)*eps k ≤ D.card := by
      have hh : (A.card : ℝ) ≤ 4*(D.card : ℝ) := by
        exact_mod_cast (show A.card ≤ 4*D.card by simpa [A',D] using hC)
      have := mul_le_mul_of_nonneg_left hep (show 0 ≤ (A.card : ℝ) by positivity)
      linarith
    have hsizeB : (B.card : ℝ)*eps k ≤ B.card :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have hh := hu hDA (Finset.Subset.refl B) hsize hsizeB
    rwa [show (G.edgeDensity D B : ℝ) = _ from density_comap e (graph d) D B, hdmap] at hh
  have h₁ := abs_le.mp (hclose L hL)
  have h₂ := abs_le.mp (hclose H hH)
  have h₃ := abs_lt.mp (hunif L hLA hL)
  have h₄ := abs_lt.mp (hunif H hHA hH)
  have hscale : 4*eps k ≤ 1/(16*(k : ℝ)) := by
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    dsimp [eps]
    field_simp
    linarith
  linarith
