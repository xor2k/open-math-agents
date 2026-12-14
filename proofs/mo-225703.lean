import OMAStatements.S_mo_225703
import Mathlib

open OMA.S_mo_225703 Finset

namespace CycleProof

variable {m : ℕ}

lemma fs (f : Fin m → ℤ) : finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

variable (p : 0 < m)

def idx (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt _ p⟩

lemma atVal (i : Fin m) : idx p i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma step (k : ℕ) : nextIdx p (idx p k) = idx p (k+1) := by
  apply Fin.ext
  simp [nextIdx, idx, Nat.mod_add_mod]

lemma back (i : Fin m) : prevIdx p (nextIdx p i) = i := by
  apply Fin.ext
  change (((i.val + 1) % m + m - 1) % m) = i.val
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + m - 1 = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · rw [show i.val + 1 = m by omega, Nat.mod_self, zero_add,
      show m - 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

lemma forth (i : Fin m) : nextIdx p (prevIdx p i) = i := by
  apply Fin.ext
  change (((i.val + m - 1) % m + 1) % m) = i.val
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

lemma wrap : idx p m = idx p 0 := by simp [idx]

lemma ranges (f : Fin m → ℤ) :
    divDeg f = ∑ k ∈ range m, f (idx p k) := by
  rw [divDeg, fs, ← Fin.sum_univ_eq_sum_range (fun k => f (idx p k))]
  simp only [atVal]

def diff (f : Fin m → ℤ) (i : Fin m) := f (nextIdx p i) - f i

lemma telesc (f : Fin m → ℤ) (k : ℕ) :
    ∑ j ∈ range k, diff p f (idx p j) = f (idx p k) - f (idx p 0) := by
  simp only [diff, step]
  exact sum_range_sub (fun j => f (idx p j)) k

lemma dd (f : Fin m → ℤ) : divDeg (diff p f) = 0 := by
  rw [ranges p, telesc, wrap, sub_self]

lemma dm (f : Fin m → ℤ) :
    cycleMoment (diff p f) = (m : ℤ) * f (idx p 0) - divDeg f := by
  let g := fun j : ℕ => (j : ℤ) * f (idx p j)
  have h : cycleMoment (diff p f) =
      ∑ j ∈ range m, ((g (j+1) - g j) - f (idx p (j+1))) := by
    unfold cycleMoment
    rw [fs, ← Fin.sum_univ_eq_sum_range
      (fun j => ((g (j+1) - g j) - f (idx p (j+1))))]
    apply sum_congr rfl
    intro i _
    dsimp [g, diff]
    rw [← step, atVal]
    ring
  have e := dd p f
  rw [ranges p] at e
  simp only [diff, step, sum_sub_distrib, sub_eq_zero] at e
  rw [h, sum_sub_distrib, sum_range_sub, e, ← ranges p]
  simp [g, wrap]

lemma integrate (D : Fin m → ℤ) (h : divDeg D = 0) (c : ℤ) :
    ∃ f, diff p f = D ∧ f (idx p 0) = c := by
  let g := fun k : ℕ => ∑ j ∈ range k, D (idx p j)
  have aux (k : ℕ) (hk : k ≤ m) : g (idx p k).val = g k := by
    rcases hk.eq_or_lt with rfl | lt
    · rw [wrap]
      rw [ranges p] at h
      exact (show g (idx p 0).val = 0 by simp [idx, g]).trans h.symm
    · change g (k % m) = _
      rw [Nat.mod_eq_of_lt lt]
  refine ⟨fun i => g i.val + c, ?_, by simp [idx, g]⟩
  funext i
  have t := step p i.val
  rw [atVal] at t
  simp only [diff, t, aux _ i.isLt, g, sum_range_succ, atVal]
  ring

def slope (f : Fin m → ℤ) (i : Fin m) := f (prevIdx p i) - f i

lemma lap (f : Fin m → ℤ) : cycleLaplacian p f = diff p (slope p f) := by
  funext i
  simp only [cycleLaplacian, diff, slope, back]
  ring

lemma ds (f : Fin m → ℤ) : divDeg (slope p f) = 0 := by
  have e : slope p f = diff p (fun i => -f (prevIdx p i)) := by
    funext i
    simp only [slope, diff, back]
    ring
  rw [e, dd]

lemma principal (D : Fin m → ℤ) :
    (∃ f, cycleLaplacian p f = D) ↔ divDeg D = 0 ∧ (m : ℤ) ∣ cycleMoment D := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [lap, dd, dm, ds, sub_zero]
    exact ⟨rfl, dvd_mul_right _ _⟩
  · rintro ⟨hd, q, hq⟩
    obtain ⟨g, hg, hz⟩ := integrate p D hd q
    rw [← hg, dm, hz] at hq
    obtain ⟨f, hf, _⟩ := integrate p g (by omega) 0
    refine ⟨fun i => -f (nextIdx p i), ?_⟩
    have e : slope p (fun i => -f (nextIdx p i)) = diff p f := by
      funext i
      simp only [slope, forth, diff]
      ring
    rw [lap, e, hf, hg]

lemma constantDiff (f : Fin m → ℤ) (h : ∀ i, diff p f i = 0) (i : Fin m) :
    f i = f (idx p 0) := by
  have e := telesc p f i.val
  rw [atVal] at e
  simp only [h, sum_const_zero] at e
  omega

lemma ker (f : Fin m → ℤ) :
    (∀ i, cycleLaplacian p f i = 0) ↔ ∀ i j, f i = f j := by
  constructor
  · intro h
    rw [lap] at h
    have hc := constantDiff p _ h
    have d := ds p f
    rw [divDeg, fs] at d
    simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at d
    have z := (mul_eq_zero.mp d).resolve_left (by omega)
    have t (i : Fin m) : diff p f i = 0 := by
      have e := (hc (nextIdx p i)).trans z
      simp only [slope, back] at e
      unfold diff
      omega
    exact fun i j => (constantDiff p f t i).trans (constantDiff p f t j).symm
  · intro h i
    unfold cycleLaplacian
    rw [h (prevIdx p i) i, h (nextIdx p i) i]
    ring

lemma degSub (A B : Fin m → ℤ) :
    divDeg (fun i => A i - B i) = divDeg A - divDeg B := by
  simp [divDeg, fs, sum_sub_distrib]

lemma momSub (A B : Fin m → ℤ) :
    cycleMoment (fun i => A i - B i) = cycleMoment A - cycleMoment B := by
  simp [cycleMoment, fs, mul_sub, sum_sub_distrib]

lemma equivD (A B : Fin m → ℤ) :
    CycleLinEq p A B ↔ divDeg A = divDeg B ∧ (m : ℤ) ∣ cycleMoment B - cycleMoment A := by
  have e := principal p (fun i => B i - A i)
  rw [degSub, momSub, sub_eq_zero, eq_comm (a := divDeg B)] at e
  rw [← e]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, funext fun i => by have := hf i; omega⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, fun i => by rw [hf]; dsimp; omega⟩

lemma eff (A : Fin m → ℤ) (h : IsEffective A) :
    0 ≤ divDeg A ∧ (divDeg A = 0 → cycleMoment A = 0) := by
  unfold divDeg cycleMoment
  rw [fs, fs]
  refine ⟨sum_nonneg fun i _ => h i, fun e => ?_⟩
  have z := (Fintype.sum_eq_zero_iff_of_nonneg h).mp e
  simp [z]

include p in
lemma realize (d a : ℤ) (hd : 0 < d) :
    ∃ A : Fin m → ℤ, IsEffective A ∧ divDeg A = d ∧
      (m : ℤ) ∣ cycleMoment A - a := by
  have l := Int.emod_nonneg a (show (m : ℤ) ≠ 0 by omega)
  have u := Int.emod_lt_of_pos a (show (0 : ℤ) < m by omega)
  let j : Fin m := ⟨(a % (m : ℤ)).toNat, by omega⟩
  let o : Fin m := ⟨0, p⟩
  refine ⟨fun i => (if i = o then d-1 else 0) + (if i = j then 1 else 0), ?_, ?_, ?_⟩
  · intro i
    dsimp
    split_ifs <;> omega
  · simp [divDeg, fs, sum_add_distrib]
  · have v : (j.val : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg l
    simp only [cycleMoment, fs, mul_add, sum_add_distrib, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, if_true, mul_one]
    refine ⟨-(a / (m : ℤ)), ?_⟩
    rw [v, mul_neg]
    have := Int.emod_add_mul_ediv a (m : ℤ)
    simp only [o, Nat.cast_zero, zero_mul, zero_add]
    omega

lemma possible (A : Fin m → ℤ) :
    (∃ B, IsEffective B ∧ CycleLinEq p A B) ↔
      0 < divDeg A ∨ (divDeg A = 0 ∧ (m : ℤ) ∣ cycleMoment A) := by
  constructor
  · rintro ⟨B, hb, e⟩
    obtain ⟨d, t⟩ := (equivD p A B).mp e
    obtain ⟨l, z⟩ := eff B hb
    by_cases h : divDeg B = 0
    · rw [z h, zero_sub, dvd_neg] at t
      exact Or.inr ⟨d.trans h, t⟩
    · left; omega
  · rintro (h | ⟨h, t⟩)
    · obtain ⟨B, b, d, e⟩ := realize p _ (cycleMoment A) h
      exact ⟨B, b, (equivD p A B).mpr ⟨d.symm, e⟩⟩
    · refine ⟨fun _ => 0, fun _ => le_rfl, (equivD p _ _).mpr ?_⟩
      simp [h, t, show divDeg (fun _ : Fin m => 0) = 0 by simp [divDeg, fs],
        show cycleMoment (fun _ : Fin m => 0) = 0 by simp [cycleMoment, fs]]

def rank (A : Fin m → ℤ) : ℤ :=
  if 0 < divDeg A then divDeg A - 1
  else if divDeg A = 0 ∧ (m : ℤ) ∣ cycleMoment A then 0 else -1

lemma exactR (hm : 3 ≤ m) (A : Fin m → ℤ) : IsExactRank p A (rank A) := by
  have lower (k : ℤ) (hk : k < divDeg A) : RankAtLeast p A k := by
    intro E _ e
    apply (possible p _).mpr
    rw [degSub]
    left
    omega
  have upper (k : ℤ) (hk : 0 < k) (h : divDeg A ≤ k) : ¬ RankAtLeast p A k := by
    intro H
    obtain ⟨E, b, d, t⟩ := realize p k (cycleMoment A + 1) hk
    have e := (possible p _).mp (H E b d)
    rw [degSub, momSub] at e
    rcases e with l | ⟨_, u⟩
    · omega
    · have w := dvd_add t u
      rw [show cycleMoment E - (cycleMoment A + 1) +
        (cycleMoment A - cycleMoment E) = -1 by ring, dvd_neg] at w
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) w
      omega
  unfold rank
  split
  · exact ⟨lower _ (by omega), upper _ (by omega) (by omega)⟩
  · split
    · rename_i h
      refine ⟨?_, upper _ (by omega) (by omega)⟩
      intro E b e
      apply (possible p _).mpr
      rw [degSub, momSub, (eff E b).2 e, e, sub_zero, sub_zero]
      exact Or.inr h
    · rename_i hn ht
      constructor
      · intro E b e
        have := (eff E b).1
        omega
      · intro H
        have e := H (fun _ => 0) (fun _ => le_rfl) (by simp [divDeg, fs])
        simp only [sub_zero] at e
        exact ((possible p A).mp e).elim hn ht

lemma rr (A : Fin m → ℤ) : rank A - rank (fun i => -A i) = divDeg A := by
  have d : divDeg (fun i => -A i) = -divDeg A := by simp [divDeg, fs, sum_neg_distrib]
  have t : cycleMoment (fun i => -A i) = -cycleMoment A := by
    simp [cycleMoment, fs, sum_neg_distrib]
  simp only [rank, d, t, dvd_neg, neg_eq_zero]
  split_ifs <;> omega

end CycleProof

namespace BundleProof

variable {V E K : Type} {F : FieldData K} {G : DirGraph V E}

lemma cancel {a : K} (ha : a ≠ F.zero) {x y : K}
    (h : F.mul a x = F.mul a y) : x = y := by
  have t := congrArg (F.mul (F.inv a)) h
  simp only [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel _ ha, F.one_mul] at t
  exact t

lemma mz (F : FieldData K) (a : K) : F.mul a F.zero = F.zero := by
  let x := F.mul a F.zero
  have h : F.add x x = x := by
    unfold x
    rw [← F.left_distrib, F.zero_add]
  have e := congrArg (F.add (F.neg x)) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at e
  exact e

lemma nz {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero :=
  fun h => hb (cancel ha (h.trans (mz F a).symm))

lemma pn {a : K} (ha : a ≠ F.zero) (n : ℕ) : powK F a n ≠ F.zero := by
  induction n with
  | zero => exact Ne.symm F.zero_ne_one
  | succ n ih => exact nz ha ih

lemma pa (F : FieldData K) (a : K) (m n : ℕ) :
    powK F a (m+n) = F.mul (powK F a m) (powK F a n) := by
  induction m with
  | zero => rw [Nat.zero_add, powK, F.one_mul]
  | succ m ih => rw [Nat.succ_add, powK, ih, powK, F.mul_assoc]

lemma swap (F : FieldData K) (a b c d : K) :
    F.mul (F.mul a b) (F.mul c d) = F.mul (F.mul a c) (F.mul b d) := by
  rw [F.mul_assoc, ← F.mul_assoc b, F.mul_comm b c, F.mul_assoc c, F.mul_assoc]

lemma pm (F : FieldData K) (a b : K) (n : ℕ) :
    powK F (F.mul a b) n = F.mul (powK F a n) (powK F b n) := by
  induction n with
  | zero => simp only [powK, F.one_mul]
  | succ n ih => rw [powK, ih, powK, powK, swap]

variable {φ : E → K} {s t : V → K}

lemma scale (hs : IsGlobalSection F G φ s) (a : K) :
    IsGlobalSection F G φ (fun i => F.mul a (s i)) := by
  intro e
  rw [← F.mul_assoc, F.mul_comm (φ e), F.mul_assoc, hs e]

lemma walk (hn : ∀ e, φ e ≠ F.zero) (hs : IsGlobalSection F G φ s)
    (ht : IsGlobalSection F G φ t) {u v : V} (h : EdgePath G u v) :
    s u = t u ↔ s v = t v := by
  induction h with
  | refl => exact Iff.rfl
  | fwd e a b _ ih =>
    subst_vars
    rw [← ih, ← hs e, ← ht e]
    exact ⟨congrArg _, cancel (hn e)⟩
  | bwd e a b _ ih =>
    subst_vars
    rw [← ih, ← hs e, ← ht e]
    exact ⟨cancel (hn e), congrArg _⟩

lemma zeroAt (hn : ∀ e, φ e ≠ F.zero) (hs : IsGlobalSection F G φ s)
    {u v : V} (h : EdgePath G u v) : s u = F.zero ↔ s v = F.zero :=
  walk hn hs (t := fun _ => F.zero) (fun _ => mz F _) h

lemma dep {u : V} (hc : IsConnected G u) (hn : ∀ e, φ e ≠ F.zero)
    (hs : IsGlobalSection F G φ s) (ht : IsGlobalSection F G φ t) :
    ∃ a b, (a ≠ F.zero ∨ b ≠ F.zero) ∧
      ∀ v, F.add (F.mul a (s v)) (F.mul b (t v)) = F.zero := by
  by_cases h : s u = F.zero
  · refine ⟨F.one, F.zero, Or.inl (Ne.symm F.zero_ne_one), fun v => ?_⟩
    rw [F.one_mul, (zeroAt hn hs (hc v)).mp h, F.zero_add, F.mul_comm, mz]
  · refine ⟨F.mul (F.neg F.one) (t u), s u, Or.inr h, fun v => ?_⟩
    have e := (walk hn (scale hs (t u)) (scale ht (s u)) (hc v)).mp
      (F.mul_comm (t u) (s u))
    change F.mul (t u) (s v) = F.mul (s u) (t v) at e
    rw [F.mul_assoc, ← e]
    generalize F.mul (t u) (s v) = x
    rw [F.mul_comm]
    calc
      _ = F.add (F.mul x (F.neg F.one)) (F.mul x F.one) := by
        rw [F.mul_comm x F.one, F.one_mul]
      _ = _ := by rw [← F.left_distrib, F.add_left_neg, mz]

end BundleProof

open BundleProof CycleProof

theorem OMA.solution : type_of% @OMA.S_mo_225703.main := by
  constructor
  · intro V E K F _ G u hc L
    have hn (n : ℕ) (e : E) : tensorPow L n e ≠ F.zero :=
      pn (L.transport_ne_zero e) n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n s t hs ht h v
      exact (walk (hn n) hs ht (hc v)).mp h
    · intro n s t hs ht
      exact dep hc (hn n) hs ht
    · intro n
      have gauge : IsGaugeTrivial F G (tensorPow L n) ↔
          ∃ s, IsGlobalSection F G (tensorPow L n) s ∧ s u ≠ F.zero := by
        constructor
        · rintro ⟨g, hg, gs⟩
          exact ⟨g, gs, hg u⟩
        · rintro ⟨s, hs, h⟩
          exact ⟨s, fun v e => h ((zeroAt (hn n) hs (hc v)).mpr e), hs⟩
      refine ⟨gauge, ?_, ?_⟩
      · intro h c
        obtain ⟨s, hs, z⟩ := gauge.mp h
        refine ⟨_, scale hs (F.mul c (F.inv (s u))), ?_⟩
        rw [F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ z, F.mul_comm, F.one_mul]
      · intro h s hs v
        apply (zeroAt (hn n) hs (hc v)).mp
        by_contra z
        exact h (gauge.mpr ⟨s, hs, z⟩)
    · intro m n s t hs ht e
      dsimp only
      rw [← hs e, ← ht e]
      unfold tensorPow
      rw [pa, swap]
    · rintro ⟨g, hg, gs⟩ n
      refine ⟨fun v => powK F (g v) n, fun v => pn (hg v) n, ?_⟩
      intro e
      unfold tensorPow
      rw [← pm, gs e]
  · intro m hm
    let p : 0 < m := by omega
    refine ⟨?_, equivD p, ?_⟩
    · intro f
      have e := (principal p (cycleLaplacian p f)).mp ⟨f, rfl⟩
      exact ⟨e.1, e.2, ker p f⟩
    · intro D
      exact ⟨_, _, exactR p hm D, exactR p hm (fun i => -D i), rr D⟩
