import OMAStatements.S_mo_353169
import Mathlib

open OMA.S_mo_353169
namespace TreeProof

lemma inv (r : ℕ) (v : List ℕ) : flipAt r (flipAt r v) = v := by
  fun_induction flipAt r v <;> simp_all [flipAt]

lemma len (r : ℕ) (v : List ℕ) : (flipAt r v).length = v.length := by
  fun_induction flipAt r v <;> simp_all

lemma small (r : ℕ) (v : List ℕ) (h : v.length ≤ r) : flipAt r v = v := by
  fun_induction flipAt r v <;> simp_all

lemma bounded {q : ℕ} (hq : 2 ≤ q) (r : ℕ) (v : List ℕ)
    (h : ∀ i ∈ v, i < q) : ∀ i ∈ flipAt r v, i < q := by
  fun_induction flipAt r v <;> simp_all <;> omega

lemma valid {q : ℕ} (hq : 2 ≤ q) (r : ℕ) (v : List ℕ)
    (h : IsTreeVertex q v) : IsTreeVertex q (flipAt r v) := by
  fun_induction flipAt r v <;> simp_all [IsTreeVertex] <;>
    first | exact bounded hq _ _ h | omega

lemma extChild (r : ℕ) (v : List ℕ) (c : ℕ) :
    ∃ d, flipAt r (v ++ [c]) = flipAt r v ++ [d] := by
  induction r generalizing v with
  | zero =>
    match v with
    | [] =>
      match c with
      | 0 | 1 | _ + 2 => simp [flipAt]
    | 0 :: _ | 1 :: _ | (_+2) :: _ => simp [flipAt]
  | succ r ih =>
    match v with
    | [] =>
      cases c <;> simp [flipAt, small r [] (by simp)]
    | 0 :: w => simpa [flipAt] using ih w
    | (_+1) :: _ => simp [flipAt]

lemma child {q : ℕ} (hq : 2 ≤ q) (r : ℕ) {u v : List ℕ} :
    IsChild q u v → IsChild q (flipAt r u) (flipAt r v) := by
  rintro ⟨hu,hv,c,rfl⟩
  exact ⟨valid hq _ _ hu, valid hq _ _ hv, extChild r u c⟩

lemma moved (r : ℕ) : flipAt r (List.replicate r 0 ++ [0]) ≠
    List.replicate r 0 ++ [0] := by
  induction r <;> simp_all [List.replicate_succ, flipAt]

lemma zeroes (r : ℕ) (ξ : ℕ → ℕ) (h : ξ 0 ≠ 0) :
    allZeroBefore (r+1) ξ = false := by
  induction r <;> simp_all [allZeroBefore]

lemma fixed {r : ℕ} (hr : 1 ≤ r) (ξ : ℕ → ℕ) (h : ξ 0 ≠ 0) :
    flipEnd r ξ = ξ := by
  cases r with
  | zero => omega
  | succ r => funext i; simp [flipEnd, zeroes r ξ h]

lemma zeros (r : ℕ) : allZeroBefore r (fun _ => 0) = true := by
  induction r <;> simp_all [allZeroBefore]

lemma system (a b c d e f g h i x y z : ℤ)
    (hd : a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g) ≠ 0)
    (u : a*x+b*y+c*z = 0) (v : d*x+e*y+f*z = 0) (w : g*x+h*y+i*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ hd <;> rw [mul_zero]
  · linear_combination (e*i-f*h)*u + (c*h-b*i)*v + (b*f-c*e)*w
  · linear_combination (f*g-d*i)*u + (a*i-c*g)*v + (c*d-a*f)*w
  · linear_combination (d*h-e*g)*u + (b*g-a*h)*v + (a*e-b*d)*w

lemma rigid (M : IntMat2) (hd : intMat2Det M ≠ 0) (P Q R : P1Pt)
    (pq : ¬ P1Eq P Q) (pr : ¬ P1Eq P R) (qr : ¬ P1Eq Q R)
    (u : P1Eq (pgl2Act M P) P) (v : P1Eq (pgl2Act M Q) Q)
    (w : P1Eq (pgl2Act M R) R) :
    (M.2.1 = 0 ∧ M.2.2.1 = 0 ∧ M.1 = M.2.2.2 ∧ M.1 ≠ 0) ∧
      ∀ X : P1Pt, P1Eq (pgl2Act M X) X := by
  have eqn (X : P1Pt) (t : P1Eq (pgl2Act M X) X) :
      X.1^2 * (-M.2.2.1) + X.1*X.2*(M.1-M.2.2.2) + X.2^2*M.2.1 = 0 := by
    simp only [P1Eq, pgl2Act] at t
    linear_combination t
  obtain ⟨hc,ha,hb⟩ := system _ _ _ _ _ _ _ _ _ _ _ _ (by
    convert (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (show P.1*Q.2 ≠ Q.1*P.2 from pq))
      (sub_ne_zero.mpr (show P.1*R.2 ≠ R.1*P.2 from pr)))
      (sub_ne_zero.mpr (show Q.1*R.2 ≠ R.1*Q.2 from qr))) using 1
    ring) (eqn P u) (eqn Q v) (eqn R w)
  rw [neg_eq_zero] at hc
  rw [sub_eq_zero] at ha
  refine ⟨⟨hb,hc,ha,fun h => hd (by simp [intMat2Det,h,hb])⟩,?_⟩
  intro X
  simp [P1Eq,pgl2Act,hb,hc,ha]
  ring

lemma appendV (q : ℕ) (u : List ℕ) (c : ℕ) (h : u ≠ []) :
    IsTreeVertex q (u ++ [c]) ↔ IsTreeVertex q u ∧ c < q := by
  cases u <;> simp_all [IsTreeVertex, and_assoc, or_imp, forall_and]

lemma mem (q r : ℕ) (v : List ℕ) :
    v ∈ sphereVerts q r ↔ IsTreeVertex q v ∧ v.length = r := by
  induction r generalizing v with
  | zero => cases v <;> simp [sphereVerts, IsTreeVertex]
  | succ r ih =>
    cases r with
    | zero =>
      cases v with
      | nil => simp [sphereVerts]
      | cons a t => cases t <;> simp [sphereVerts, IsTreeVertex]
    | succ r =>
      simp only [sphereVerts, List.mem_flatMap, List.mem_map, List.mem_range, ih]
      constructor
      · rintro ⟨u,⟨hu,hl⟩,c,hc,rfl⟩
        exact ⟨(appendV q u c (by intro e; simp [e] at hl)).mpr ⟨hu,hc⟩, by simp [hl]⟩
      · rintro ⟨hv,hl⟩
        cases v using List.reverseRecOn with
        | nil => simp at hl
        | append_singleton u c =>
          simp at hl
          rw [appendV q u c (by intro e; simp [e] at hl)] at hv
          exact ⟨u,⟨hv.1,hl⟩,c,hv.2,rfl⟩

lemma count (q r : ℕ) (h : 1 ≤ r) :
    (sphereVerts q r).length = (q+1) * q^(r-1) := by
  cases r with
  | zero => omega
  | succ r =>
    induction r with
    | zero => simp [sphereVerts]
    | succ r ih =>
      have aux (l : List (List ℕ)) :
          (l.flatMap fun v => (List.range q).map fun c => v ++ [c]).length =
            l.length * q := by
        induction l <;> simp_all [Nat.add_mul, Nat.add_comm]
      rw [sphereVerts, aux, ih (by omega)]
      simp [pow_succ, mul_assoc]

lemma fact (n : ℕ) : natFact n = n.factorial := by
  induction n <;> simp_all [natFact, Nat.factorial]

lemma gap (p r : ℕ) (hp : 2 ≤ p) (hr : 2 ≤ r) :
    p^3 < (natFact p)^(sphereVerts p r).length := by
  rw [count p r (by omega), fact]
  have h : p^1 ≤ p^(r-1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at h
  have he : 3 < (p+1)*p^(r-1) := by nlinarith
  exact lt_of_lt_of_le (pow_lt_pow_right₀ (by omega : 1 < p) he)
    (Nat.pow_le_pow_left (Nat.self_le_factorial p) _)

lemma gapOne (p : ℕ) (hp : 5 ≤ p) :
    p * (p*p-1) < natFact (p+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [fact, Nat.add_comm 5 n, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ]
  have h : 1 < (n+3).factorial := lt_of_lt_of_le (by omega : 1 < n+3)
    (Nat.self_le_factorial _)
  rw [show (n+5)*(n+5)-1 = (n+6)*(n+4) by
    apply Nat.sub_eq_of_eq_add; ring]
  calc
    _ = (n+6)*((n+5)*((n+4)*1)) := by ring
    _ < _ := by gcongr

lemma conv (p : ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    (seriesMul p f g n : ZMod p) =
      ∑ i ∈ Finset.range (n+1), (f i : ZMod p) * g (n-i) := by
  unfold seriesMul
  rw [ZMod.intCast_mod]
  generalize n + 1 = l
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp [ih]

lemma mult (p k : ℕ) (hk : 2 ≤ k) (f g : ℕ → ℤ) :
    SeriesEqMod p (k+1) (seriesSubst p k 1 (seriesMul p f g))
      (seriesMul p (seriesSubst p k 1 f) (seriesSubst p k 1 g)) := by
  intro n hn
  rw [← ZMod.intCast_eq_intCast_iff', conv]
  by_cases e : n = k
  · subst n
    have H (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        (seriesSubst p k 1 f i : ZMod p) * seriesSubst p k 1 g (k-i) =
        (f i : ZMod p) * g (k-i) + (if i = 0 then (f 0 : ZMod p)*g 1 else 0)
          + (if i = k then (f 1 : ZMod p)*g 0 else 0) := by
      rw [Finset.mem_range] at hi
      by_cases a : i = 0
      · subst i
        simp [seriesSubst, ZMod.intCast_mod, show 0 ≠ k by omega, mul_add]
      by_cases b : i = k
      · subst i
        simp [seriesSubst, ZMod.intCast_mod, show 0 ≠ k by omega, a, add_mul]
      simp [seriesSubst, ZMod.intCast_mod, a, b, show k-i ≠ k by omega]
    rw [Finset.sum_congr rfl H, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [seriesSubst, ZMod.intCast_mod, conv, Finset.sum_range_succ]
    <;> ring
  · simp only [seriesSubst, if_neg e, ZMod.intCast_mod, conv]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp [show i ≠ k by omega, show n-i ≠ k by omega]

end TreeProof

open TreeProof

theorem OMA.solution : type_of% @OMA.S_mo_353169.main := by
  refine ⟨?_, rigid, mem, count, gap, gapOne, ?_, ?_⟩
  · intro q r hq hr
    refine ⟨TreeProof.inv r, fun v => congrArg (· % 2) (len r v), valid hq r,
      ?_, small r, ⟨?_, moved r⟩, ?_⟩
    · have h (u v : List ℕ) : IsAdj q u v → IsAdj q (flipAt r u) (flipAt r v) :=
        Or.imp (child hq r) (child hq r)
      intro u v
      exact ⟨h u v, fun a => by simpa only [TreeProof.inv] using h _ _ a⟩
    · cases r with
      | zero => omega
      | succ r =>
        simp [List.replicate_succ, IsTreeVertex, List.mem_replicate]
        <;> grind
    · refine ⟨fun _ => 1, fun i => if i = 0 then 1 else 0,
        fun i => if i = 0 then 2 else 0, fun _ => 0, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, fixed hr _ (by decide), fixed hr _ (by decide),
        fixed hr _ (by decide), ?_⟩
      · exact ⟨by dsimp; omega, fun _ _ => hq⟩
      · constructor
        · simp; omega
        · intro i hi; dsimp; split <;> omega
      · constructor
        · simp; omega
        · intro i hi; dsimp; split <;> omega
      · exact ⟨by dsimp; omega, fun _ _ => by dsimp; omega⟩
      · intro h; exact absurd (congrFun h 1) (by decide)
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h
        have a := congrFun h r
        simp [flipEnd, zeros] at a
  · intro σ h0 h1 ha hm x
    let F : ℚ →+* ℚ := ⟨⟨⟨σ,h1⟩,hm⟩,h0,ha⟩
    change F x = x
    simpa only [Rat.cast_id] using map_ratCast F x
  · intro p k hp hk
    refine ⟨?_, mult p k hk, ?_, ?_, ?_⟩
    · intro f g n hn
      rw [← ZMod.intCast_eq_intCast_iff']
      by_cases h : n = k <;> simp [seriesSubst, seriesAdd, h, ZMod.intCast_mod] <;> ring
    · intro f
      constructor <;> intro n hn <;> rw [← ZMod.intCast_eq_intCast_iff'] <;>
        by_cases h : n = k <;>
        simp [seriesSubst, h, show 1 ≠ k by omega, ZMod.intCast_mod] <;> ring
    · intro f n hn
      simp [seriesSubst, hn.ne]
    · intro h
      have a := h k (by omega)
      simp [seriesSubst, seriesT, show k ≠ 1 by omega,
        Int.emod_eq_of_lt (by decide : (0 : ℤ) ≤ 1) (show (1 : ℤ) < p by omega)] at a
