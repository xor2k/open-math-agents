import OMAStatements.S_mo_431773
import Mathlib.NumberTheory.PrimesCongruentOne

open Finset
namespace Sel

variable {p : ℕ} [Fact p.Prime]

private lemma count (h2 : (2 : ZMod p) ≠ 0) (a : ZMod p) (ha : a ≠ 0) :
    ∃ x : ZMod p, x^4 + a = 0 ∨ ¬ IsSquare (x^4 + a) := by
  by_contra! h
  have H (t : ZMod p) : ∃ y, IsSquare t → t^2 + a = y^2 := by
    by_cases ht : IsSquare t
    · obtain ⟨x, rfl⟩ := ht
      obtain ⟨y, hy⟩ := (h x).2
      exact ⟨y, fun _ => by linear_combination hy⟩
    exact ⟨0, fun e => (ht e).elim⟩
  choose y hy using H
  let f (x : ZMod p) := if x.val ≤ (-x).val then y (x^2) else -y (x^2)
  have hf (x : ZMod p) : f x ^ 2 = x^4 + a := by
    have e := hy (x^2) (IsSquare.sq x)
    unfold f
    split <;> linear_combination -e
  let g (x : ZMod p) := f x + x^2
  have hg (x : ZMod p) : g x * (f x - x^2) = a := by
    unfold g
    linear_combination hf x
  have hn (x : ZMod p) : g x ≠ 0 := left_ne_zero_of_mul (by rw [hg]; exact ha)
  have hi : Function.Injective g := by
    intro x z e
    have d := hg x
    rw [e, ← hg z] at d
    have l := mul_left_cancel₀ (hn z) d
    unfold g at e
    have r : x^2 = z^2 := mul_left_cancel₀ h2 (by linear_combination e - l)
    have s : f x = f z := by linear_combination e - r
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp r with eq | eq
    · exact eq
    subst x
    by_contra ne
    have nv : (-z).val ≠ z.val := fun he => ne (ZMod.val_injective p he)
    have yz : y (z^2) ≠ 0 := by
      intro ez
      apply (h z).1
      rw [← hf]
      simp [f, ez]
    unfold f at s
    rw [neg_neg, neg_sq] at s
    split at s <;> split at s
    · omega
    · exact yz (mul_left_cancel₀ h2 (by linear_combination s))
    · exact yz (mul_left_cancel₀ h2 (by linear_combination -s))
    · omega
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hi 0
  exact hn x hx

private lemma nonsq {x y : ZMod p} (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) :
    IsSquare (x*y) := by
  have nx : x ≠ 0 := fun h => hx (h ▸ IsSquare.zero)
  have ny : y ≠ 0 := fun h => hy (h ▸ IsSquare.zero)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero nx ny), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr hx,
    quadraticChar_neg_one_iff_not_isSquare.mpr hy]
  norm_num

private lemma liftOdd (a b c : ℤ) (x : ZMod p)
    (hx : (a : ZMod p)*x^4 + b*x^2 + c = 0)
    (hd : 4*(a : ZMod p)*x^3 + 2*b*x ≠ 0) (k : ℕ) :
    ∃ z : ℤ, (p : ℤ)^k ∣ a*z^4 + b*z^2 + c := by
  suffices ∀ n : ℕ, ∃ z : ℤ, (z : ZMod p) = x ∧
      (p : ℤ)^(n+1) ∣ a*z^4 + b*z^2 + c by
    obtain ⟨z, _, hz⟩ := this k
    exact ⟨z, dvd_trans (pow_dvd_pow _ (by omega)) hz⟩
  intro n
  induction n with
  | zero =>
    refine ⟨x.val, by simp, ?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa using hx
  | succ n ih =>
    obtain ⟨z, hz, q, hq⟩ := ih
    let t : ℤ := (- (q : ZMod p) / (4*(a : ZMod p)*x^3 + 2*b*x)).val
    let w := z + (p : ℤ)^(n+1)*t
    have hw : (w : ZMod p) = x := by simp [w, hz]
    refine ⟨w, hw, ?_⟩
    have he : a*w^4 + b*w^2 + c = (p : ℤ)^(n+1) *
        (q + t * ((w+z)*(a*(w^2+z^2)+b))) := by
      unfold w
      linear_combination hq
    rw [he, pow_succ _ (n+1)]
    apply mul_dvd_mul_left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw, hz, show (t : ZMod p) = - (q : ZMod p) /
        (4*(a : ZMod p)*x^3 + 2*b*x) by simp [t]]
    rw [show (x+x)*((a : ZMod p)*(x^2+x^2)+b) =
        4*(a : ZMod p)*x^3 + 2*b*x by ring, div_mul_cancel₀ _ hd, add_neg_cancel]

private lemma liftTwo (b : ℤ) (hb : 8 ∣ 1 - b) (k : ℕ) :
    ∃ z : ℤ, 2^k ∣ z^2 - b := by
  suffices ∀ n : ℕ, ∃ z : ℤ, (∃ l, z = 1 + 2*l) ∧ 2^(n+3) ∣ z^2 - b by
    obtain ⟨z, _, hz⟩ := this k
    exact ⟨z, dvd_trans (pow_dvd_pow _ (by omega)) hz⟩
  intro n
  induction n with
  | zero => exact ⟨1, ⟨0, by norm_num⟩, by norm_num; exact hb⟩
  | succ n ih =>
    obtain ⟨z, ⟨l, hl⟩, q, hq⟩ := ih
    subst z
    refine ⟨1+2*l-2^(n+2)*q, ⟨l-2^(n+1)*q, by ring⟩, 2^n*q^2-l*q, ?_⟩
    linear_combination hq

private lemma localOdd (b c : ℤ) (h2 : (2 : ZMod p) ≠ 0)
    (hc : (b : ZMod p) = 0 → p % 4 = 1 ∧ (c : ZMod p) ≠ 0 ∧ IsSquare (c : ZMod p))
    (hb : (c : ZMod p) = 0 → IsSquare (b : ZMod p)) (k : ℕ) :
    ∃ u v w : ℤ, (u = 1 ∨ v = 1) ∧
      (p : ℤ)^k ∣ w^2 - b*(u^4 + 4*c^2*v^4) := by
  by_cases easy : IsSquare (b : ZMod p) ∧ (b : ZMod p) ≠ 0
  · obtain ⟨⟨x, hx⟩, hn⟩ := easy
    have nx : x ≠ 0 := left_ne_zero_of_mul (hx ▸ hn)
    obtain ⟨z, hz⟩ := liftOdd (p := p) 0 1 (-b) x
      (by push_cast; rw [hx]; ring) (by simpa using mul_ne_zero h2 nx) k
    exact ⟨1, 0, z, .inl rfl, by simpa [sub_eq_add_neg] using hz⟩
  have nc : (c : ZMod p) ≠ 0 := by
    intro e
    by_cases h : (b : ZMod p) = 0
    · exact (hc h).2.1 e
    exact easy ⟨hb e, h⟩
  have na : 4*(c : ZMod p)^2 ≠ 0 :=
    mul_ne_zero (by convert pow_ne_zero 2 h2 using 1; ring) (pow_ne_zero _ nc)
  have ex : ∃ x : ZMod p, x^4 + 4*(c : ZMod p)^2 = 0 ∨
      (¬ IsSquare (b : ZMod p) ∧ ¬ IsSquare (x^4 + 4*(c : ZMod p)^2)) := by
    by_cases h : (b : ZMod p) = 0
    · obtain ⟨hm, _, y, hy⟩ := hc h
      obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
      refine ⟨(1+i)*y, .inl ?_⟩
      rw [hy]
      linear_combination -(i^2+4*i+5)*y^4*hi
    obtain ⟨x, e⟩ := count h2 _ na
    exact ⟨x, e.imp_right fun he => ⟨fun hs => easy ⟨hs, h⟩, he⟩⟩
  obtain ⟨x, he | ⟨hn, hs⟩⟩ := ex
  · have nx : x ≠ 0 := by intro e; subst x; simp [na] at he
    obtain ⟨z, hz⟩ := liftOdd (p := p) 1 0 (4*c^2) x
      (by simpa using he)
      (by simpa using mul_ne_zero (left_ne_zero_of_mul na) (pow_ne_zero 3 nx)) k
    refine ⟨z, 1, 0, .inr rfl, ?_⟩
    simpa using dvd_neg.mpr (dvd_mul_of_dvd_right hz b)
  · obtain ⟨y, hy⟩ := nonsq hn hs
    have ny : y ≠ 0 := left_ne_zero_of_mul (by
      rw [← hy]
      exact mul_ne_zero (fun e => hn (e ▸ IsSquare.zero)) (fun e => hs (e ▸ IsSquare.zero)))
    obtain ⟨z, hz⟩ := liftOdd (p := p) 0 1 (- (b*((x.val : ℤ)^4+4*c^2))) y
      (by simp [hy, sq y])
      (by simpa using mul_ne_zero h2 ny) k
    exact ⟨x.val, 1, z, .inr rfl, by simpa [sub_eq_add_neg] using hz⟩

private def P (s : Finset ℕ) := ∏ q ∈ s, q

omit [Fact p.Prime] in
private lemma member {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q)
    (hp : Nat.Prime p) (h : p ∣ P s) : p ∈ s := by
  obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q)).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hd]

private lemma sf {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) : Squarefree (P s) := by
  induction s using Finset.induction_on with
  | empty => simp [P]
  | @insert a s ha ih =>
    have h := hs a (mem_insert_self _ _)
    have t : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    rw [show P (insert a s) = a * P s by simp [P, ha], Nat.squarefree_mul_iff]
    exact ⟨h.coprime_iff_not_dvd.mpr (fun d => ha (member t h d)), h.prime.squarefree, ih t⟩

private def Good (s : Finset ℕ) :=
  (∀ q ∈ s, Nat.Prime q) ∧ (∀ q ∈ s, q ≡ 1 [MOD 8]) ∧
  ∀ q ∈ s, ∀ r ∈ s, q ≠ r → IsSquare (r : ZMod q)

private lemma four {q : ℕ} (h : q ≡ 1 [MOD 8]) : q % 4 = 1 :=
  Nat.ModEq.of_dvd (by decide : 4 ∣ 8) h

private lemma build (n : ℕ) : ∃ s : Finset ℕ, s.card = n ∧ Good s := by
  induction n with
  | zero => exact ⟨∅, by simp [Good]⟩
  | succ n ih =>
    obtain ⟨s, hn, hs, hm, hr⟩ := ih
    obtain ⟨l, hl, hgt, he⟩ := Nat.exists_prime_gt_modEq_one 2
      (mul_ne_zero (by decide : (8 : ℕ) ≠ 0) (sf hs).ne_zero)
    have h8 := Nat.ModEq.of_dvd (dvd_mul_right 8 (P s)) he
    have e (q) (hq : q ∈ s) : (l : ZMod q) = 1 := by
      have hd : q ∣ P s := dvd_prod_of_mem (fun i => i) hq
      simpa using (ZMod.natCast_eq_natCast_iff l 1 q).mpr
        (he.of_dvd (dvd_mul_of_dvd_right hd 8))
    have no : l ∉ s := by
      intro h
      have : Fact l.Prime := ⟨hl⟩
      simpa using e l h
    refine ⟨insert l s, by simp [no, hn], ?_, ?_, ?_⟩
    · simpa using And.intro hl hs
    · simpa using And.intro h8 hm
    intro q hq r hr' ne
    rcases mem_insert.mp hq with rfl | hq <;> rcases mem_insert.mp hr' with rfl | hr'
    · exact (ne rfl).elim
    · have : Fact q.Prime := ⟨hl⟩
      have : Fact r.Prime := ⟨hs r hr'⟩
      have h4 := four (hm r hr')
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (four h8) (by omega : r ≠ 2),
        e r hr']
      exact IsSquare.one
    · rw [e q (by assumption)]
      exact IsSquare.one
    · exact hr q hq r hr' ne

private lemma sel {s t : Finset ℕ} (hs : Good s) (ht : t ⊆ s) :
    OMA.S_mo_431773.IsInTwoIsogenySelmer (P s) (P t) := by
  have hp := hs.1
  have hp' {r : Finset ℕ} (hr : r ⊆ s) : ∀ q ∈ r, Nat.Prime q :=
    fun q h => hp q (hr h)
  have ht' : s \ t ⊆ s := sdiff_subset
  have pos := Nat.pos_of_ne_zero (sf (hp' ht)).ne_zero
  refine ⟨by exact_mod_cast pos, ?_⟩
  intro l hl k
  have : Fact l.Prime := ⟨hl⟩
  have nd : ¬ (l : ℤ) ∣ 1 := by exact_mod_cast hl.not_dvd_one
  by_cases h : l = 2
  · subst l
    have e : P t ≡ 1 [MOD 8] := prod_induction _ (fun x => x ≡ 1 [MOD 8])
      (fun a b ha hb => by simpa using ha.mul hb) (Nat.ModEq.refl 1)
      (fun q hq => hs.2.1 q (ht hq))
    obtain ⟨z, hz⟩ := liftTwo (P t) (by simpa using e.dvd) k
    refine ⟨1, 0, z, fun he => nd he.1, ?_⟩
    convert dvd_mul_of_dvd_right hz (P t : ℤ) using 1 <;> first | rfl | push_cast; ring
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using he)
    exact h ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hd)
  have mem {r : Finset ℕ} (hr : r ⊆ s) (e : ((P r : ℤ) : ZMod l) = 0) : l ∈ r :=
    member (hp' hr) hl ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using e))
  have square {r : Finset ℕ} (hr : r ⊆ s) (ls : l ∈ s) (lr : l ∉ r) :
      IsSquare ((P r : ℤ) : ZMod l) := by
    rw [Int.cast_natCast]; simp only [P, Nat.cast_prod]
    exact prod_induction _ IsSquare (fun _ _ ha hb => ha.mul hb) IsSquare.one
      (fun q hq => hs.2.2 l ls q (hr hq) (fun e => lr (e.symm ▸ hq)))
  obtain ⟨u, v, w, huv, hw⟩ := localOdd (P t) (P (s \ t)) h2
    (fun e => by
      have lt := mem ht e
      have ne : l ∉ s \ t := fun he => (mem_sdiff.mp he).2 lt
      exact ⟨four (hs.2.1 l (ht lt)), fun he => ne (mem ht' he), square ht' (ht lt) ne⟩)
    (fun e => by
      obtain ⟨a, b⟩ := mem_sdiff.mp (mem ht' e)
      exact square ht a b) k
  refine ⟨u, v, w, ?_, ?_⟩
  · rcases huv with rfl | rfl
    · exact fun he => nd he.1
    · exact fun he => nd he.2
  have eq : P s = P (s \ t) * P t := (prod_sdiff ht).symm
  rw [eq, Nat.cast_mul]
  convert dvd_mul_of_dvd_right hw (P t : ℤ) using 1
  all_goals first | rfl | ring

private lemma unique {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    {m : ℤ} (e : (a : ℤ)*b = m^2) : a = b := by
  have eq : a*b = m.natAbs^2 := by simpa [Int.natAbs_mul] using congrArg Int.natAbs e
  have aux {x y : ℕ} (hx : Squarefree x) (h : x*y = m.natAbs^2) : x ∣ y := by
    have hd := (hx.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      (show x ∣ m.natAbs^2 by rw [← h]; exact dvd_mul_right _ _)
    obtain ⟨z, hz⟩ := hd
    rw [hz] at h
    exact ⟨z^2, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx.ne_zero)
      (by rw [h]; ring)⟩
  exact Nat.dvd_antisymm (aux ha eq) (aux hb (by rw [mul_comm, eq]))

end Sel

open Sel

theorem OMA.solution : type_of% @OMA.S_mo_431773.main := by
  intro n
  obtain ⟨s, hn, hs⟩ := build n
  have hp {t : Finset ℕ} (ht : t ⊆ s) : ∀ q ∈ t, Nat.Prime q :=
    fun q h => hs.1 q (ht h)
  let f (t : Finset ℕ) : ℤ := P t
  refine ⟨P s, sf hs.1, Nat.pos_of_ne_zero (sf hs.1).ne_zero,
    s.powerset.image f, ?_, ?_, ?_, ?_⟩
  · have hi : Set.InjOn f (↑s.powerset) := by
      intro a ha b hb he
      have e : P a = P b := Int.ofNat_injective he
      exact (Nat.primeFactors_prod (hp (mem_powerset.mp ha))).symm.trans
        ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (hp (mem_powerset.mp hb))))
    rw [card_image_of_injOn hi, card_powerset, hn]
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    exact sel hs (mem_powerset.mp ht)
  · intro a ha b hb ne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    rintro ⟨m, hm⟩
    exact ne (congrArg Int.ofNat (Sel.unique (sf (hp (mem_powerset.mp hu)))
      (sf (hp (mem_powerset.mp hv))) hm))
  · intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    have hu' := mem_powerset.mp hu
    have hv' := mem_powerset.mp hv
    have hi : u ∩ v ⊆ u ∪ v := inter_subset_left.trans subset_union_left
    refine ⟨f ((u ∪ v) \ (u ∩ v)), mem_image_of_mem f (mem_powerset.mpr
      (sdiff_subset.trans (union_subset hu' hv'))), P (u ∩ v), ?_, ?_⟩
    · exact_mod_cast (sf (hp (inter_subset_left.trans hu'))).ne_zero
    unfold f
    have e : P (u ∪ v) * P (u ∩ v) = P u * P v := prod_union_inter
    have d : P ((u ∪ v) \ (u ∩ v)) * P (u ∩ v) = P (u ∪ v) := prod_sdiff hi
    rw [← d, mul_assoc, ← sq] at e
    exact_mod_cast e.symm
