import OMAStatements.S_oeis_a387031

namespace OMA.A387031

open S_oeis_a387031

private lemma good_coords {k : ℕ} {s : ℕ × ℕ} (h : Good k s) :
    0 < s.1 ∧ 0 < s.2 ∧ s.1 < k ∧ s.2 < k := by
  obtain ⟨ha, hab, he, _⟩ := h
  have hb : 0 < s.2 := ha.trans_le hab
  refine ⟨ha, hb, ?_, ?_⟩
  · by_contra! hk
    have hh := Nat.pow_le_pow_left hk 2
    nlinarith [Nat.mul_pos ha hb]
  · by_contra! hk
    have hh := Nat.pow_le_pow_left hk 2
    nlinarith [Nat.mul_pos ha hb]

/-- adapted from `not_dvd_coord` in proofs/oeis-a386671.lean -/
private lemma good_prime_coords {k p : ℕ} (hp : p.Prime) (hpk : p ∣ k)
    {s : ℕ × ℕ} (hs : Good k s) : ¬ p ∣ s.1 ∧ ¬ p ∣ s.2 := by
  obtain ⟨_, _, hn, hg⟩ := hs
  have hboth : ¬ (p ∣ s.1 ∧ p ∣ s.2) := by
    rintro ⟨ha, hb⟩
    have hh := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hpk
    rw [hg] at hh
    exact hp.not_dvd_one hh
  have hnorm : p ∣ s.1 ^ 2 + s.1 * s.2 + s.2 ^ 2 :=
    hn ▸ dvd_pow hpk two_ne_zero
  constructor
  · intro ha
    have hsum := dvd_add (dvd_pow ha two_ne_zero : p ∣ s.1 ^ 2)
      (Dvd.dvd.mul_right ha s.2)
    exact hboth ⟨ha, hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right hsum).mpr hnorm)⟩
  · intro hb
    have hsum := dvd_add (Dvd.dvd.mul_left hb s.1) (dvd_pow hb two_ne_zero : p ∣ s.2 ^ 2)
    rw [add_assoc] at hnorm
    exact hboth ⟨hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left hsum).mpr hnorm), hb⟩

set_option maxRecDepth 4096 in
private lemma mod_nine_norm :
    ∀ a b : ZMod 9, a ^ 2 + a * b + b ^ 2 = 0 → 3 * a = 0 := by decide

private lemma good_prime_ne_three {k p : ℕ} (hp : p.Prime) (hpk : p ∣ k)
    {s : ℕ × ℕ} (hs : Good k s) : p ≠ 3 := by
  rintro rfl
  have hk : (k : ZMod 9) ^ 2 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (k ^ 2) 9).2 (pow_dvd_pow_of_dvd hpk 2)
  have hn : (s.1 : ZMod 9) ^ 2 + (s.1 : ZMod 9) * s.2 + (s.2 : ZMod 9) ^ 2 = 0 := by
    simpa [map_add, map_mul, map_pow, hk] using
      congrArg (Nat.castRingHom (ZMod 9)) hs.2.2.1
  have ha := (ZMod.natCast_eq_zero_iff (3 * s.1) 9).mp
    (by simpa using mod_nine_norm s.1 s.2 hn)
  exact (good_prime_coords hp hpk hs).1
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) ha)

/-- adapted from `root3_prime` in proofs/mo-425925.lean -/
private lemma good_prime_mod_six {k p : ℕ} (hp : p.Prime) (hpk : p ∣ k)
    {s : ℕ × ℕ} (hs : Good k s) : p % 6 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := s.1
  let b : ZMod p := s.2
  have hb : b ≠ 0 := fun h => (good_prime_coords hp hpk hs).2
    ((ZMod.natCast_eq_zero_iff s.2 p).mp h)
  have hk : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hpk
  have hn : a ^ 2 + a * b + b ^ 2 = 0 := by
    simpa [a, b, map_add, map_mul, map_pow, hk] using
      congrArg (Nat.castRingHom (ZMod p)) hs.2.2.1
  let r := a / b
  have hr : r ^ 2 + r + 1 = 0 := by
    dsimp [r]
    field_simp [hb]
    linear_combination hn
  have hc : r ^ 3 = 1 := by linear_combination (r - 1) * hr
  have hr1 : r ≠ 1 := by
    intro h
    rw [h] at hr
    have h3 : (3 : ZMod p) = 0 := by linear_combination hr
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact good_prime_ne_three hp hpk hs ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  have ho : orderOf r = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hc) with h | h
    · exact (hr1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hr0 : r ≠ 0 := by
    intro h
    simp [h] at hc
  have hd := ZMod.orderOf_dvd_card_sub_one hr0
  rw [ho] at hd
  rcases hp.eq_two_or_odd with h | h
  · subst p
    norm_num at hd
  · have := hp.two_le
    omega

private def det (u v : Vec) : ℤ := u.1 * v.2 - u.2 * v.1

private lemma good_norm {k : ℕ} {s : ℕ × ℕ} (hs : Good k s) :
    normSq (castVec s) = (k : ℤ) ^ 2 := by
  dsimp [normSq, castVec]
  exact_mod_cast hs.2.2.1

private lemma norm_flip (v : Vec) : normSq (S_oeis_a387031.flip v) = normSq v := by
  dsimp [normSq, S_oeis_a387031.flip]
  ring

private lemma det_flip_flip (u v : Vec) : det (S_oeis_a387031.flip u) (S_oeis_a387031.flip v) = -det u v := by
  simp [det, S_oeis_a387031.flip]

private lemma flip_flip (v : Vec) : S_oeis_a387031.flip (S_oeis_a387031.flip v) = v := rfl

/-- adapted from `Qp` in proofs/oeis-a386671.lean -/
private def primePart (k p : ℕ) : ℤ := (p : ℤ) ^ (2 * k.factorization p)

/-- adapted from `Qp_dvd` in proofs/oeis-a386671.lean -/
private lemma primePart_dvd (k p : ℕ) : primePart k p ∣ (k : ℤ) ^ 2 := by
  unfold primePart
  have h : p ^ (2 * k.factorization p) ∣ k ^ 2 := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd k p) 2
  exact_mod_cast h

/-- adapted from `Qp_coprime` in proofs/oeis-a386671.lean -/
private lemma primePart_coprime (k : ℕ) {p : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) : IsCoprime (primePart k p) x := by
  exact IsCoprime.pow_left ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hx)

/-- adapted from `sq_dvd_of_forall` in proofs/oeis-a386671.lean -/
private lemma sq_dvd_of_parts {k : ℕ} (hk : k ≠ 0) (x : ℤ)
    (h : ∀ p ∈ k.primeFactors, primePart k p ∣ x) : (k : ℤ) ^ 2 ∣ x := by
  rw [← Nat.cast_pow, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hj
  by_cases hj0 : j = 0
  · simp [hj0]
  have hpk := hp.dvd_of_dvd_pow ((dvd_pow_self p hj0).trans hj)
  have hjle : j ≤ 2 * k.factorization p := by
    simpa [Nat.factorization_pow] using
      (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hk)).mp hj
  have hQ := h p (Nat.mem_primeFactors.mpr ⟨hp, hpk, hk⟩)
  unfold primePart at hQ
  rw [← Nat.cast_pow, Int.natCast_dvd] at hQ
  exact (pow_dvd_pow p hjle).trans hQ

private lemma good_square_diff {k p : ℕ} (hp : p.Prime) (hpk : p ∣ k)
    {s : ℕ × ℕ} (hs : Good k s) :
    ¬ (p : ℤ) ∣ (castVec s).1 ^ 2 - (castVec s).2 ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := s.1
  let b : ZMod p := s.2
  have hb : b ≠ 0 := fun h => (good_prime_coords hp hpk hs).2
    ((ZMod.natCast_eq_zero_iff s.2 p).mp h)
  have hk : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hpk
  have hn : a ^ 2 + a * b + b ^ 2 = 0 := by
    simpa [a, b, map_add, map_mul, map_pow, hk] using
      congrArg (Nat.castRingHom (ZMod p)) hs.2.2.1
  intro h
  have hab : a ^ 2 = b ^ 2 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    push_cast [castVec] at hz
    exact sub_eq_zero.mp hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with he | he
  · have h3 : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h0
      exact good_prime_ne_three hp hpk hs ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
    rw [he] at hn
    have he' : (3 : ZMod p) * b ^ 2 = 0 := by linear_combination hn
    exact (mul_ne_zero h3 (pow_ne_zero 2 hb)) he'
  · rw [he] at hn
    have he' : b ^ 2 = 0 := by linear_combination hn
    exact (pow_ne_zero 2 hb) he'

/-- Modulo each prime power, one of the two orderings makes the determinant zero.

adapted from `dichotomy` in proofs/oeis-a386671.lean -/
private lemma det_dichotomy {k p : ℕ} (hp : p.Prime) (hpk : p ∣ k)
    {s t : ℕ × ℕ} (hs : Good k s) (ht : Good k t) :
    primePart k p ∣ det (castVec s) (castVec t) ∨
    primePart k p ∣ det (castVec s) (S_oeis_a387031.flip (castVec t)) := by
  let u := castVec s
  let v := castVec t
  have hu := good_norm hs
  have hv := good_norm ht
  have hprod : det u v * det u (S_oeis_a387031.flip v) = (k : ℤ) ^ 2 * (v.1 * v.2 - u.1 * u.2) := by
    change normSq u = _ at hu
    change normSq v = _ at hv
    dsimp [det, S_oeis_a387031.flip, normSq] at *
    linear_combination (v.1 * v.2) * hu - (u.1 * u.2) * hv
  have hQ : primePart k p ∣ det u v * det u (S_oeis_a387031.flip v) := by
    rw [hprod]
    exact Dvd.dvd.mul_right (primePart_dvd k p) _
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hnot : ¬ ((p : ℤ) ∣ det u v ∧ (p : ℤ) ∣ det u (S_oeis_a387031.flip v)) := by
    rintro ⟨h1, h2⟩
    have he : u.1 * det u v + u.2 * det u (S_oeis_a387031.flip v) = (u.1 ^ 2 - u.2 ^ 2) * v.2 := by
      simp [det, S_oeis_a387031.flip]
      ring
    have hh := dvd_add (Dvd.dvd.mul_left h1 u.1) (Dvd.dvd.mul_left h2 u.2)
    rw [he] at hh
    rcases hpZ.dvd_or_dvd hh with h | h
    · exact good_square_diff hp hpk hs h
    · exact (good_prime_coords hp hpk ht).2 (Int.natCast_dvd_natCast.mp h)
  by_cases h : (p : ℤ) ∣ det u v
  · exact Or.inl ((primePart_coprime k hp (fun h' => hnot ⟨h, h'⟩)).dvd_of_dvd_mul_right hQ)
  · exact Or.inr ((primePart_coprime k hp h).dvd_of_dvd_mul_left hQ)

/-- adapted from `trans_lemma` in proofs/oeis-a386671.lean -/
private lemma det_trans {q : ℤ} {u v w : Vec} (hc : IsCoprime q u.2)
    (hv : q ∣ det u v) (hw : q ∣ det u w) : q ∣ det v w := by
  have he : v.2 * det u w - w.2 * det u v = u.2 * det v w := by
    unfold det
    ring
  have h := dvd_sub (Dvd.dvd.mul_left hw v.2) (Dvd.dvd.mul_left hv w.2)
  rw [he] at h
  exact hc.dvd_of_dvd_mul_left h

private lemma eq_of_det_dvd {k : ℕ} {u v : Vec}
    (hu : normSq u = (k : ℤ) ^ 2) (hv : normSq v = (k : ℤ) ^ 2)
    (hu1 : 0 < u.1) (hu2 : 0 < u.2) (hv1 : 0 < v.1) (hv2 : 0 < v.2)
    (hu1k : u.1 < k) (hu2k : u.2 < k) (hv1k : v.1 < k) (hv2k : v.2 < k)
    (hd : (k : ℤ) ^ 2 ∣ det u v) : u = v := by
  have hk : (0 : ℤ) < k := hu1.trans hu1k
  have hlt (a b : ℤ) (ha : a < k) (hb : b < k) (hb0 : 0 < b) :
      a * b < (k : ℤ) ^ 2 := by
    rw [pow_two]
    exact (mul_lt_mul_of_pos_right ha hb0).trans (mul_lt_mul_of_pos_left hb hk)
  have hdet : det u v = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd
    rw [abs_lt]
    unfold det
    constructor <;> linarith [hlt _ _ hu1k hv2k hv2, hlt _ _ hu2k hv1k hv1,
      mul_pos hu1 hv2, mul_pos hu2 hv1]
  have hcross : u.1 * v.2 = u.2 * v.1 := sub_eq_zero.mp hdet
  have hsq : u.1 ^ 2 * (k : ℤ) ^ 2 = v.1 ^ 2 * (k : ℤ) ^ 2 := by
    unfold normSq at hu hv
    linear_combination v.1 ^ 2 * hu - u.1 ^ 2 * hv +
      (u.1 * v.1 + u.1 * v.2 + u.2 * v.1) * hcross
  have h1 := (pow_left_inj₀ hu1.le hv1.le two_ne_zero).mp
    (mul_right_cancel₀ (pow_ne_zero 2 hk.ne') hsq)
  rw [h1] at hcross
  exact Prod.ext h1 (mul_left_cancel₀ hv1.ne' ((mul_comm _ _).trans hcross.symm))

private lemma good_eq_of_det_dvd {k : ℕ} {s t : ℕ × ℕ} (hs : Good k s) (ht : Good k t)
    (hd : (k : ℤ) ^ 2 ∣ det (castVec s) (castVec t) ∨
      (k : ℤ) ^ 2 ∣ det (castVec s) (S_oeis_a387031.flip (castVec t))) : s = t := by
  obtain ⟨hs1, hs2, hs1k, hs2k⟩ := good_coords hs
  obtain ⟨ht1, ht2, ht1k, ht2k⟩ := good_coords ht
  have h1 : (0 : ℤ) < (castVec s).1 := by dsimp [castVec]; exact_mod_cast hs1
  have h2 : (0 : ℤ) < (castVec s).2 := by dsimp [castVec]; exact_mod_cast hs2
  have h3 : (0 : ℤ) < (castVec t).1 := by dsimp [castVec]; exact_mod_cast ht1
  have h4 : (0 : ℤ) < (castVec t).2 := by dsimp [castVec]; exact_mod_cast ht2
  have h5 : (castVec s).1 < (k : ℤ) := by dsimp [castVec]; exact_mod_cast hs1k
  have h6 : (castVec s).2 < (k : ℤ) := by dsimp [castVec]; exact_mod_cast hs2k
  have h7 : (castVec t).1 < (k : ℤ) := by dsimp [castVec]; exact_mod_cast ht1k
  have h8 : (castVec t).2 < (k : ℤ) := by dsimp [castVec]; exact_mod_cast ht2k
  rcases hd with hd | hd
  · have h := eq_of_det_dvd (good_norm hs) (good_norm ht) h1 h2 h3 h4 h5 h6 h7 h8 hd
    exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst h))
      (Int.ofNat_inj.mp (congrArg Prod.snd h))
  · have h := eq_of_det_dvd (good_norm hs) ((norm_flip _).trans (good_norm ht))
      h1 h2 h4 h3 h5 h6 h8 h7 hd
    have hst : s.1 = t.2 := Int.ofNat_inj.mp (congrArg Prod.fst h)
    have hts : s.2 = t.1 := Int.ofNat_inj.mp (congrArg Prod.snd h)
    have hsl := hs.2.1
    have htl := ht.2.1
    exact Prod.ext (by omega : s.1 = t.1) (by omega : s.2 = t.2)

/-- adapted from `congr_of_pattern` in proofs/oeis-a386671.lean -/
private lemma eq_of_pattern {k : ℕ} (hk : k ≠ 0) {s t u : ℕ × ℕ}
    (hs : Good k s) (ht : Good k t) (hu : Good k u)
    (hpattern : (∀ p ∈ k.primeFactors,
        (primePart k p ∣ det (castVec s) (castVec t)) ↔
        (primePart k p ∣ det (castVec s) (castVec u))) ∨
      (∀ p ∈ k.primeFactors,
        (primePart k p ∣ det (castVec s) (castVec t)) ↔
        ¬ (primePart k p ∣ det (castVec s) (castVec u)))) : t = u := by
  apply good_eq_of_det_dvd ht hu
  rcases hpattern with h | h
  · left
    apply sq_dvd_of_parts hk
    intro p hp
    obtain ⟨hp', hpk, _⟩ := Nat.mem_primeFactors.mp hp
    have hc : IsCoprime (primePart k p) (castVec s).2 :=
      primePart_coprime k hp' (fun hd =>
        (good_prime_coords hp' hpk hs).2 (Int.natCast_dvd_natCast.mp hd))
    by_cases ht' : primePart k p ∣ det (castVec s) (castVec t)
    · exact det_trans hc ht' ((h p hp).mp ht')
    · have hu' := mt (h p hp).mpr ht'
      have hd := det_trans hc ((det_dichotomy hp' hpk hs ht).resolve_left ht')
        ((det_dichotomy hp' hpk hs hu).resolve_left hu')
      simpa [det_flip_flip] using hd
  · right
    apply sq_dvd_of_parts hk
    intro p hp
    obtain ⟨hp', hpk, _⟩ := Nat.mem_primeFactors.mp hp
    have hc : IsCoprime (primePart k p) (castVec s).2 :=
      primePart_coprime k hp' (fun hd =>
        (good_prime_coords hp' hpk hs).2 (Int.natCast_dvd_natCast.mp hd))
    by_cases ht' : primePart k p ∣ det (castVec s) (castVec t)
    · exact det_trans hc ht' ((det_dichotomy hp' hpk hs hu).resolve_left ((h p hp).mp ht'))
    · have hu' : primePart k p ∣ det (castVec s) (castVec u) := by
        by_contra hh
        exact ht' ((h p hp).mpr hh)
      have hd := det_trans hc ((det_dichotomy hp' hpk hs ht).resolve_left ht') hu'
      have he := det_flip_flip (castVec t) (S_oeis_a387031.flip (castVec u))
      rw [flip_flip] at he
      rwa [he, dvd_neg] at hd

/-- Comparing each prime to a fixed prime removes the common ambiguity from reflection.

adapted from `OMA.solution` in proofs/oeis-a386671.lean -/
private lemma sector_count {k n : ℕ} (hk : 1 < k) {s : ℕ × ℕ} (hs : Good k s)
    (a : Fin n → ℕ × ℕ) (ha : ∀ i, Good k (a i)) (hinj : Function.Injective a) :
    n ≤ 2 ^ (k.primeFactors.card - 1) := by
  classical
  obtain ⟨p₀, hp₀⟩ := Nat.nonempty_primeFactors.mpr hk
  let Remaining := {p // p ∈ k.primeFactors.erase p₀}
  let pat (i : Fin n) (p : ℕ) := primePart k p ∣ det (castVec s) (castVec (a i))
  let code (i : Fin n) (p : Remaining) : Bool := decide (pat i p.1 ↔ pat i p₀)
  have hi : Function.Injective code := by
    intro i j he
    apply hinj
    apply eq_of_pattern (by omega : k ≠ 0) hs (ha i) (ha j)
    change (∀ p ∈ k.primeFactors, pat i p ↔ pat j p) ∨
      (∀ p ∈ k.primeFactors, pat i p ↔ ¬ pat j p)
    by_cases h₀ : pat i p₀ ↔ pat j p₀
    · left
      intro p hp
      by_cases heq : p = p₀
      · simpa [heq] using h₀
      · have hh := congrFun he ⟨p, Finset.mem_erase.mpr ⟨heq, hp⟩⟩
        simp only [code, decide_eq_decide] at hh
        tauto
    · right
      intro p hp
      by_cases heq : p = p₀
      · subst p
        tauto
      · have hh := congrFun he ⟨p, Finset.mem_erase.mpr ⟨heq, hp⟩⟩
        simp only [code, decide_eq_decide] at hh
        tauto
  have hc := Fintype.card_le_of_injective code hi
  simpa [Remaining, Fintype.card_fun, Finset.card_erase_of_mem hp₀] using hc

private lemma norm_rot (v : Vec) : normSq (rot v) = normSq v := by
  dsimp [normSq, rot]
  ring

private lemma norm_rot_iterate (i : ℕ) (v : Vec) :
    normSq ((rot^[i]) v) = normSq v := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', norm_rot, ih]

private lemma step_norm {k : ℕ} {v : Vec} (hv : Step k v) :
    normSq v = (k : ℤ) ^ 2 := by
  obtain ⟨s, hs, i, rfl | rfl⟩ := hv
  · rw [norm_rot_iterate, good_norm hs]
  · rw [norm_rot_iterate, norm_flip, good_norm hs]

private lemma congr_rot (u : Vec) (i : Fin 6) : Congruent u ((rot^[i.val]) u) :=
  ⟨u, ⟨0, Or.inl rfl⟩, ⟨i, Or.inl rfl⟩⟩

private lemma congr_neg (u : Vec) : Congruent u (-u) := by
  have h : (rot^[3]) u = -u := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply Prod.ext <;> dsimp [rot] <;> ring
  exact h ▸ congr_rot u 3

private lemma congr_symm {u v : Vec} : Congruent u v → Congruent v u := by
  rintro ⟨w, hu, hv⟩
  exact ⟨w, hv, hu⟩

private abbrev E := QuadraticAlgebra ℚ (-1) 1

private instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 1 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg (2 * r - 1)]⟩

private def embed : Vec →+ E where
  toFun v := ⟨v.1, v.2⟩
  map_zero' := rfl
  map_add' u v := by
    ext <;> simp

private lemma embed_inj : Function.Injective embed := by
  intro u v h
  exact Prod.ext (Int.cast_injective (congrArg QuadraticAlgebra.re h))
    (Int.cast_injective (congrArg QuadraticAlgebra.im h))

private lemma embed_norm {k : ℕ} {v : Vec} (h : normSq v = (k : ℤ) ^ 2) :
    embed v * star (embed v) = (k : E) ^ 2 := by
  have hv : ((v.1 : ℤ) : ℚ) ^ 2 + (v.1 : ℚ) * (v.2 : ℚ) + (v.2 : ℚ) ^ 2 =
      (k : ℚ) ^ 2 := by
    unfold normSq at h
    exact_mod_cast h
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  change _ = (algebraMap ℚ E (k : ℚ)) ^ 2
  rw [← map_pow]
  congr 1
  dsimp [QuadraticAlgebra.norm_def, embed]
  linear_combination hv

private abbrev ρ : E := QuadraticAlgebra.omega

private lemma embed_rot (v : Vec) : embed (rot v) = ρ * embed v := by
  rw [show ρ * embed v = ⟨-1 * (v.2 : ℚ), (v.1 : ℚ) + 1 * (v.2 : ℚ)⟩ from
    QuadraticAlgebra.omega_mul_mk _ _]
  apply QuadraticAlgebra.ext <;> simp [rot, embed]

private lemma embed_iterate (i : ℕ) (v : Vec) : embed ((rot^[i]) v) = ρ ^ i * embed v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', embed_rot, ih, pow_succ', mul_assoc]

private lemma rho_sq : ρ ^ 2 = (⟨-1, 1⟩ : E) := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]

private lemma rho_four : ρ ^ 4 = (⟨0, -1⟩ : E) := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, rho_sq, pow_two]
  ext <;> norm_num

private lemma rho_add : ρ ^ 2 + ρ ^ 4 = -1 := by
  rw [rho_sq, rho_four]
  ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private lemma rho_mul : ρ ^ 2 * ρ ^ 4 = 1 := by
  rw [rho_sq, rho_four]
  ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The quotient of two successive displacements in a closed triangle is a nontrivial cube root of unity. -/
private lemma triangle_congr {k : ℕ} (hk : k ≠ 0) {u v w : Vec}
    (hu : normSq u = (k : ℤ) ^ 2) (hv : normSq v = (k : ℤ) ^ 2)
    (hw : normSq w = (k : ℤ) ^ 2) (hs : u + v + w = 0) : Congruent u v := by
  let z := embed u
  let t := embed v
  let K : E := (k : E) ^ 2
  have hK : K ≠ 0 := by
    apply pow_ne_zero
    intro h
    have h' : (k : ℚ) = 0 := congrArg QuadraticAlgebra.re h
    exact hk (by exact_mod_cast h')
  have hz : z * star z = K := embed_norm hu
  have ht : t * star t = K := embed_norm hv
  have hzw : z + t = -embed w := by
    have h : z + t + embed w = 0 := by
      simpa only [map_add, map_zero] using congrArg embed hs
    exact eq_neg_of_add_eq_zero_left h
  have hzt : (z + t) * (star z + star t) = K := by
    rw [← star_add, hzw, star_neg, neg_mul_neg]
    exact embed_norm hw
  have hpoly : K * (z ^ 2 + z * t + t ^ 2) = 0 := by
    linear_combination z * t * hzt - t * (z + t) * hz - z * (z + t) * ht
  have hf : (t - ρ ^ 2 * z) * (t - ρ ^ 4 * z) = 0 := by
    have he := (mul_eq_zero.mp hpoly).resolve_left hK
    linear_combination he - (z * t) * rho_add + z ^ 2 * rho_mul
  rcases mul_eq_zero.mp hf with h | h
  · have he : v = (rot^[2]) u := embed_inj ((sub_eq_zero.mp h).trans (embed_iterate 2 u).symm)
    rw [he]
    exact congr_rot u 2
  · have he : v = (rot^[4]) u := embed_inj ((sub_eq_zero.mp h).trans (embed_iterate 4 u).symm)
    rw [he]
    exact congr_rot u 4

/-- adapted from `key_identity` in proofs/oeis-a386671.lean -/
private lemma key_identity {R : Type} [CommRing R] (z₁ z₂ z₃ w₁ w₂ w₃ K : R)
    (e₁ : z₁ * w₁ = K) (e₂ : z₂ * w₂ = K) (e₃ : z₃ * w₃ = K)
    (e₄ : (z₁ + z₂ + z₃) * (w₁ + w₂ + w₃) = K) :
    K * (z₁ + z₂) * ((z₃ + z₁) * (z₃ + z₂)) = 0 := by
  linear_combination (z₁ * z₂ * (-(z₁ + z₂ + z₃))) * e₃ +
    (z₃ * z₂ * (-(z₁ + z₂ + z₃))) * e₁ +
    (z₃ * z₁ * (-(z₁ + z₂ + z₃))) * e₂ + z₃ * z₁ * z₂ * e₄

/-- adapted from `four_lemma` in proofs/oeis-a386671.lean -/
private lemma quadrilateral_congr {k : ℕ} (hk : k ≠ 0) {u v w x : Vec}
    (hu : normSq u = (k : ℤ) ^ 2) (hv : normSq v = (k : ℤ) ^ 2)
    (hw : normSq w = (k : ℤ) ^ 2) (hx : normSq x = (k : ℤ) ^ 2)
    (hs : u + v + w + x = 0) : Congruent u v ∨ Congruent u w ∨ Congruent v w := by
  let a := embed u
  let b := embed v
  let c := embed w
  let K : E := (k : E) ^ 2
  have hK : K ≠ 0 := by
    apply pow_ne_zero
    intro h
    have h' : (k : ℚ) = 0 := congrArg QuadraticAlgebra.re h
    exact hk (by exact_mod_cast h')
  have he : a + b + c = -embed x := by
    have h : a + b + c + embed x = 0 := by
      simpa only [map_add, map_zero] using congrArg embed hs
    exact eq_neg_of_add_eq_zero_left h
  have hsum : (a + b + c) * (star a + star b + star c) = K := by
    rw [← star_add, ← star_add, he, star_neg, neg_mul_neg]
    exact embed_norm hx
  have h := key_identity a b c (star a) (star b) (star c) K
    (embed_norm hu) (embed_norm hv) (embed_norm hw) hsum
  have opp {s t : Vec} (h : embed t + embed s = 0) : Congruent s t := by
    have : t = -s := embed_inj (by simpa only [map_neg] using eq_neg_of_add_eq_zero_left h)
    rw [this]
    exact congr_neg s
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (opp (by simpa only [add_comm] using (mul_eq_zero.mp h).resolve_left hK))
  · exact Or.inr ((mul_eq_zero.mp h).imp (opp (s := u) (t := w)) (opp (s := v) (t := w)))

private lemma walk_five {k : ℕ} (hk : k ≠ 0) {w : List Vec} (hne : w ≠ [])
    (hstep : ∀ v ∈ w, Step k v) (hpw : w.Pairwise (fun u v => ¬ Congruent u v))
    (hsum : w.sum = 0) : 5 ≤ w.length := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, w⟩⟩⟩⟩⟩
  · exact (hne rfl).elim
  · exfalso
    have ha := step_norm (hstep a (by simp))
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have h0 : (k : ℤ) ^ 2 = 0 := by simpa [hsum, normSq] using ha.symm
    exact (pow_ne_zero 2 (by exact_mod_cast hk : (k : ℤ) ≠ 0)) h0
  · exfalso
    have hpair := (List.pairwise_cons.mp hpw).1 b (by simp)
    have he : b = -a := by
      apply eq_neg_of_add_eq_zero_left
      simpa [add_comm] using hsum
    exact hpair (he ▸ congr_neg a)
  · exfalso
    have ha := step_norm (hstep a (by simp))
    have hb := step_norm (hstep b (by simp))
    have hc := step_norm (hstep c (by simp))
    have hpair := (List.pairwise_cons.mp hpw).1 b (by simp)
    apply hpair (triangle_congr hk ha hb hc ?_)
    simpa [add_assoc] using hsum
  · exfalso
    have ha := step_norm (hstep a (by simp))
    have hb := step_norm (hstep b (by simp))
    have hc := step_norm (hstep c (by simp))
    have hd := step_norm (hstep d (by simp))
    have hclosed : a + b + c + d = 0 := by simpa [add_assoc] using hsum
    rcases quadrilateral_congr hk ha hb hc hd hclosed with h | h | h
    · exact (List.pairwise_cons.mp hpw).1 b (by simp) h
    · exact (List.pairwise_cons.mp hpw).1 c (by simp) h
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c (by simp) h
  · simp

end OMA.A387031

open OMA.A387031 OMA.S_oeis_a387031 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387031.main := by
  classical
  rintro k ⟨w, hw, hstep, hpw, hsum⟩
  obtain ⟨s, hs, _⟩ := hstep (w.head hw) (List.head_mem hw)
  have hgt : 1 < k := lt_of_le_of_lt (good_coords hs).1 (good_coords hs).2.2.1
  refine ⟨?_, fun p hp => ?_⟩
  · have hlen := walk_five (by omega : k ≠ 0) hw hstep hpw hsum
    have hsectors (i : Fin w.length) : ∃ t : ℕ × ℕ, Good k t ∧ Oriented (castVec t) w[i] :=
      hstep w[i] (List.getElem_mem _)
    choose a ha hor using hsectors
    have hinj : Function.Injective a := by
      intro i j he
      by_contra hn
      have hc : Congruent w[i] w[j] := ⟨castVec (a i), hor i, he ▸ hor j⟩
      have hpair := List.pairwise_iff_getElem.mp hpw
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hn) with hij | hji
      · exact hpair i j i.2 j.2 hij hc
      · exact hpair j i j.2 i.2 hji (congr_symm hc)
    have hcount := sector_count hgt hs a ha hinj
    by_contra! h
    have hbound := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : k.primeFactors.card - 1 ≤ 2)
    omega
  · obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact good_prime_mod_six hp' hd hs
