import OMAStatements.S_oeis_a045831

open OMA.S_oeis_a045831

namespace OMA

private abbrev ZTriple := ℤ × ℤ × ℤ
private abbrev NTriple := ℕ × ℕ × ℕ

private def coords (p : ZTriple) : Fin 3 → ℤ := ![p.1, p.2.1, p.2.2]

private theorem coords_injective : Function.Injective coords := by
  intro p q h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

/-- The residue of a coordinate modulo 4, with residues 1 and 3 identified. -/
private def residueClass (x : ℤ) : Fin 3 :=
  ⟨if x % 4 = 3 then 1 else (x % 4).toNat, by split <;> omega⟩

private theorem residueClass_zero (x : ℤ) : residueClass x = 0 ↔ x % 4 = 0 := by
  rw [← Fin.val_inj]
  change (if x % 4 = 3 then 1 else (x % 4).toNat) = 0 ↔ x % 4 = 0
  split <;> omega

private theorem residueClass_one (x : ℤ) :
    residueClass x = 1 ↔ x % 4 = 1 ∨ x % 4 = 3 := by
  rw [← Fin.val_inj]
  change (if x % 4 = 3 then 1 else (x % 4).toNat) = 1 ↔ x % 4 = 1 ∨ x % 4 = 3
  split <;> omega

private theorem residueClass_two (x : ℤ) : residueClass x = 2 ↔ x % 4 = 2 := by
  rw [← Fin.val_inj]
  change (if x % 4 = 3 then 1 else (x % 4).toNat) = 2 ↔ x % 4 = 2
  split <;> omega

private theorem pairAllowed_iff_classes (x y : ℤ) :
    pairAllowed x y ↔ residueClass x ≠ residueClass y := by
  rw [pairAllowed, Int.add_emod, Int.sub_emod]
  simp only [residueClass, ne_eq, Fin.mk.injEq]
  have hx₀ : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have hx₄ : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  have hy₀ : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
  have hy₄ : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  generalize x % 4 = r at *
  generalize y % 4 = s at *
  interval_cases r <;> interval_cases s <;> decide

private def classes (p : ZTriple) : Fin 3 → Fin 3 := fun i => residueClass (coords p i)

private theorem vertex_iff_injective (p : ZTriple) :
    sodaliteVertex p ↔ Function.Injective (classes p) := by
  simp only [sodaliteVertex, pairAllowed_iff_classes]
  constructor
  · rintro ⟨hxy, hyz, hzx⟩ i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (hxy hij).elim
      | exact (hyz hij).elim
      | exact (hzx hij).elim
      | exact (hxy hij.symm).elim
      | exact (hyz hij.symm).elim
      | exact (hzx hij.symm).elim
  · intro h
    exact ⟨fun hxy => (by decide : (0 : Fin 3) ≠ 1) (@h 0 1 hxy),
      fun hyz => (by decide : (1 : Fin 3) ≠ 2) (@h 1 2 hyz),
      fun hzx => (by decide : (2 : Fin 3) ≠ 0) (@h 2 0 hzx)⟩

private theorem classes_eq_id (p : ZTriple) : classes p = id ↔
    p.1 % 4 = 0 ∧ (p.2.1 % 4 = 1 ∨ p.2.1 % 4 = 3) ∧ p.2.2 % 4 = 2 := by
  constructor
  · intro h
    exact ⟨(residueClass_zero _).mp (congrFun h 0),
      (residueClass_one _).mp (congrFun h 1), (residueClass_two _).mp (congrFun h 2)⟩
  · rintro ⟨hz, hx, hy⟩
    funext i
    fin_cases i
    · exact (residueClass_zero _).mpr hz
    · exact (residueClass_one _).mpr hx
    · exact (residueClass_two _).mpr hy

private def normSq (p : ZTriple) : ℤ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

private def permute (σ : Equiv.Perm (Fin 3)) (p : ZTriple) : ZTriple :=
  (coords p (σ 0), coords p (σ 1), coords p (σ 2))

private theorem coords_permute (σ : Equiv.Perm (Fin 3)) (p : ZTriple) (i : Fin 3) :
    coords (permute σ p) i = coords p (σ i) := by
  fin_cases i <;> rfl

private theorem classes_permute (σ : Equiv.Perm (Fin 3)) (p : ZTriple) :
    classes (permute σ p) = classes p ∘ σ := by
  funext i
  simp only [classes, coords_permute, Function.comp_apply]

private theorem permute_inv (σ : Equiv.Perm (Fin 3)) (p : ZTriple) :
    permute σ.symm (permute σ p) = p := by
  apply coords_injective
  funext i
  rw [coords_permute, coords_permute, σ.apply_symm_apply]

private theorem normSq_permute (σ : Equiv.Perm (Fin 3)) (p : ZTriple) :
    normSq (permute σ p) = normSq p := by
  have hsum (q : ZTriple) : normSq q = ∑ i : Fin 3, coords q i ^ 2 := by
    simp [normSq, Fin.sum_univ_three, coords]
  simp only [hsum, coords_permute]
  exact Equiv.sum_comp σ (fun i => coords p i ^ 2)

private def vertices (k : ℕ) := {p : ZTriple // sodaliteVertex p ∧ normSq p = (k : ℤ)}

private def standardVertices (k : ℕ) := {p : ZTriple // classes p = id ∧ normSq p = (k : ℤ)}

/-- A vertex has a unique ordering of its three residue classes. -/
private noncomputable def vertexEquiv (k : ℕ) :
    Equiv.Perm (Fin 3) × standardVertices k ≃ vertices k := by
  let f (s : Equiv.Perm (Fin 3) × standardVertices k) : vertices k :=
    ⟨permute s.1 s.2.val, by
      refine ⟨(vertex_iff_injective _).mpr ?_, (normSq_permute _ _).trans s.2.property.2⟩
      rw [classes_permute, s.2.property.1]
      exact s.1.injective⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨σ, p⟩ ⟨τ, q⟩ h
    have hpq : permute σ p.val = permute τ q.val := congrArg Subtype.val h
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      have hi := congrArg classes hpq
      rw [classes_permute, classes_permute, p.property.1, q.property.1] at hi
      exact congrFun hi i
    subst τ
    refine Prod.ext rfl (Subtype.ext ?_)
    simpa only [permute_inv] using congrArg (permute σ.symm) hpq
  · intro p
    let σ := Equiv.ofBijective (classes p.val)
      (Finite.injective_iff_bijective.mp ((vertex_iff_injective _).mp p.property.1))
    let q := permute σ.symm p.val
    have hq : classes q = id := by
      rw [classes_permute]
      funext i
      exact σ.apply_symm_apply i
    refine ⟨(σ, ⟨q, hq, (normSq_permute _ _).trans p.property.2⟩), Subtype.ext ?_⟩
    exact permute_inv σ.symm p.val

/-- The signed representative of magnitude `2 * n + 1` congruent to 1 modulo 4. -/
private def oddRep (n : ℕ) : ℤ :=
  if (n : ℤ) % 2 = 0 then 2 * (n : ℤ) + 1 else -(2 * (n : ℤ) + 1)

private def signedOdd (s : Bool) (n : ℕ) : ℤ := if s then -oddRep n else oddRep n

private theorem signedOdd_mod (s : Bool) (n : ℕ) :
    signedOdd s n % 4 = if s then 3 else 1 := by
  cases s <;> simp only [signedOdd, oddRep, Bool.false_eq_true, if_false, if_true] <;>
    split <;> omega

private theorem signedOdd_magnitude (s : Bool) (n : ℕ) :
    signedOdd s n = 2 * (n : ℤ) + 1 ∨ signedOdd s n = -(2 * (n : ℤ) + 1) := by
  cases s <;> simp only [signedOdd, oddRep, Bool.false_eq_true, if_false, if_true] <;>
    split <;> omega

private theorem signedOdd_sign {s t : Bool} {n m : ℕ}
    (h : signedOdd s n % 4 = signedOdd t m % 4) : s = t := by
  rw [signedOdd_mod, signedOdd_mod] at h
  cases s <;> cases t <;> simp_all

private theorem signedOdd_injective {s t : Bool} {n m : ℕ} (h : signedOdd s n = signedOdd t m) :
    s = t ∧ n = m := by
  refine ⟨signedOdd_sign (congrArg (· % 4) h), ?_⟩
  rcases signedOdd_magnitude s n with hs | hs <;> rcases signedOdd_magnitude t m with ht | ht <;>
    rw [hs, ht] at h <;> omega

private theorem signedOdd_exists (x : ℤ) (hx : x % 2 = 1) : ∃ s n, signedOdd s n = x := by
  have hm : ∃ n : ℕ, x = 2 * (n : ℤ) + 1 ∨ x = -(2 * (n : ℤ) + 1) := by
    by_cases h : 0 ≤ x
    · exact ⟨(x / 2).toNat, Or.inl (by omega)⟩
    · exact ⟨((-x) / 2).toNat, Or.inr (by omega)⟩
  rcases hm with ⟨n, hn | hn⟩ <;> by_cases he : (n : ℤ) % 2 = 0
  · exact ⟨false, n, by simpa [signedOdd, oddRep, he] using hn.symm⟩
  · exact ⟨true, n, by simpa [signedOdd, oddRep, he] using hn.symm⟩
  · exact ⟨true, n, by simpa [signedOdd, oddRep, he] using hn.symm⟩
  · exact ⟨false, n, by simpa [signedOdd, oddRep, he] using hn.symm⟩

private theorem signedOdd_sq (s : Bool) (n : ℕ) :
    signedOdd s n ^ 2 = 8 * (triangular n : ℤ) + 1 := by
  have hdvd : 2 ∣ n * (n + 1) := by
    by_cases hn : 2 ∣ n
    · exact dvd_mul_of_dvd_left hn _
    · have hsucc : 2 ∣ n + 1 := by omega
      exact dvd_mul_of_dvd_right hsucc _
  have htri : 2 * triangular n = n * (n + 1) := Nat.mul_div_cancel' hdvd
  have hz : (2 : ℤ) * (triangular n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast htri
  rcases signedOdd_magnitude s n with h | h <;> rw [h] <;> linear_combination -4 * hz

private def triangularWeight (t : NTriple) : ℕ :=
  triangular t.1 + 2 * triangular t.2.1 + 2 * triangular t.2.2

/-- The two last odd representatives have the same residue modulo 4. -/
private def encode (sx sb : Bool) (t : NTriple) : ZTriple :=
  let x := signedOdd sx t.1
  let b := signedOdd sb t.2.1
  let c := signedOdd sb t.2.2
  (b - c, x, b + c)

private theorem encode_classes (sx sb : Bool) (t : NTriple) : classes (encode sx sb t) = id := by
  rw [classes_eq_id]
  change (signedOdd sb t.2.1 - signedOdd sb t.2.2) % 4 = 0 ∧
    (signedOdd sx t.1 % 4 = 1 ∨ signedOdd sx t.1 % 4 = 3) ∧
    (signedOdd sb t.2.1 + signedOdd sb t.2.2) % 4 = 2
  rw [Int.sub_emod, Int.add_emod]
  simp only [signedOdd_mod]
  cases sx <;> cases sb <;> decide

private theorem encode_normSq (sx sb : Bool) (t : NTriple) :
    normSq (encode sx sb t) = ((8 * triangularWeight t + 5 : ℕ) : ℤ) := by
  change (signedOdd sb t.2.1 - signedOdd sb t.2.2) ^ 2 + signedOdd sx t.1 ^ 2 +
    (signedOdd sb t.2.1 + signedOdd sb t.2.2) ^ 2 = _
  calc
    _ = signedOdd sx t.1 ^ 2 + 2 * signedOdd sb t.2.1 ^ 2 + 2 * signedOdd sb t.2.2 ^ 2 := by
      ring
    _ = _ := by
      simp only [signedOdd_sq, triangularWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

private theorem encode_injective {sx sb tx tb : Bool} {t u : NTriple}
    (h : encode sx sb t = encode tx tb u) : sx = tx ∧ sb = tb ∧ t = u := by
  have hz := congrArg Prod.fst h
  have hx := congrArg (fun p : ZTriple => p.2.1) h
  have hy := congrArg (fun p : ZTriple => p.2.2) h
  dsimp only [encode] at hz hx hy
  have hb : signedOdd sb t.2.1 = signedOdd tb u.2.1 := by omega
  have hc : signedOdd sb t.2.2 = signedOdd tb u.2.2 := by omega
  obtain ⟨hsx, h₁⟩ := signedOdd_injective hx
  obtain ⟨hsb, h₂⟩ := signedOdd_injective hb
  exact ⟨hsx, hsb, Prod.ext h₁ (Prod.ext h₂ (signedOdd_injective hc).2)⟩

private theorem encode_surjective (p : ZTriple) (hp : classes p = id) :
    ∃ sx sb t, encode sx sb t = p := by
  rcases p with ⟨z, x, y⟩
  obtain ⟨hz, hx, hy⟩ := (classes_eq_id (z, x, y)).mp hp
  change z % 4 = 0 at hz
  change x % 4 = 1 ∨ x % 4 = 3 at hx
  change y % 4 = 2 at hy
  let b := (y + z) / 2
  let c := (y - z) / 2
  have hb : b % 2 = 1 := by dsimp [b]; omega
  have hc : c % 2 = 1 := by dsimp [c]; omega
  have hsub : b - c = z := by dsimp [b, c]; omega
  have hadd : b + c = y := by dsimp [b, c]; omega
  obtain ⟨sx, n, hn⟩ := signedOdd_exists x (by omega)
  obtain ⟨sb, m, hm⟩ := signedOdd_exists b hb
  obtain ⟨sc, l, hl⟩ := signedOdd_exists c hc
  have hs : sb = sc := by
    apply signedOdd_sign (n := m) (m := l)
    rw [hm, hl, Int.emod_eq_emod_iff_emod_sub_eq_zero, hsub]
    exact hz
  subst sc
  exact ⟨sx, sb, (n, m, l), by simp [encode, hn, hm, hl, hsub, hadd]⟩

private def triangleFiber (k : ℕ) := {t : NTriple // 8 * triangularWeight t + 5 = k}

/-- The two residue choices modulo 4 are independent. -/
private noncomputable def standardEquiv (k : ℕ) :
    Bool × Bool × triangleFiber k ≃ standardVertices k := by
  let f (s : Bool × Bool × triangleFiber k) : standardVertices k :=
    ⟨encode s.1 s.2.1 s.2.2.val, encode_classes _ _ _, by
      rw [encode_normSq]
      exact congrArg (fun n : ℕ => (n : ℤ)) s.2.2.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨sx, sb, t⟩ ⟨tx, tb, u⟩ h
    have he : encode sx sb t.val = encode tx tb u.val := congrArg Subtype.val h
    obtain ⟨hx, hb, ht⟩ := encode_injective he
    exact Prod.ext hx (Prod.ext hb (Subtype.ext ht))
  · intro p
    obtain ⟨sx, sb, t, ht⟩ := encode_surjective p.val p.property.1
    have hk : 8 * triangularWeight t + 5 = k := by
      have he := (encode_normSq sx sb t).symm.trans ((congrArg normSq ht).trans p.property.2)
      exact_mod_cast he
    exact ⟨(sx, sb, ⟨t, hk⟩), Subtype.ext ht⟩

private theorem theta_eq_card (k : ℕ) : thetaCoefficient k = 24 * Nat.card (triangleFiber k) := by
  change Nat.card (vertices k) = _
  simp only [← Nat.card_congr (vertexEquiv k), ← Nat.card_congr (standardEquiv k), Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool]
  norm_num [Nat.factorial, ← mul_assoc]

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a045831.main := by
  intro k
  rw [theta_eq_card]
  by_cases hk : k % 8 = 5
  · rw [if_pos hk, a, ← Nat.card_coe_set_eq]
    have ht (t : NTriple) :
        8 * triangularWeight t + 5 = k ↔ triangularWeight t = (k - 5) / 8 := by omega
    exact congrArg (24 * ·) (Nat.card_congr (Equiv.subtypeEquivRight ht))
  · rw [if_neg hk]
    have hempty : IsEmpty (triangleFiber k) := ⟨fun t => hk (by have := t.property; omega)⟩
    rw [@Nat.card_of_isEmpty _ hempty, mul_zero]
