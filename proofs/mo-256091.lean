import OMAStatements.S_mo_256091

namespace OMA.Mo256091Helper

open OMA.S_mo_256091

private lemma polyCauchy_eq_zero {R : Type*} [CommRing R] (f g : ℕ → R) (n k : ℕ)
    (h : ∀ i ≤ k, f i = 0 ∨ g (n - i) = 0) : polyCauchy f g n k = 0 := by
  induction k with
  | zero =>
    rcases h 0 (le_refl 0) with hf | hg
    · simp [polyCauchy, hf]
    · simp only [Nat.sub_zero] at hg
      simp [polyCauchy, hg]
  | succ k ih =>
    have h1 : polyCauchy f g n k = 0 := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    rcases h (k + 1) (le_refl (k + 1)) with hf | hg
    · simp [polyCauchy, h1, hf]
    · simp [polyCauchy, h1, hg]

private lemma polyCauchy_eq_single {R : Type*} [CommRing R] (f g : ℕ → R) (n k j : ℕ)
    (hjk : j ≤ k) (h : ∀ i ≤ k, i ≠ j → f i = 0 ∨ g (n - i) = 0) :
    polyCauchy f g n k = f j * g (n - j) := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp hjk
    subst hj
    simp [polyCauchy]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · have h0 : polyCauchy f g n k = 0 :=
        polyCauchy_eq_zero f g n k (fun i hi => h i (Nat.le_succ_of_le hi) (Nat.ne_of_lt (Nat.lt_succ_of_le hi)))
      simp [polyCauchy, h0]
    · have hjle : j ≤ k := Nat.lt_succ_iff.mp hlt
      have ih' : polyCauchy f g n k = f j * g (n - j) :=
        ih hjle (fun i hi hij => h i (Nat.le_succ_of_le hi) hij)
      have hne : k + 1 ≠ j := Nat.ne_of_gt (Nat.lt_succ_of_le hjle)
      rcases h (k + 1) (le_refl (k + 1)) hne with hf | hg
      · simp [polyCauchy, ih', hf]
      · simp [polyCauchy, ih', hg]

private lemma polyMul_polyZero_left {R : Type*} [CommRing R] (g : ℕ → R) :
    polyMul polyZero g = polyZero := by
  funext n
  exact polyCauchy_eq_zero polyZero g n n (fun _ _ => Or.inl rfl)

private lemma polyMul_polyZero_right {R : Type*} [CommRing R] (f : ℕ → R) :
    polyMul f polyZero = polyZero := by
  funext n
  exact polyCauchy_eq_zero f polyZero n n (fun _ _ => Or.inr rfl)

private lemma polyAdd_polyZero_left {R : Type*} [CommRing R] (g : ℕ → R) :
    polyAdd polyZero g = g := by
  funext n
  simp [polyAdd, polyZero]

private lemma polyAdd_polyZero_right {R : Type*} [CommRing R] (f : ℕ → R) :
    polyAdd f polyZero = f := by
  funext n
  simp [polyAdd, polyZero]

private lemma isFinSupp_polyZero {R : Type*} [CommRing R] : isFinSupp (polyZero (R := R)) :=
  ⟨0, fun _ _ => rfl⟩

private lemma isFinSupp_polyOne {R : Type*} [CommRing R] : isFinSupp (polyOne (R := R)) :=
  ⟨0, fun _ hn => if_neg (Nat.ne_of_gt hn)⟩

private lemma isFinSupp_polyMono {R : Type*} [CommRing R] (d : ℕ) (c : R) :
    isFinSupp (polyMono d c) :=
  ⟨d, fun _ hn => if_neg (Nat.ne_of_gt hn)⟩

private lemma isFinSupp_polyAdd {R : Type*} [CommRing R] {f g : ℕ → R}
    (hf : isFinSupp f) (hg : isFinSupp g) : isFinSupp (polyAdd f g) := by
  rcases hf with ⟨Nf, hNf⟩
  rcases hg with ⟨Ng, hNg⟩
  refine ⟨max Nf Ng, fun n hn => ?_⟩
  have h1 : Nf < n := lt_of_le_of_lt (le_max_left Nf Ng) hn
  have h2 : Ng < n := lt_of_le_of_lt (le_max_right Nf Ng) hn
  simp [polyAdd, hNf n h1, hNg n h2]

private lemma isFinSupp_polyMul {R : Type*} [CommRing R] {f g : ℕ → R}
    (hf : isFinSupp f) (hg : isFinSupp g) : isFinSupp (polyMul f g) := by
  rcases hf with ⟨Nf, hNf⟩
  rcases hg with ⟨Ng, hNg⟩
  refine ⟨Nf + Ng, fun n hn => ?_⟩
  apply polyCauchy_eq_zero
  intro i _
  by_cases hi : i ≤ Nf
  · right
    apply hNg
    omega
  · left
    apply hNf
    omega

private lemma inGradedB_polyZero {k K : Type*} [CommRing k] [CommRing K] (ι : k →+* K) :
    inGradedB ι polyZero :=
  ⟨⟨0, by simp [polyZero]⟩, isFinSupp_polyZero⟩

private lemma inGradedB_polyOne {k K : Type*} [CommRing k] [CommRing K] (ι : k →+* K) :
    inGradedB ι polyOne :=
  ⟨⟨1, by simp [polyOne]⟩, isFinSupp_polyOne⟩

private lemma inGradedB_polyAdd {k K : Type*} [CommRing k] [CommRing K] (ι : k →+* K)
    {f g : ℕ → K} (hf : inGradedB ι f) (hg : inGradedB ι g) : inGradedB ι (polyAdd f g) := by
  rcases hf with ⟨⟨cf, hcf⟩, hsf⟩
  rcases hg with ⟨⟨cg, hcg⟩, hsg⟩
  refine ⟨⟨cf + cg, ?_⟩, isFinSupp_polyAdd hsf hsg⟩
  simp [polyAdd, hcf, hcg]

private lemma inGradedB_polyMul {k K : Type*} [CommRing k] [CommRing K] (ι : k →+* K)
    {f g : ℕ → K} (hf : inGradedB ι f) (hg : inGradedB ι g) : inGradedB ι (polyMul f g) := by
  rcases hf with ⟨⟨cf, hcf⟩, hsf⟩
  rcases hg with ⟨⟨cg, hcg⟩, hsg⟩
  refine ⟨⟨cf * cg, ?_⟩, isFinSupp_polyMul hsf hsg⟩
  simp [polyMul, polyCauchy, hcf, hcg]

private def polyPow {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → (ℕ → R)
  | 0 => polyOne
  | m + 1 => polyMul f (polyPow f m)

private lemma inGradedB_polyPow {k K : Type*} [CommRing k] [CommRing K] (ι : k →+* K)
    {f : ℕ → K} (hf : inGradedB ι f) (m : ℕ) : inGradedB ι (polyPow f m) := by
  induction m with
  | zero => exact inGradedB_polyOne ι
  | succ m ih => exact inGradedB_polyMul ι hf ih

private lemma polyPow_vanish {R : Type*} [CommRing R] {f : ℕ → R} (hf0 : f 0 = 0) :
    ∀ m i, i < m → polyPow f m i = 0 := by
  intro m
  induction m with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    intro i hi
    apply polyCauchy_eq_zero
    intro r _
    by_cases hr0 : r = 0
    · left; subst hr0; exact hf0
    · right; apply ih; omega

private lemma isPrimeInB_polyPow {k K : Type*} [CommRing k] [CommRing K] (ι : k →+* K)
    {P : (ℕ → K) → Prop} (hP : isPrimeInB ι P) {f : ℕ → K} (hf : inGradedB ι f)
    (m : ℕ) (hm : P (polyPow f (m + 1))) : P f := by
  induction m with
  | zero =>
    rcases hP.2.2.2.2.2 f polyOne hf (inGradedB_polyOne ι) hm with h | h
    · exact h
    · exact False.elim (hP.2.2.1 h)
  | succ m ih =>
    rcases hP.2.2.2.2.2 f (polyPow f (m + 1)) hf (inGradedB_polyPow ι hf (m + 1)) hm with h | h
    · exact h
    · exact ih h

private lemma polyMul_polyMono_eq {K : Type*} [Field K] {f : ℕ → K} {n : ℕ} {c : K}
    (hc : c ≠ 0) (hf : ∀ i < n, f i = 0) (hsf : isFinSupp f) :
    ∃ u : ℕ → K, isFinSupp u ∧ u 0 = c⁻¹ * f n ∧ f = polyMul (polyMono n c) u := by
  let u : ℕ → K := fun m => c⁻¹ * f (n + m)
  refine ⟨u, ?_, by simp [u], ?_⟩
  · rcases hsf with ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    have hm' : N < n + m := lt_of_lt_of_le hm (Nat.le_add_left m n)
    simp [u, hN (n + m) hm']
  · funext m
    by_cases hm : m < n
    · have h0 : polyMul (polyMono n c) u m = 0 := by
        apply polyCauchy_eq_zero
        intro i _
        left
        have hin : i ≠ n := by omega
        simp [polyMono, hin]
      rw [h0, hf m hm]
    · have hnm : n ≤ m := Nat.le_of_not_lt hm
      have h1 : polyMul (polyMono n c) u m = polyMono n c n * u (m - n) := by
        apply polyCauchy_eq_single _ _ m m n hnm
        intro i _ hin
        left
        simp [polyMono, hin]
      rw [h1]
      have h2 : n + (m - n) = m := Nat.add_sub_cancel' hnm
      simp only [polyMono, u, h2, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private lemma polyMul_eq_zero_iff {k : Type*} [Field k] (a b : ℕ → k) :
    polyMul a b = polyZero → a = polyZero ∨ b = polyZero := by
  classical
  intro hab
  by_contra h
  rcases not_or.mp h with ⟨ha, hb⟩
  have ha' : ∃ i, a i ≠ 0 := by
    by_contra h0
    apply ha
    funext i
    by_contra hi
    exact h0 ⟨i, hi⟩
  have hb' : ∃ j, b j ≠ 0 := by
    by_contra h0
    apply hb
    funext j
    by_contra hj
    exact h0 ⟨j, hj⟩
  let i := Nat.find ha'
  let j := Nat.find hb'
  have hi_ne : a i ≠ 0 := Nat.find_spec ha'
  have hj_ne : b j ≠ 0 := Nat.find_spec hb'
  have hi_min : ∀ r < i, a r = 0 := fun r hr => by
    by_contra hr0
    exact Nat.find_min ha' hr hr0
  have hj_min : ∀ s < j, b s = 0 := fun s hs => by
    by_contra hs0
    exact Nat.find_min hb' hs hs0
  have hval : polyMul a b (i + j) = a i * b j := by
    have := polyCauchy_eq_single a b (i + j) (i + j) i (Nat.le_add_right i j) (by
      intro r _ hri
      by_cases hlt : r < i
      · left; exact hi_min r hlt
      · right
        apply hj_min
        omega)
    rw [Nat.add_sub_cancel_left] at this
    exact this
  have hzero : polyMul a b (i + j) = 0 := by rw [hab]; rfl
  rw [hzero] at hval
  exact (mul_ne_zero hi_ne hj_ne) hval.symm

private lemma bivCauchy_eq_zero {k : Type*} [CommRing k] (f g : ℕ → ℕ → k) (n m : ℕ)
    (h : ∀ i ≤ m, f i = polyZero ∨ g (n - i) = polyZero) :
    bivCauchy f g n m = polyZero := by
  induction m with
  | zero =>
    rcases h 0 (le_refl 0) with hf | hg
    · simp [bivCauchy, hf, polyMul_polyZero_left]
    · simp only [Nat.sub_zero] at hg
      simp [bivCauchy, hg, polyMul_polyZero_right]
  | succ m ih =>
    have h1 : bivCauchy f g n m = polyZero := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    rcases h (m + 1) (le_refl (m + 1)) with hf | hg
    · simp [bivCauchy, h1, hf, polyMul_polyZero_left, polyAdd_polyZero_left]
    · simp [bivCauchy, h1, hg, polyMul_polyZero_right, polyAdd_polyZero_left]

private lemma bivCauchy_eq_single {k : Type*} [CommRing k] (f g : ℕ → ℕ → k) (n m j : ℕ)
    (hjm : j ≤ m) (h : ∀ i ≤ m, i ≠ j → f i = polyZero ∨ g (n - i) = polyZero) :
    bivCauchy f g n m = polyMul (f j) (g (n - j)) := by
  induction m with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp hjm
    subst hj
    simp [bivCauchy]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
    · have h0 : bivCauchy f g n m = polyZero :=
        bivCauchy_eq_zero f g n m (fun i hi => h i (Nat.le_succ_of_le hi) (Nat.ne_of_lt (Nat.lt_succ_of_le hi)))
      simp [bivCauchy, h0, polyAdd_polyZero_left]
    · have hjle : j ≤ m := Nat.lt_succ_iff.mp hlt
      have ih' : bivCauchy f g n m = polyMul (f j) (g (n - j)) :=
        ih hjle (fun i hi hij => h i (Nat.le_succ_of_le hi) hij)
      have hne : m + 1 ≠ j := Nat.ne_of_gt (Nat.lt_succ_of_le hjle)
      rcases h (m + 1) (le_refl (m + 1)) hne with hf | hg
      · simp [bivCauchy, ih', hf, polyMul_polyZero_left, polyAdd_polyZero_right]
      · simp [bivCauchy, ih', hg, polyMul_polyZero_right, polyAdd_polyZero_right]

private lemma isBivFinSupp_bivZero {k : Type*} [CommRing k] :
    isBivFinSupp (bivZero (k := k)) :=
  ⟨⟨0, fun _ _ => rfl⟩, fun _ => isFinSupp_polyZero⟩

private lemma isBivFinSupp_bivAdd {k : Type*} [CommRing k] {f g : ℕ → ℕ → k}
    (hf : isBivFinSupp f) (hg : isBivFinSupp g) : isBivFinSupp (bivAdd f g) := by
  rcases hf with ⟨⟨Nf, hNf⟩, hsf⟩
  rcases hg with ⟨⟨Ng, hNg⟩, hsg⟩
  refine ⟨⟨max Nf Ng, fun n hn => ?_⟩, fun n => isFinSupp_polyAdd (hsf n) (hsg n)⟩
  have h1 : Nf < n := lt_of_le_of_lt (le_max_left Nf Ng) hn
  have h2 : Ng < n := lt_of_le_of_lt (le_max_right Nf Ng) hn
  simp [bivAdd, hNf n h1, hNg n h2, polyAdd_polyZero_left]

private lemma bivCauchy_isFinSupp {k : Type*} [CommRing k] (f g : ℕ → ℕ → k) (n m : ℕ)
    (hf : ∀ i, isFinSupp (f i)) (hg : ∀ i, isFinSupp (g i)) :
    isFinSupp (bivCauchy f g n m) := by
  induction m with
  | zero => exact isFinSupp_polyMul (hf 0) (hg n)
  | succ m ih => exact isFinSupp_polyAdd ih (isFinSupp_polyMul (hf (m + 1)) (hg (n - (m + 1))))

private lemma isBivFinSupp_bivMul {k : Type*} [CommRing k] {f g : ℕ → ℕ → k}
    (hf : isBivFinSupp f) (hg : isBivFinSupp g) : isBivFinSupp (bivMul f g) := by
  rcases hf with ⟨⟨Nf, hNf⟩, hsf⟩
  rcases hg with ⟨⟨Ng, hNg⟩, hsg⟩
  refine ⟨⟨Nf + Ng, fun n hn => ?_⟩, fun n => bivCauchy_isFinSupp f g n n hsf hsg⟩
  apply bivCauchy_eq_zero
  intro i _
  by_cases hi : i ≤ Nf
  · right; apply hNg; omega
  · left; apply hNf; omega

private lemma bivMul_eq_zero_iff {k : Type*} [Field k] (f g : ℕ → ℕ → k) :
    bivMul f g = bivZero → f = bivZero ∨ g = bivZero := by
  classical
  intro hfg
  by_contra h
  rcases not_or.mp h with ⟨hf, hg⟩
  have hf' : ∃ i, f i ≠ polyZero := by
    by_contra h0
    apply hf
    funext i
    by_contra hi
    exact h0 ⟨i, hi⟩
  have hg' : ∃ j, g j ≠ polyZero := by
    by_contra h0
    apply hg
    funext j
    by_contra hj
    exact h0 ⟨j, hj⟩
  let i := Nat.find hf'
  let j := Nat.find hg'
  have hi_ne : f i ≠ polyZero := Nat.find_spec hf'
  have hj_ne : g j ≠ polyZero := Nat.find_spec hg'
  have hi_min : ∀ r < i, f r = polyZero := fun r hr => by
    by_contra hr0
    exact Nat.find_min hf' hr hr0
  have hj_min : ∀ s < j, g s = polyZero := fun s hs => by
    by_contra hs0
    exact Nat.find_min hg' hs hs0
  have hval : bivMul f g (i + j) = polyMul (f i) (g j) := by
    have := bivCauchy_eq_single f g (i + j) (i + j) i (Nat.le_add_right i j) (by
      intro r _ hri
      by_cases hlt : r < i
      · left; exact hi_min r hlt
      · right
        apply hj_min
        omega)
    rw [Nat.add_sub_cancel_left] at this
    exact this
  have hzero : bivMul f g (i + j) = polyZero := by rw [hfg]; rfl
  rw [hzero] at hval
  rcases polyMul_eq_zero_iff (f i) (g j) hval.symm with hfi | hgj
  · exact hi_ne hfi
  · exact hj_ne hgj

private lemma part1 (F : Type) [Field F] (P : F → Prop) (hP : isPrimeInRing P) :
    (∀ a : F, P a ↔ a = 0) ∧
    ¬ ∃ Q : F → Prop, isPrimeInRing Q ∧ (∀ a, P a → Q a) ∧ (∃ a, Q a ∧ ¬ P a) := by
  have hiff : ∀ (R : F → Prop), isPrimeInRing R → ∀ a : F, R a ↔ a = 0 := by
    intro R hR a
    constructor
    · intro ha
      by_contra hne
      have h1 : R (a * a⁻¹) := hR.2.2.2.1 a a⁻¹ ha
      rw [mul_inv_cancel₀ hne] at h1
      exact hR.2.1 h1
    · intro ha
      subst ha
      exact hR.1
  refine ⟨hiff P hP, ?_⟩
  rintro ⟨Q, hQ, _, ⟨a, haQ, haP⟩⟩
  exact haP ((hiff P hP a).mpr ((hiff Q hQ a).mp haQ))

private lemma part2 (k K : Type) [Field k] [Field K] (ι : k →+* K) :
    inGradedB ι polyZero ∧
    inGradedB ι polyOne ∧
    (∀ f g, inGradedB ι f → inGradedB ι g → inGradedB ι (polyAdd f g)) ∧
    (∀ f g, inGradedB ι f → inGradedB ι g → inGradedB ι (polyMul f g)) ∧
    isPrimeInB ι (inMPlus (K := K)) ∧
    (inMPlus (polyMono (R := K) 1 1) ∧ polyMono (R := K) 1 1 ≠ polyZero) ∧
    (∀ g : ℕ → K, inMPlus g → g ≠ polyZero →
      ∃ (n : ℕ) (c : K) (u : ℕ → K),
        1 ≤ n ∧ c ≠ 0 ∧ inGradedB ι u ∧ u 0 = 1 ∧ g = polyMul (polyMono n c) u) ∧
    (∀ P : (ℕ → K) → Prop, isPrimeInB ι P →
      (∀ f, P f → inMPlus f) → (∃ g, P g ∧ g ≠ polyZero) →
      ∀ h, inMPlus h → P h) := by
  classical
  refine ⟨inGradedB_polyZero ι, inGradedB_polyOne ι,
    fun f g hf hg => inGradedB_polyAdd ι hf hg,
    fun f g hf hg => inGradedB_polyMul ι hf hg, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      exact ⟨⟨0, by simp [hf.1]⟩, hf.2⟩
    · exact ⟨rfl, isFinSupp_polyZero⟩
    · intro h
      have h0 : (polyOne (R := K)) 0 = 0 := h.1
      simp [polyOne] at h0
    · intro f g hf hg
      exact ⟨by simp [polyAdd, hf.1, hg.1], isFinSupp_polyAdd hf.2 hg.2⟩
    · intro f g hf hg
      exact ⟨by simp [polyMul, polyCauchy, hf.1], isFinSupp_polyMul hf.2 hg.2⟩
    · intro f g hf hg hfg
      have hmul : f 0 * g 0 = 0 := by simpa [polyMul, polyCauchy] using hfg.1
      rcases mul_eq_zero.mp hmul with hf0 | hg0
      · left; exact ⟨hf0, hf.2⟩
      · right; exact ⟨hg0, hg.2⟩
  · refine ⟨⟨by simp [polyMono], isFinSupp_polyMono 1 (1 : K)⟩, ?_⟩
    intro h
    have h1 : polyMono (R := K) 1 1 1 = polyZero (R := K) 1 := congrFun h 1
    simp [polyMono, polyZero] at h1
  · intro g hg hgnz
    have hg' : ∃ n, g n ≠ 0 := by
      by_contra h0
      apply hgnz
      funext n
      by_contra hn
      exact h0 ⟨n, hn⟩
    let n := Nat.find hg'
    have hn_ne : g n ≠ 0 := Nat.find_spec hg'
    have hn_min : ∀ i < n, g i = 0 := fun i hi => by
      by_contra hi0
      exact Nat.find_min hg' hi hi0
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have : g 0 ≠ 0 := hn0 ▸ hn_ne
      exact this hg.1
    rcases polyMul_polyMono_eq hn_ne hn_min hg.2 with ⟨u, hus, hu0, hgu⟩
    have hu0' : u 0 = 1 := by
      rw [hu0, inv_mul_cancel₀ hn_ne]
    have huB : inGradedB ι u := ⟨⟨1, by simp [hu0']⟩, hus⟩
    exact ⟨n, g n, u, hn_pos, hn_ne, huB, hu0', hgu⟩
  · intro P hP hPm ⟨g, hgP, hgnz⟩ h hh
    have hgm : inMPlus g := hPm g hgP
    have hg' : ∃ n, g n ≠ 0 := by
      by_contra h0
      apply hgnz
      funext n
      by_contra hn
      exact h0 ⟨n, hn⟩
    let n := Nat.find hg'
    have hn_ne : g n ≠ 0 := Nat.find_spec hg'
    have hn_min : ∀ i < n, g i = 0 := fun i hi => by
      by_contra hi0
      exact Nat.find_min hg' hi hi0
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have : g 0 ≠ 0 := hn0 ▸ hn_ne
      exact this hgm.1
    rcases polyMul_polyMono_eq hn_ne hn_min hgm.2 with ⟨u, hus, hu0, hgu⟩
    have hu0' : u 0 = 1 := by rw [hu0, inv_mul_cancel₀ hn_ne]
    have huB : inGradedB ι u := ⟨⟨1, by simp [hu0']⟩, hus⟩
    have hmB : inGradedB ι (polyMono n (g n)) := by
      refine ⟨⟨0, ?_⟩, isFinSupp_polyMono n (g n)⟩
      have hn0 : (0 : ℕ) ≠ n := by omega
      simp [polyMono, hn0]
    rw [hgu] at hgP
    have hmonoP : P (polyMono n (g n)) := by
      rcases hP.2.2.2.2.2 (polyMono n (g n)) u hmB huB hgP with hmP | huP
      · exact hmP
      · have hu0_zero : u 0 = 0 := (hPm u huP).1
        rw [hu0'] at hu0_zero
        exact False.elim (one_ne_zero hu0_zero)
    have hhB : inGradedB ι h := ⟨⟨0, by simp [hh.1]⟩, hh.2⟩
    have hpow_vanish : ∀ i < n + 1, polyPow h (n + 1) i = 0 := polyPow_vanish hh.1 (n + 1)
    have hpow_supp : isFinSupp (polyPow h (n + 1)) := (inGradedB_polyPow ι hhB (n + 1)).2
    rcases polyMul_polyMono_eq hn_ne (fun i hi => hpow_vanish i (Nat.lt_succ_of_lt hi)) hpow_supp with
      ⟨q, hqs, hq0, hqeq⟩
    have hqn : polyPow h (n + 1) n = 0 := hpow_vanish n (Nat.lt_succ_self n)
    have hq0' : q 0 = 0 := by rw [hq0, hqn, mul_zero]
    have hqB : inGradedB ι q := ⟨⟨0, by simp [hq0']⟩, hqs⟩
    have hpowP : P (polyPow h (n + 1)) := by
      rw [hqeq]
      exact hP.2.2.2.2.1 (polyMono n (g n)) q hmonoP hqB
    exact isPrimeInB_polyPow ι hP hhB n hpowP

private lemma part3 (k K : Type) [Field k] [Field K] (ι : k →+* K) :
    (∀ f g : ℕ → K, polyMul f g 1 = f 0 * g 1 + f 1 * g 0) ∧
    (∀ f g : ℕ → K, inMPlus f → inMPlus g → polyMul f g 1 = 0) ∧
    (∀ V : K → Prop, V 0 → (∀ a b, V a → V b → V (a + b)) →
      (∀ (c : k) (a : K), V a → V (ι c * a)) →
      V (polyZero (R := K) 1) ∧
      V (polyOne (R := K) 1) ∧
      (∀ f g, inGradedB ι f → inGradedB ι g → V (f 1) → V (g 1) → V (polyAdd f g 1)) ∧
      (∀ f g, inGradedB ι f → inGradedB ι g → V (f 1) → V (g 1) → V (polyMul f g 1))) := by
  refine ⟨fun f g => rfl, fun f g hf hg => ?_, fun V hV0 hVadd hVsmul => ?_⟩
  · simp [polyMul, polyCauchy, hf.1, hg.1]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [polyZero] using hV0
    · simpa [polyOne] using hV0
    · intro f g _ _ hf1 hg1
      exact hVadd (f 1) (g 1) hf1 hg1
    · intro f g hfB hgB hf1 hg1
      rcases hfB with ⟨⟨cf, hcf⟩, _⟩
      rcases hgB with ⟨⟨cg, hcg⟩, _⟩
      change V (f 0 * g 1 + f 1 * g 0)
      rw [hcf, hcg, mul_comm (f 1) (ι cg)]
      exact hVadd (ι cf * g 1) (ι cg * f 1) (hVsmul cf (g 1) hg1) (hVsmul cg (f 1) hf1)

private lemma part4 (k : Type) [Field k] :
    isPrimeInBiv (bivIdealZero (k := k)) ∧
    isPrimeInBiv (bivIdealX (k := k)) ∧
    isPrimeInBiv (bivIdealXY (k := k)) ∧
    (∀ f, bivIdealZero (k := k) f → bivIdealX (k := k) f) ∧
    (∃ f, bivIdealX (k := k) f ∧ ¬ bivIdealZero (k := k) f) ∧
    (∀ f, bivIdealX (k := k) f → bivIdealXY (k := k) f) ∧
    (∃ f, bivIdealXY (k := k) f ∧ ¬ bivIdealX (k := k) f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro f hf
      rw [hf]
      exact isBivFinSupp_bivZero
    · intro h
      have h00 : bivOne (k := k) 0 0 = bivZero (k := k) 0 0 := congrFun (congrFun h 0) 0
      simp [bivOne, polyOne, bivZero, polyZero] at h00
    · intro f g hf hg
      rw [hf, hg]
      funext n
      simp [bivAdd, bivZero, polyAdd_polyZero_left]
    · intro f g hf _
      rw [hf]
      funext n
      exact bivCauchy_eq_zero bivZero g n n (fun _ _ => Or.inl rfl)
    · intro f g _ _ hfg
      exact bivMul_eq_zero_iff f g hfg
  · refine ⟨fun f hf => hf.1, ⟨isBivFinSupp_bivZero, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro h
      have h00 : bivOne (k := k) 0 0 = polyZero (R := k) 0 := congrFun h.2 0
      simp [bivOne, polyOne, polyZero] at h00
    · intro f g hf hg
      have hf1 : isBivFinSupp f := hf.1
      have hg1 : isBivFinSupp g := hg.1
      have hf2 : f 0 = polyZero := hf.2
      have hg2 : g 0 = polyZero := hg.2
      refine ⟨isBivFinSupp_bivAdd hf1 hg1, ?_⟩
      simp [bivAdd, hf2, hg2, polyAdd_polyZero_left]
    · intro f g hf hg
      refine ⟨isBivFinSupp_bivMul hf.1 hg, ?_⟩
      simp [bivMul, bivCauchy, hf.2, polyMul_polyZero_left]
    · intro f g hf hg hfg
      have hmul : polyMul (f 0) (g 0) = polyZero := by simpa [bivMul, bivCauchy] using hfg.2
      rcases polyMul_eq_zero_iff (f 0) (g 0) hmul with hf0 | hg0
      · left; exact ⟨hf, hf0⟩
      · right; exact ⟨hg, hg0⟩
  · refine ⟨fun f hf => hf.1, ⟨isBivFinSupp_bivZero, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro h
      have h00 : bivOne (k := k) 0 0 = 0 := h.2
      simp [bivOne, polyOne] at h00
    · intro f g hf hg
      have hf1 : isBivFinSupp f := hf.1
      have hg1 : isBivFinSupp g := hg.1
      have hf2 : f 0 0 = 0 := hf.2
      have hg2 : g 0 0 = 0 := hg.2
      refine ⟨isBivFinSupp_bivAdd hf1 hg1, ?_⟩
      simp [bivAdd, polyAdd, hf2, hg2]
    · intro f g hf hg
      refine ⟨isBivFinSupp_bivMul hf.1 hg, ?_⟩
      simp [bivMul, bivCauchy, polyMul, polyCauchy, hf.2]
    · intro f g hf hg hfg
      have hmul : f 0 0 * g 0 0 = 0 := by simpa [bivMul, bivCauchy, polyMul, polyCauchy] using hfg.2
      rcases mul_eq_zero.mp hmul with hf0 | hg0
      · left; exact ⟨hf, hf0⟩
      · right; exact ⟨hg, hg0⟩
  · intro f hf
    rw [hf]
    exact ⟨isBivFinSupp_bivZero, rfl⟩
  · refine ⟨fun n => if n = 1 then polyOne else polyZero, ⟨⟨⟨1, fun n hn => if_neg (Nat.ne_of_gt hn)⟩, fun n => ?_⟩, rfl⟩, ?_⟩
    · dsimp only
      split_ifs
      · exact isFinSupp_polyOne
      · exact isFinSupp_polyZero
    · intro h
      have h10 : (if (1 : ℕ) = 1 then polyOne (R := k) else polyZero) 0 = bivZero (k := k) 1 0 :=
        congrFun (congrFun h 1) 0
      simp [polyOne, bivZero, polyZero] at h10
  · intro f hf
    exact ⟨hf.1, by simp [hf.2, polyZero]⟩
  · refine ⟨fun n => if n = 0 then polyMono 1 1 else polyZero, ⟨⟨⟨0, fun n hn => if_neg (Nat.ne_of_gt hn)⟩, fun n => ?_⟩, ?_⟩, ?_⟩
    · dsimp only
      split_ifs
      · exact isFinSupp_polyMono 1 (1 : k)
      · exact isFinSupp_polyZero
    · simp [polyMono]
    · intro h
      have h01 : (if (0 : ℕ) = 0 then polyMono (R := k) 1 1 else polyZero) 1 = polyZero (R := k) 1 :=
        congrFun h.2 1
      simp [polyMono, polyZero] at h01

end OMA.Mo256091Helper

open OMA.S_mo_256091 OMA.Mo256091Helper

theorem OMA.solution : type_of% @OMA.S_mo_256091.main :=
  ⟨part1, part2, part3, part4⟩
