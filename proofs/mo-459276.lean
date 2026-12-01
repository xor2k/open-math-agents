import OMAStatements.S_mo_459276

/-!
# Indexing integer vectors modulo a permutation group

Every vector `x : Fin k → ℕ` determines a weak-order pattern `p : Pattern k`,
assigning each coordinate its rank among the distinct values of `x`. The
coordinate group `G` acts on patterns, and any group element fixing the pattern
of `x` fixes `x` pointwise. Choosing one representative pattern per `G`-orbit
and scaling the upper-level indicator vectors by `k! / |upperSet p j|` partitions
each pattern's vectors into finitely many remainder-indexed affine blocks whose
slices at mass `m` have stars-and-bars cardinality `dim.multichoose ((m - b) / k!)`.
-/

namespace Mo459276Proof

open OMA.S_mo_459276
open scoped BigOperators

section Helpers

private lemma finset_sum_le_sum_nat {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ a ∈ s, f a ≤ g a) : ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma fin_le_sum_nat {d : ℕ} (q : Fin d → ℕ) (j : Fin d) :
    q j ≤ ∑ t : Fin d, q t := by
  rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ j)]
  exact Nat.le_add_right _ _

private lemma fin_sum_univ_succ {d : ℕ} (f : Fin (d + 1) → ℕ) :
    ∑ j : Fin (d + 1), f j = f 0 + ∑ j : Fin d, f j.succ := by
  have herase : (Finset.univ : Finset (Fin (d + 1))).erase 0 = Finset.univ.image Fin.succ := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp
    · intro j
      simp [Fin.succ_ne_zero]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0), herase,
    Finset.sum_image (by intro a _ b _ hab; exact Fin.succ_injective _ hab)]

end Helpers

section PatternTheory

/-- Weak-order pattern on `k` coordinates: a surjection onto `{0, ..., d - 1}` with `d ≤ k`. -/
structure Pattern (k : ℕ) where
  d : ℕ
  hd : d ≤ k
  f : Fin k → ℕ
  hf_lt : ∀ i, f i < d
  hf_surj : ∀ r < d, ∃ i, f i = r

lemma Pattern.ext_df {k : ℕ} {p q : Pattern k} (hd : p.d = q.d) (hf : p.f = q.f) : p = q := by
  cases p
  cases q
  simp only at hd hf
  subst hd
  subst hf
  rfl

lemma Pattern.ext_f {k : ℕ} {p q : Pattern k} (hf : p.f = q.f) : p = q := by
  have hd : p.d = q.d := by
    refine Nat.le_antisymm ?_ ?_
    · by_contra hlt
      have hlt' : q.d < p.d := Nat.lt_of_not_le hlt
      obtain ⟨i, hi⟩ := p.hf_surj q.d hlt'
      have hqi := q.hf_lt i
      rw [← hf, hi] at hqi
      exact Nat.lt_irrefl q.d hqi
    · by_contra hlt
      have hlt' : p.d < q.d := Nat.lt_of_not_le hlt
      obtain ⟨i, hi⟩ := q.hf_surj p.d hlt'
      have hpi := p.hf_lt i
      rw [hf, hi] at hpi
      exact Nat.lt_irrefl p.d hpi
  exact Pattern.ext_df hd hf

instance instFinitePattern (k : ℕ) : Finite (Pattern k) := by
  refine Finite.of_injective
    (fun p : Pattern k =>
      ((⟨p.d, Nat.lt_succ_of_le p.hd⟩ : Fin (k + 1)),
       fun i : Fin k => (⟨p.f i, lt_of_lt_of_le (p.hf_lt i) (Nat.le_succ_of_le p.hd)⟩ : Fin (k + 1))))
    ?_
  intro p q h
  have h1 : p.d = q.d := by
    have := congr_arg (fun z => (z.1 : ℕ)) h
    simpa using this
  have h2 : p.f = q.f := by
    ext i
    have := congr_arg (fun z => (z.2 i : ℕ)) h
    simpa using this
  exact Pattern.ext_df h1 h2

def Pattern.act {k : ℕ} (g : Equiv.Perm (Fin k)) (p : Pattern k) : Pattern k where
  d := p.d
  hd := p.hd
  f i := p.f (g i)
  hf_lt i := p.hf_lt (g i)
  hf_surj r hr := by
    obtain ⟨i, hi⟩ := p.hf_surj r hr
    exact ⟨g⁻¹ i, by simpa using hi⟩

lemma Pattern.act_one {k : ℕ} (p : Pattern k) : Pattern.act 1 p = p :=
  Pattern.ext_f rfl

lemma Pattern.act_mul {k : ℕ} (g₁ g₂ : Equiv.Perm (Fin k)) (p : Pattern k) :
    Pattern.act (g₁ * g₂) p = Pattern.act g₂ (Pattern.act g₁ p) :=
  Pattern.ext_f rfl

def patSetoid {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) : Setoid (Pattern k) where
  r p q := ∃ g ∈ G, Pattern.act g p = q
  iseqv :=
    { refl := fun p => ⟨1, G.one_mem, Pattern.act_one p⟩
      symm := by
        rintro p q ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        rw [← Pattern.act_mul, mul_inv_cancel, Pattern.act_one]
      trans := by
        rintro p q s ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
        refine ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, ?_⟩
        rw [Pattern.act_mul] }

private lemma finset_card_filter_lt_surj :
    ∀ (n : ℕ) (S : Finset ℕ), S.card = n → ∀ r < n, ∃ v ∈ S, (S.filter (· < v)).card = r := by
  intro n
  induction n with
  | zero =>
    intro S _ r hr
    exact absurd hr (Nat.not_lt_zero r)
  | succ n ih =>
    intro S hcard r hr
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let M : ℕ := S.max' hne
    have hMmem : M ∈ S := Finset.max'_mem S hne
    have hfilt : S.filter (· < M) = S.erase M := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hyS, hyM⟩
        exact ⟨Nat.ne_of_lt hyM, hyS⟩
      · rintro ⟨hneM, hyS⟩
        refine ⟨hyS, lt_of_le_of_ne (Finset.le_max' S y hyS) hneM⟩
    have hMcard : (S.filter (· < M)).card = n := by
      rw [hfilt, Finset.card_erase_of_mem hMmem, hcard, Nat.add_sub_cancel]
    by_cases hrn : r = n
    · subst hrn
      exact ⟨M, hMmem, hMcard⟩
    · have hrlt : r < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hrn
      have hecard : (S.erase M).card = n := by
        rw [Finset.card_erase_of_mem hMmem, hcard, Nat.add_sub_cancel]
      obtain ⟨v, hvE, hvcard⟩ := ih (S.erase M) hecard r hrlt
      have hvS : v ∈ S := Finset.erase_subset M S hvE
      have hvltM : v < M := lt_of_le_of_ne (Finset.le_max' S v hvS) (Finset.ne_of_mem_erase hvE)
      have hfilt_v : (S.erase M).filter (· < v) = S.filter (· < v) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hyS⟩, hyv⟩
          exact ⟨hyS, hyv⟩
        · rintro ⟨hyS, hyv⟩
          exact ⟨⟨Nat.ne_of_lt (lt_trans hyv hvltM), hyS⟩, hyv⟩
      rw [hfilt_v] at hvcard
      exact ⟨v, hvS, hvcard⟩

def patternOf {k : ℕ} (x : Fin k → ℕ) : Pattern k where
  d := (Finset.univ.image x).card
  hd := by
    calc (Finset.univ.image x).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
  f i := ((Finset.univ.image x).filter (· < x i)).card
  hf_lt i := by
    have hsub : (Finset.univ.image x).filter (· < x i) ⊂ Finset.univ.image x := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      refine ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), ?_⟩
      simp
    exact Finset.card_lt_card hsub
  hf_surj r hr := by
    obtain ⟨v, hv, hvc⟩ := finset_card_filter_lt_surj _ (Finset.univ.image x) rfl r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨i, hvc⟩

lemma patternOf_mono {k : ℕ} (x : Fin k → ℕ) (i j : Fin k) :
    x i ≤ x j ↔ (patternOf x).f i ≤ (patternOf x).f j := by
  constructor
  · intro hij
    change ((Finset.univ.image x).filter (· < x i)).card ≤
      ((Finset.univ.image x).filter (· < x j)).card
    refine Finset.card_le_card ?_
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, lt_of_lt_of_le hy.2 hij⟩
  · intro hij
    by_contra hnot
    have hlt : x j < x i := Nat.lt_of_not_le hnot
    have hsub : (Finset.univ.image x).filter (· < x j) ⊂
        (Finset.univ.image x).filter (· < x i) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x j, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ j), hlt⟩
        · simp
      · intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, lt_trans hy.2 hlt⟩
    exact Nat.not_le_of_lt (Finset.card_lt_card hsub) hij

lemma patternOf_eq_of_mono {k : ℕ} {x : Fin k → ℕ} {p : Pattern k}
    (hmono : ∀ i j, x i ≤ x j ↔ p.f i ≤ p.f j) : p = patternOf x := by
  have hrank : ∀ r : ℕ, ∀ i : Fin k, p.f i = r ↔ (patternOf x).f i = r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i
      constructor
      · intro hpi
        by_contra hne
        rcases Nat.lt_trichotomy ((patternOf x).f i) r with hlt | heq | hgt
        · have h1 := (ih _ hlt i).mpr rfl
          omega
        · exact hne heq
        · obtain ⟨j, hj⟩ := (patternOf x).hf_surj r (lt_trans hgt ((patternOf x).hf_lt i))
          have hnot_le : ¬ (patternOf x).f i ≤ (patternOf x).f j := by omega
          have hxji : x j < x i := Nat.lt_of_not_le (fun hle => hnot_le ((patternOf_mono x i j).mp hle))
          have hpji : p.f j < p.f i := by
            by_contra hpnot
            have hpij : p.f i ≤ p.f j := Nat.le_of_not_lt hpnot
            exact Nat.not_le_of_lt hxji ((hmono i j).mpr hpij)
          rw [hpi] at hpji
          have h2 := (ih _ hpji j).mp rfl
          omega
      · intro hqi
        by_contra hne
        rcases Nat.lt_trichotomy (p.f i) r with hlt | heq | hgt
        · have h1 := (ih _ hlt i).mp rfl
          omega
        · exact hne heq
        · obtain ⟨j, hj⟩ := p.hf_surj r (lt_trans hgt (p.hf_lt i))
          have hnot_le : ¬ p.f i ≤ p.f j := by omega
          have hxji : x j < x i := Nat.lt_of_not_le (fun hle => hnot_le ((hmono i j).mp hle))
          have hqji : (patternOf x).f j < (patternOf x).f i := by
            by_contra hqnot
            have hqij : (patternOf x).f i ≤ (patternOf x).f j := Nat.le_of_not_lt hqnot
            exact Nat.not_le_of_lt hxji ((patternOf_mono x i j).mpr hqij)
          rw [hqi] at hqji
          have h2 := (ih _ hqji j).mpr rfl
          omega
  refine Pattern.ext_f ?_
  ext i
  exact ((hrank (p.f i) i).mp rfl).symm

lemma patternOf_act {k : ℕ} (g : Equiv.Perm (Fin k)) (x : Fin k → ℕ) :
    patternOf (fun i => x (g i)) = Pattern.act g (patternOf x) := by
  symm
  refine patternOf_eq_of_mono ?_
  intro i j
  exact patternOf_mono x (g i) (g j)

lemma eq_of_orbitEq_of_patternOf_eq {k : ℕ} {G : Subgroup (Equiv.Perm (Fin k))}
    {x y : Fin k → ℕ} (horb : orbitEq G x y) (hpat : patternOf x = patternOf y) :
    y = x := by
  obtain ⟨g, _, hgy⟩ := horb
  have hact : Pattern.act g (patternOf x) = patternOf x := by
    have hy : y = fun i => x (g i) := funext hgy
    calc Pattern.act g (patternOf x) = patternOf y := by rw [hy, patternOf_act]
      _ = patternOf x := hpat.symm
  ext i
  have hfi : (patternOf x).f (g i) = (patternOf x).f i := by
    have := congr_arg (fun p : Pattern k => p.f i) hact
    simpa [Pattern.act] using this
  have h1 : x (g i) ≤ x i := (patternOf_mono x (g i) i).mpr (le_of_eq hfi)
  have h2 : x i ≤ x (g i) := (patternOf_mono x i (g i)).mpr (le_of_eq hfi.symm)
  rw [hgy i]
  exact Nat.le_antisymm h1 h2

end PatternTheory

section BlocksAndBijection

def upperSet {k : ℕ} (p : Pattern k) (j : Fin p.d) : Finset (Fin k) :=
  Finset.univ.filter (fun i => j.val ≤ p.f i)

lemma upperSet_card_pos {k : ℕ} (p : Pattern k) (j : Fin p.d) : 0 < (upperSet p j).card := by
  obtain ⟨i, hi⟩ := p.hf_surj j.val j.isLt
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_eq hi.symm⟩⟩

lemma upperSet_card_le {k : ℕ} (p : Pattern k) (j : Fin p.d) : (upperSet p j).card ≤ k := by
  calc (upperSet p j).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := Finset.card_fin k

lemma upperSet_card_dvd_factorial {k : ℕ} (p : Pattern k) (j : Fin p.d) :
    (upperSet p j).card ∣ k.factorial :=
  Nat.dvd_factorial (upperSet_card_pos p j) (upperSet_card_le p j)

def scale {k : ℕ} (p : Pattern k) (j : Fin p.d) : ℕ :=
  k.factorial / (upperSet p j).card

lemma scale_pos {k : ℕ} (p : Pattern k) (j : Fin p.d) : 0 < scale p j :=
  Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos k) (upperSet_card_dvd_factorial p j))
    (upperSet_card_pos p j)

lemma upperSet_card_mul_scale {k : ℕ} (p : Pattern k) (j : Fin p.d) :
    (upperSet p j).card * scale p j = k.factorial :=
  Nat.mul_div_cancel' (upperSet_card_dvd_factorial p j)

abbrev Rem {k : ℕ} (p : Pattern k) := (j : Fin p.d) → Fin (scale p j)

def mkBlock {k : ℕ} (p : Pattern k) (rem : Rem p) : OrbitBlock k where
  dim := p.d
  base i := p.f i + ∑ j : Fin p.d, if j.val ≤ p.f i then (rem j).val else 0
  direction j i := if j.val ≤ p.f i then scale p j else 0

lemma mkBlock_direction_sum {k : ℕ} (p : Pattern k) (rem : Rem p) (j : Fin p.d) :
    ∑ t : Fin k, (mkBlock p rem).direction j t = k.factorial := by
  change ∑ t : Fin k, (if j.val ≤ p.f t then scale p j else 0) = k.factorial
  rw [← Finset.sum_filter (p := fun t : Fin k => j.val ≤ p.f t)]
  change ∑ _t ∈ upperSet p j, scale p j = k.factorial
  rw [Finset.sum_const, smul_eq_mul, upperSet_card_mul_scale]

lemma mkBlock_decode_eq_of_eq {k : ℕ} {p₁ p₂ : Pattern k} {rem₁ : Rem p₁} {rem₂ : Rem p₂}
    (hp : p₁ = p₂) (hrem : HEq rem₁ rem₂)
    (q₁ : Fin (mkBlock p₁ rem₁).dim → ℕ) (q₂ : Fin (mkBlock p₂ rem₂).dim → ℕ)
    (hq : HEq q₁ q₂) :
    (mkBlock p₁ rem₁).decode q₁ = (mkBlock p₂ rem₂).decode q₂ := by
  subst hp
  cases hrem
  cases hq
  rfl

def blockVal {k : ℕ} (p : Pattern k) (rem : Rem p) (q : Fin p.d → ℕ) (r : ℕ) : ℕ :=
  r + ∑ j : Fin p.d, if j.val ≤ r then (rem j).val + q j * scale p j else 0

lemma mkBlock_decode_eq_blockVal {k : ℕ} (p : Pattern k) (rem : Rem p) (q : Fin p.d → ℕ)
    (i : Fin k) :
    (mkBlock p rem).decode q i = blockVal p rem q (p.f i) := by
  change p.f i + (∑ j : Fin p.d, if j.val ≤ p.f i then (rem j).val else 0) +
    (∑ j : Fin p.d, q j * if j.val ≤ p.f i then scale p j else 0) =
    p.f i + ∑ j : Fin p.d, if j.val ≤ p.f i then (rem j).val + q j * scale p j else 0
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val ≤ p.f i <;> simp [hj]

lemma blockVal_strictMono {k : ℕ} (p : Pattern k) (rem : Rem p) (q : Fin p.d → ℕ) :
    StrictMono (blockVal p rem q) := by
  intro r₁ r₂ hlt
  unfold blockVal
  have hsum : (∑ j : Fin p.d, if j.val ≤ r₁ then (rem j).val + q j * scale p j else 0) ≤
      ∑ j : Fin p.d, if j.val ≤ r₂ then (rem j).val + q j * scale p j else 0 := by
    refine finset_sum_le_sum_nat Finset.univ _ _ fun j _ => ?_
    by_cases h1 : j.val ≤ r₁
    · have h2 : j.val ≤ r₂ := le_trans h1 hlt.le
      simp [h1, h2]
    · simp [h1]
  omega

lemma patternOf_mkBlock_decode {k : ℕ} (p : Pattern k) (rem : Rem p) (q : Fin p.d → ℕ) :
    patternOf ((mkBlock p rem).decode q) = p := by
  symm
  refine patternOf_eq_of_mono ?_
  intro i t
  rw [mkBlock_decode_eq_blockVal, mkBlock_decode_eq_blockVal]
  exact (blockVal_strictMono p rem q).le_iff_le

lemma exists_unique_rem_q_of_patternOf {k : ℕ} {p : Pattern k} {x : Fin k → ℕ}
    (hpx : patternOf x = p) :
    ∃! rq : Σ' _rem : Rem p, (Fin p.d → ℕ), (mkBlock p rq.1).decode rq.2 = x := by
  have hx_eq_of_pf : ∀ i t : Fin k, p.f i = p.f t → x i = x t := by
    intro i t hit
    have hi : (patternOf x).f i = (patternOf x).f t := by rw [hpx, hit]
    have h1 : x i ≤ x t := (patternOf_mono x i t).mpr (le_of_eq hi)
    have h2 : x t ≤ x i := (patternOf_mono x t i).mpr (le_of_eq hi.symm)
    exact Nat.le_antisymm h1 h2
  have hx_lt_of_pf : ∀ i t : Fin k, p.f i < p.f t → x i < x t := by
    intro i t hit
    have hi : (patternOf x).f i < (patternOf x).f t := by rw [hpx]; exact hit
    by_contra hnot
    have hle : x t ≤ x i := Nat.le_of_not_lt hnot
    exact Nat.not_le_of_lt hi ((patternOf_mono x t i).mp hle)
  let rep : Fin p.d → Fin k := fun r => Classical.choose (p.hf_surj r.val r.isLt)
  have hrep : ∀ r : Fin p.d, p.f (rep r) = r.val :=
    fun r => Classical.choose_spec (p.hf_surj r.val r.isLt)
  let valAt : Fin p.d → ℕ := fun r => x (rep r)
  have hx_valAt : ∀ i : Fin k, x i = valAt ⟨p.f i, p.hf_lt i⟩ := by
    intro i
    apply hx_eq_of_pf
    rw [hrep]
  have hvalAt_lt : ∀ r₁ r₂ : Fin p.d, r₁.val < r₂.val → valAt r₁ < valAt r₂ := by
    intro r₁ r₂ hlt
    apply hx_lt_of_pf
    rw [hrep, hrep]
    exact hlt
  let step : Fin p.d → ℕ := fun r =>
    match hr : r.val with
    | 0 => valAt r
    | s + 1 => valAt r - valAt ⟨s, by omega⟩ - 1
  have hvalAt_sum : ∀ r (hr : r < p.d),
      valAt ⟨r, hr⟩ = r + ∑ j : Fin p.d, if j.val ≤ r then step j else 0 := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hsum : (∑ j : Fin p.d, if j.val ≤ 0 then step j else 0) = step ⟨0, hr⟩ := by
        rw [Finset.sum_eq_single ⟨0, hr⟩]
        · simp
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
          have hnot : ¬ j.val ≤ 0 := by omega
          simp [hnot]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [zero_add, hsum]
    | succ r ih =>
      intro hr
      have hr' : r < p.d := Nat.lt_of_succ_lt hr
      have ih' := ih hr'
      have hsplit :
          (∑ j : Fin p.d, if j.val ≤ r + 1 then step j else 0) =
            (∑ j : Fin p.d, if j.val ≤ r then step j else 0) + step ⟨r + 1, hr⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r + 1, hr⟩ : Fin p.d))]
        have hself : (if (⟨r + 1, hr⟩ : Fin p.d).val ≤ r + 1 then step ⟨r + 1, hr⟩ else 0) =
            step ⟨r + 1, hr⟩ := by simp
        rw [hself, add_comm (step ⟨r + 1, hr⟩)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r + 1, hr⟩ : Fin p.d))]
        have hself0 : (if (⟨r + 1, hr⟩ : Fin p.d).val ≤ r then step ⟨r + 1, hr⟩ else 0) = 0 := by
          simp
        rw [hself0, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j.val ≠ r + 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hjr : j.val ≤ r
        · have hjr1 : j.val ≤ r + 1 := Nat.le_succ_of_le hjr
          simp [hjr, hjr1]
        · have hjr1 : ¬ j.val ≤ r + 1 := by omega
          simp [hjr, hjr1]
      have hlt_step : valAt ⟨r, hr'⟩ < valAt ⟨r + 1, hr⟩ := hvalAt_lt _ _ (Nat.lt_succ_self r)
      have hstep_eq : step ⟨r + 1, hr⟩ = valAt ⟨r + 1, hr⟩ - valAt ⟨r, hr'⟩ - 1 := by
        simp [step]
      rw [hsplit, hstep_eq]
      omega
  let rem₀ : Rem p := fun j => ⟨step j % scale p j, Nat.mod_lt _ (scale_pos p j)⟩
  let q₀ : Fin p.d → ℕ := fun j => step j / scale p j
  refine ⟨⟨rem₀, q₀⟩, ?_, ?_⟩
  · ext i
    rw [mkBlock_decode_eq_blockVal, hx_valAt i]
    unfold blockVal
    rw [hvalAt_sum (p.f i) (p.hf_lt i)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val ≤ p.f i
    · simp only [hj, ↓reduceIte, rem₀, q₀]
      rw [add_comm, mul_comm, Nat.div_add_mod]
    · simp [hj]
  · rintro ⟨rem₁, q₁⟩ hdec
    have hval_eq : ∀ r (hr : r < p.d),
        (rem₁ ⟨r, hr⟩).val + q₁ ⟨r, hr⟩ * scale p ⟨r, hr⟩ =
          (rem₀ ⟨r, hr⟩).val + q₀ ⟨r, hr⟩ * scale p ⟨r, hr⟩ := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro hr
        have heq_r : blockVal p rem₁ q₁ r = blockVal p rem₀ q₀ r := by
          have hi : (mkBlock p rem₁).decode q₁ (rep ⟨r, hr⟩) = x (rep ⟨r, hr⟩) :=
            congr_fun hdec (rep ⟨r, hr⟩)
          rw [mkBlock_decode_eq_blockVal, hrep] at hi
          have h0 : blockVal p rem₀ q₀ r = x (rep ⟨r, hr⟩) := by
            have hxr : x (rep ⟨r, hr⟩) = valAt ⟨r, hr⟩ := by
              rw [hx_valAt]
              congr 1
              exact Fin.ext (hrep ⟨r, hr⟩)
            rw [hxr]
            unfold blockVal
            rw [hvalAt_sum r hr]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j.val ≤ r
            · simp only [hj, ↓reduceIte, rem₀, q₀]
              rw [add_comm, mul_comm, Nat.div_add_mod]
            · simp [hj]
          rw [hi, h0]
        unfold blockVal at heq_r
        have hsum_eq :
            ∑ j : Fin p.d, (if j.val ≤ r then (rem₁ j).val + q₁ j * scale p j else 0) =
              ∑ j : Fin p.d, (if j.val ≤ r then (rem₀ j).val + q₀ j * scale p j else 0) := by
          omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r, hr⟩ : Fin p.d)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r, hr⟩ : Fin p.d))] at hsum_eq
        have hrest :
            ∑ j ∈ Finset.univ.erase (⟨r, hr⟩ : Fin p.d),
                (if j.val ≤ r then (rem₁ j).val + q₁ j * scale p j else 0) =
              ∑ j ∈ Finset.univ.erase (⟨r, hr⟩ : Fin p.d),
                (if j.val ≤ r then (rem₀ j).val + q₀ j * scale p j else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjne : j.val ≠ r := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          by_cases hjr : j.val ≤ r
          · have hjlt : j.val < r := lt_of_le_of_ne hjr hjne
            have hjj := ih j.val hjlt j.isLt
            simp only [hjr, ↓reduceIte]
            exact hjj
          · simp [hjr]
        rw [hrest] at hsum_eq
        simp only [le_refl, ↓reduceIte] at hsum_eq
        omega
    have hrem : rem₁ = rem₀ := by
      ext j
      have heqj : (rem₁ j).val + q₁ j * scale p j = (rem₀ j).val + q₀ j * scale p j := by
        simpa using hval_eq j.val j.isLt
      have h1lt : (rem₁ j).val < scale p j := (rem₁ j).isLt
      have h0lt : (rem₀ j).val < scale p j := (rem₀ j).isLt
      have hmod1 : ((rem₁ j).val + q₁ j * scale p j) % scale p j = (rem₁ j).val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1lt]
      have hmod0 : ((rem₀ j).val + q₀ j * scale p j) % scale p j = (rem₀ j).val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0lt]
      rw [← hmod1, heqj, hmod0]
    have hq : q₁ = q₀ := by
      ext j
      have heqj : (rem₁ j).val + q₁ j * scale p j = (rem₀ j).val + q₀ j * scale p j := by
        simpa using hval_eq j.val j.isLt
      have hremj : (rem₁ j).val = (rem₀ j).val := congr_arg Fin.val (congr_fun hrem j)
      rw [hremj] at heqj
      have hmul : q₁ j * scale p j = q₀ j * scale p j := by omega
      exact Nat.mul_right_cancel (scale_pos p j) hmul
    subst hrem
    subst hq
    rfl

end BlocksAndBijection

section StarsAndBars

private lemma fin_sum_eq_zero_imp {d : ℕ} {q : Fin d → ℕ} (hq : ∑ j, q j = 0) :
    ∀ j, q j = 0 := by
  intro j
  have hle : q j ≤ ∑ t, q t := fin_le_sum_nat q j
  omega

private abbrev sumSlice (d N : ℕ) := {q : Fin d → ℕ // ∑ j, q j = N}

private lemma finite_sumSlice (d N : ℕ) : Finite (sumSlice d N) := by
  refine Finite.of_injective
    (fun q : sumSlice d N =>
      fun j : Fin d =>
        (⟨q.1 j, Nat.lt_succ_of_le (by
          have hle : q.1 j ≤ ∑ t, q.1 t := fin_le_sum_nat q.1 j
          omega)⟩ : Fin (N + 1)))
    ?_
  intro q₁ q₂ h
  apply Subtype.ext
  ext j
  have := congr_arg (fun z => (z j : ℕ)) h
  simpa using this

private theorem sumSliceZeroLeft (N : ℕ) : sumSlice 0 (N + 1) → False :=
  fun q => by
    have h := q.2
    simp at h

private def sumSliceSuccZero (d : ℕ) : sumSlice (d + 1) 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ => 0, by simp⟩
  left_inv q := by
    apply Subtype.ext
    ext j
    exact (fin_sum_eq_zero_imp q.2 j).symm
  right_inv _ := rfl

private def sumSliceZeroZero : sumSlice 0 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun j => Fin.elim0 j, by simp⟩
  left_inv q := by
    apply Subtype.ext
    ext j
    exact Fin.elim0 j
  right_inv _ := rfl

private def sumSliceSuccSucc (d N : ℕ) :
    sumSlice (d + 1) (N + 1) ≃ sumSlice d (N + 1) ⊕ sumSlice (d + 1) N where
  toFun q :=
    if h0 : q.1 0 = 0 then
      Sum.inl ⟨fun j => q.1 j.succ, by
        have h := q.2
        rw [fin_sum_univ_succ, h0, zero_add] at h
        exact h⟩
    else
      Sum.inr ⟨fun j => if j = 0 then q.1 0 - 1 else q.1 j, by
        have h := q.2
        rw [fin_sum_univ_succ] at h ⊢
        simp only [↓reduceIte, Fin.succ_ne_zero]
        omega⟩
  invFun
    | Sum.inl r => ⟨Fin.cons 0 r.1, by
        rw [fin_sum_univ_succ]
        simpa using r.2⟩
    | Sum.inr r => ⟨fun j => if j = 0 then r.1 0 + 1 else r.1 j, by
        have h := r.2
        rw [fin_sum_univ_succ] at h ⊢
        simp only [↓reduceIte, Fin.succ_ne_zero]
        omega⟩
  left_inv q := by
    by_cases h0 : q.1 0 = 0
    · simp only [h0, ↓reduceDIte]
      apply Subtype.ext
      ext j
      refine Fin.cases ?_ ?_ j
      · simpa using h0.symm
      · intro j'
        simp
    · simp only [h0, ↓reduceDIte]
      apply Subtype.ext
      ext j
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte]
        omega
      · simp [hj]
  right_inv
    | Sum.inl r => by
      simp only [Fin.cons_zero, ↓reduceDIte]
      rfl
    | Sum.inr r => by
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      ext j
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]

lemma card_fin_sum_eq (d N : ℕ) :
    Nat.card {q : Fin d → ℕ // ∑ j, q j = N} = d.multichoose N := by
  induction d generalizing N with
  | zero =>
    cases N with
    | zero =>
      rw [Nat.multichoose_zero_right]
      change Nat.card (sumSlice 0 0) = 1
      rw [Nat.card_congr sumSliceZeroZero, Nat.card_unique]
    | succ N =>
      rw [Nat.multichoose_zero_succ]
      change Nat.card (sumSlice 0 (N + 1)) = 0
      have : IsEmpty (sumSlice 0 (N + 1)) := ⟨sumSliceZeroLeft N⟩
      exact Nat.card_eq_zero.mpr (Or.inl this)
  | succ d ih =>
    induction N with
    | zero =>
      rw [Nat.multichoose_zero_right]
      change Nat.card (sumSlice (d + 1) 0) = 1
      rw [Nat.card_congr (sumSliceSuccZero d), Nat.card_unique]
    | succ N ihN =>
      rw [Nat.multichoose_succ_succ]
      change Nat.card (sumSlice (d + 1) (N + 1)) =
        d.multichoose (N + 1) + (d + 1).multichoose N
      have := finite_sumSlice d (N + 1)
      have := finite_sumSlice (d + 1) N
      rw [Nat.card_congr (sumSliceSuccSucc d N), Nat.card_sum, ih (N + 1), ihN]

lemma decode_sum_eq {k : ℕ} (r : OrbitBlock k)
    (hdir : ∀ j, ∑ t, r.direction j t = k.factorial) (q : Fin r.dim → ℕ) :
    ∑ t, r.decode q t = (∑ t, r.base t) + (∑ j, q j) * k.factorial := by
  simp only [OrbitBlock.decode, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, hdir j]

lemma card_decode_sum_eq {k : ℕ} (r : OrbitBlock k)
    (hdir : ∀ j, ∑ t, r.direction j t = k.factorial) (m : ℕ) :
    Nat.card {q : Fin r.dim → ℕ // ∑ t, r.decode q t = m} = r.sizeAt m := by
  unfold OrbitBlock.sizeAt
  set b : ℕ := ∑ t, r.base t
  by_cases hcond : b ≤ m ∧ k.factorial ∣ m - b
  · rw [if_pos hcond]
    set N : ℕ := (m - b) / k.factorial
    have hN : N * k.factorial = m - b := Nat.div_mul_cancel hcond.2
    have hiff : ∀ q : Fin r.dim → ℕ, (∑ t, r.decode q t = m) ↔ (∑ j, q j = N) := by
      intro q
      rw [decode_sum_eq r hdir q]
      constructor
      · intro h
        have hmul : (∑ j, q j) * k.factorial = N * k.factorial := by omega
        exact Nat.mul_right_cancel (Nat.factorial_pos k) hmul
      · intro h
        rw [h, hN]
        omega
    let e : {q : Fin r.dim → ℕ // ∑ t, r.decode q t = m} ≃
        {q : Fin r.dim → ℕ // ∑ j, q j = N} :=
      { toFun := fun q => ⟨q.1, (hiff q.1).mp q.2⟩
        invFun := fun q => ⟨q.1, (hiff q.1).mpr q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_fin_sum_eq]
  · rw [if_neg hcond]
    have hempty : IsEmpty {q : Fin r.dim → ℕ // ∑ t, r.decode q t = m} := by
      refine ⟨fun q => hcond ?_⟩
      have h := q.2
      rw [decode_sum_eq r hdir q.1] at h
      refine ⟨by omega, ⟨∑ j, q.1 j, ?_⟩⟩
      rw [mul_comm]
      omega
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

end StarsAndBars

private lemma sigma_snd_heq {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (h : (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩) : HEq b₁ b₂ := by
  cases h; rfl

private lemma sigma_mk_eq_of_heq {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (ha : a₁ = a₂) (hb : HEq b₁ b₂) :
    (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩ := by
  subst ha; cases hb; rfl

private lemma psigma_fst_eq {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (h : (⟨a₁, b₁⟩ : Σ' a, β a) = ⟨a₂, b₂⟩) : a₁ = a₂ := by
  cases h; rfl

private lemma psigma_snd_heq {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (h : (⟨a₁, b₁⟩ : Σ' a, β a) = ⟨a₂, b₂⟩) : HEq b₁ b₂ := by
  cases h; rfl

private lemma fin_heq_val {n m : ℕ} {a : Fin n} {b : Fin m} (h : n = m) (hab : HEq a b) :
    a.val = b.val := by
  subst h; cases hab; rfl

private lemma cast_heq_self {α β : Type} (h : α = β) (x : α) : HEq x (cast h x) := by
  subst h; rfl

theorem main_proof : ∀ (k : ℕ) (G : Subgroup (Equiv.Perm (Fin k))),
    ∃ (s : ℕ) (rows : Fin s → OrbitBlock k),
      (∀ i, (rows i).dim ≤ k) ∧
      (∀ i j, ∑ t, (rows i).direction j t = k.factorial) ∧
      (∀ x : Fin k → ℕ, ∃! c : Σ i, Fin (rows i).dim → ℕ,
        orbitEq G x ((rows c.1).decode c.2)) ∧
      (∀ i m, Nat.card {q : Fin (rows i).dim → ℕ // ∑ t, (rows i).decode q t = m} =
        (rows i).sizeAt m) := by
  intro k G
  let Q := Quotient (patSetoid G)
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ u : Q, Fintype (Rem (Quotient.out u)) := fun _ => Fintype.ofFinite _
  let RowIdx := Σ u : Q, Rem (Quotient.out u)
  let s : ℕ := Fintype.card RowIdx
  let e : Fin s ≃ RowIdx := (Fintype.equivFin RowIdx).symm
  let rows : Fin s → OrbitBlock k :=
    fun idx => mkBlock (Quotient.out (e idx).1) (e idx).2
  refine ⟨s, rows, ?_, ?_, ?_, ?_⟩
  · intro idx
    exact (Quotient.out (e idx).1).hd
  · intro idx j
    exact mkBlock_direction_sum (Quotient.out (e idx).1) (e idx).2 j
  · intro x
    let u : Q := ⟦patternOf x⟧
    let p : Pattern k := Quotient.out u
    have hrel : patSetoid G (patternOf x) p := Quotient.exact (Quotient.out_eq u).symm
    obtain ⟨g, hgG, hgp⟩ := hrel
    let y : Fin k → ℕ := fun i => x (g i)
    have horb : orbitEq G x y := ⟨g, hgG, fun _ => rfl⟩
    have hpaty : patternOf y = p := by
      rw [← hgp]
      exact patternOf_act g x
    obtain ⟨⟨rem, q⟩, hdec, _huniq⟩ := exists_unique_rem_q_of_patternOf hpaty
    let idx : Fin s := e.symm ⟨u, rem⟩
    have heidx : e idx = ⟨u, rem⟩ := e.apply_symm_apply ⟨u, rem⟩
    have hu_idx : (e idx).1 = u := congr_arg Sigma.fst heidx
    have hrem_idx : HEq (e idx).2 rem :=
      @sigma_snd_heq Q (fun u => Rem (Quotient.out u)) _ _ _ _ heidx
    have hp_idx : Quotient.out (e idx).1 = p := by
      change Quotient.out (e idx).1 = Quotient.out u
      rw [hu_idx]
    have hdim_idx : (rows idx).dim = p.d := by
      change (Quotient.out (e idx).1).d = p.d
      rw [hp_idx]
    let q' : Fin (rows idx).dim → ℕ := fun j => q ⟨j.val, hdim_idx ▸ j.isLt⟩
    have hq'_heq : HEq q' q := by
      refine Function.hfunext (by rw [hdim_idx]) ?_
      intro a b hab
      have hval : a.val = b.val := fin_heq_val hdim_idx hab
      have hfin : (⟨a.val, hdim_idx ▸ a.isLt⟩ : Fin p.d) = b := Fin.ext hval
      exact heq_of_eq (by dsimp [q']; rw [hfin])
    have hdec' : (rows idx).decode q' = y := by
      have h1 : (rows idx).decode q' = (mkBlock p rem).decode q :=
        mkBlock_decode_eq_of_eq hp_idx hrem_idx q' q hq'_heq
      rw [h1]
      exact hdec
    refine ⟨⟨idx, q'⟩, ?_, ?_⟩
    · change orbitEq G x ((rows idx).decode q')
      rw [hdec']
      exact horb
    · rintro ⟨idx₂, q₂⟩ horb₂
      let u₂ : Q := (e idx₂).1
      let rem₂ : Rem (Quotient.out u₂) := (e idx₂).2
      let p₂ : Pattern k := Quotient.out u₂
      have hpat₂ : patternOf ((rows idx₂).decode q₂) = p₂ :=
        patternOf_mkBlock_decode p₂ rem₂ q₂
      obtain ⟨g₂, hg₂G, hg₂⟩ := horb₂
      have horb_pat : patSetoid G (patternOf x) p₂ := by
        refine ⟨g₂, hg₂G, ?_⟩
        rw [← patternOf_act g₂ x, ← hpat₂]
        congr 1
        ext t
        exact (hg₂ t).symm
      have hu_eq : u = u₂ := by
        calc u = ⟦patternOf x⟧ := rfl
          _ = ⟦p₂⟧ := Quotient.sound horb_pat
          _ = u₂ := Quotient.out_eq u₂
      have hp₂_eq : p₂ = p := by
        change Quotient.out u₂ = Quotient.out u
        rw [hu_eq]
      have heq_y : (rows idx₂).decode q₂ = y := by
        apply eq_of_orbitEq_of_patternOf_eq (G := G)
        · obtain ⟨g₁, hg₁G, hg₁⟩ := horb
          refine ⟨g₁⁻¹ * g₂, G.mul_mem (G.inv_mem hg₁G) hg₂G, ?_⟩
          intro t
          have h1 : (rows idx₂).decode q₂ t = x (g₂ t) := hg₂ t
          have h2 : y ((g₁⁻¹ * g₂) t) = x (g₁ ((g₁⁻¹ * g₂) t)) := hg₁ ((g₁⁻¹ * g₂) t)
          rw [h1, h2]
          simp [Equiv.Perm.mul_apply]
        · rw [hpat₂, hp₂_eq, hpaty]
      have hRem_eq : Rem (Quotient.out u₂) = Rem p := by rw [← hp₂_eq]
      let rem₂' : Rem p := cast hRem_eq rem₂
      have hrem₂_heq : HEq rem₂ rem₂' := cast_heq_self hRem_eq rem₂
      have hdim_idx₂ : (rows idx₂).dim = p.d := by
        change p₂.d = p.d
        rw [hp₂_eq]
      let q₂' : Fin p.d → ℕ := fun j => q₂ ⟨j.val, hdim_idx₂.symm ▸ j.isLt⟩
      have hq₂_heq : HEq q₂ q₂' := by
        refine Function.hfunext (by rw [hdim_idx₂]) ?_
        intro a b hab
        have hval : a.val = b.val := fin_heq_val hdim_idx₂ hab
        have hfin : (⟨b.val, hdim_idx₂.symm ▸ b.isLt⟩ : Fin (rows idx₂).dim) = a := Fin.ext hval.symm
        exact heq_of_eq (by dsimp [q₂']; rw [hfin])
      have hdec₂ : (mkBlock p rem₂').decode q₂' = y := by
        have h1 : (rows idx₂).decode q₂ = (mkBlock p rem₂').decode q₂' :=
          mkBlock_decode_eq_of_eq hp₂_eq hrem₂_heq q₂ q₂' hq₂_heq
        rw [← h1]
        exact heq_y
      obtain ⟨⟨rem_u, q_u⟩, _, huniq⟩ := exists_unique_rem_q_of_patternOf hpaty
      have h1 : (⟨rem, q⟩ : Σ' rem : Rem p, (Fin p.d → ℕ)) = ⟨rem_u, q_u⟩ :=
        huniq ⟨rem, q⟩ hdec
      have h2 : (⟨rem₂', q₂'⟩ : Σ' rem : Rem p, (Fin p.d → ℕ)) = ⟨rem_u, q_u⟩ :=
        huniq ⟨rem₂', q₂'⟩ hdec₂
      have h12 : (⟨rem, q⟩ : Σ' rem : Rem p, (Fin p.d → ℕ)) = ⟨rem₂', q₂'⟩ := h1.trans h2.symm
      have hrem_eq : rem = rem₂' := psigma_fst_eq h12
      have hq_eq : HEq q q₂' := psigma_snd_heq h12
      have hidx_final : idx₂ = idx := by
        apply e.injective
        rw [heidx]
        refine sigma_mk_eq_of_heq hu_eq.symm ?_
        change HEq rem₂ rem
        exact hrem₂_heq.trans (by rw [hrem_eq])
      have hq₂_final : HEq q₂ q' := hq₂_heq.trans (hq_eq.symm.trans hq'_heq.symm)
      exact sigma_mk_eq_of_heq hidx_final hq₂_final
  · intro idx m
    exact card_decode_sum_eq (rows idx)
      (fun j => mkBlock_direction_sum (Quotient.out (e idx).1) (e idx).2 j) m

end Mo459276Proof

theorem OMA.solution : type_of% @OMA.S_mo_459276.main :=
  Mo459276Proof.main_proof
