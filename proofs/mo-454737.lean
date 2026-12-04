import OMAStatements.S_mo_454737
open OMA.S_mo_454737

namespace Mo454737

abbrev Circle := AddCircle (1 : ℚ)

abbrev Cyclic (p i : ℕ) := ZMod (p ^ i)

abbrev Product (p : ℕ) := ∀ i : ℕ, Cyclic p i

def frac (m : ℕ) : ℤ →+ Circle :=
  AddMonoidHom.mk' (fun k : ℤ => (((k : ℚ) / (m : ℚ)) : Circle)) (by
    intro x y
    rw [Int.cast_add, add_div, AddCircle.coe_add])

def cyclicChar (m : ℕ) (hm : m ≠ 0) : ZMod m →+ Circle :=
  ZMod.lift m ⟨frac m, by
    change (((m : ℚ) / (m : ℚ)) : Circle) = 0
    rw [div_self (by exact_mod_cast hm)]
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨1, one_zsmul _⟩⟩

def includeSum (p : ℕ) : (DirectSum ℕ (Cyclic p)) →+ Product p where
  toFun x i := x i
  map_zero' := rfl
  map_add' x y := by
    funext i
    exact DFinsupp.add_apply x y i

lemma character (p : ℕ) (hp : p ≠ 0) :
    ∃ ψ : Product p →+ Circle, ∀ (i : ℕ) (k : ℤ),
      ψ (includeSum p (DirectSum.of (Cyclic p) i (k : Cyclic p i))) = frac (p ^ i) k := by
  let f := includeSum p
  let g := DirectSum.toAddMonoid (fun i => cyclicChar (p ^ i) (pow_ne_zero i hp))
  have hf : Function.Injective f := by
    intro x y h
    ext i
    exact congrFun h i
  obtain ⟨ψ, hψ⟩ := (Module.injective_iff ℤ Circle).1
    (Module.Baer.of_divisible Circle).injective f.toIntLinearMap hf g.toIntLinearMap
  refine ⟨ψ.toAddMonoidHom, fun i k => ?_⟩
  change ψ (f (DirectSum.of (Cyclic p) i (k : Cyclic p i))) =
    frac (p ^ i) k
  calc
    _ = g (DirectSum.of (Cyclic p) i (k : Cyclic p i)) := by
      simpa only [AddMonoidHom.coe_toIntLinearMap] using
        hψ (DirectSum.of (Cyclic p) i (k : Cyclic p i))
    _ = frac (p ^ i) k := by
      change DirectSum.toAddMonoid (fun i => cyclicChar (p ^ i) (pow_ne_zero i hp))
        (DirectSum.of (Cyclic p) i (k : Cyclic p i)) = _
      rw [DirectSum.toAddMonoid_of]
      exact ZMod.lift_coe _ _ k

def ratToCircle : ℚ →+ Circle :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

def extension {p : ℕ} (ψ : Product p →+ Circle) : AddSubgroup (ℚ × Product p) :=
  (ratToCircle.comp (AddMonoidHom.fst ℚ (Product p)) -
    ψ.comp (AddMonoidHom.snd ℚ (Product p))).ker

abbrev Group {p : ℕ} (ψ : Product p →+ Circle) := ↥(extension ψ)

lemma extension_mem {p : ℕ} {ψ : Product p →+ Circle} {r : ℚ} {b : Product p} :
    (r, b) ∈ extension ψ ↔ (r : Circle) = ψ b := by
  change (r : Circle) - ψ b = 0 ↔ _
  exact sub_eq_zero

def project {p : ℕ} (ψ : Product p →+ Circle) : Group ψ →+ Product p :=
  (AddMonoidHom.snd ℚ (Product p)).comp (extension ψ).subtype

lemma project_surj {p : ℕ} (ψ : Product p →+ Circle) : Function.Surjective (project ψ) := by
  intro b
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk'_surjective
    (AddSubgroup.zmultiples (1 : ℚ)) (ψ b)
  exact ⟨⟨(r, b), extension_mem.2 hr⟩, rfl⟩

def embed {p : ℕ} (ψ : Product p →+ Circle) : ℤ →+ Group ψ :=
  AddMonoidHom.mk' (fun k : ℤ =>
    ⟨((k : ℚ), 0), extension_mem.2 (by
      rw [map_zero]
      exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨k, by simp⟩)⟩)
    (by
      intro x y
      apply Subtype.ext
      change ((↑(x + y) : ℚ), (0 : Product p)) = ((x : ℚ) + (y : ℚ), 0 + 0)
      simp)

lemma embed_injective {p : ℕ} (ψ : Product p →+ Circle) : Function.Injective (embed ψ) := by
  intro x y h
  exact Rat.intCast_inj.mp (congrArg (fun z : Group ψ => z.val.1) h)

lemma project_zero_iff {p : ℕ} {ψ : Product p →+ Circle} {x : Group ψ} :
    project ψ x = 0 ↔ ∃ k : ℤ, embed ψ k = x := by
  constructor
  · intro h
    have hb : x.val.2 = 0 := h
    have hr := extension_mem.mp x.property
    rw [hb, map_zero] at hr
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 hr
    refine ⟨k, Subtype.ext (Prod.ext ?_ hb.symm)⟩
    change (k : ℚ) = x.val.1
    simpa using hk
  · rintro ⟨k, rfl⟩
    rfl

lemma mem_pow {A : Type} [AddCommGroup A] {p n : ℕ} {x : A} :
    x ∈ pPow p A n ↔ ∃ y : A, (p ^ n) • y = x :=
  Iff.rfl

lemma pow_mono {A : Type} [AddCommGroup A] {p n m : ℕ} (h : n ≤ m) :
    pPow p A m ≤ pPow p A n := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_pow.mp hx
  obtain ⟨k, hk⟩ := pow_dvd_pow p h
  exact mem_pow.mpr ⟨k • y, by rw [← mul_nsmul, mul_comm k, ← hk]⟩

lemma differences {A : Type} [AddCommGroup A] {p : ℕ} {a : ℕ → A}
    (ha : ∀ n, a (n + 1) - a n ∈ pPow p A n) {n m : ℕ} (h : n ≤ m) :
    a m - a n ∈ pPow p A n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [← sub_add_sub_cancel (a (m + 1)) (a m) (a n)]
    exact (pPow p A n).add_mem (pow_mono hm (ha m)) ih

lemma cyclic_killed (p i : ℕ) (b : Cyclic p i) : (p ^ i) • b = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma embed_pow {p : ℕ} (hp : p ≠ 0) {ψ : Product p →+ Circle}
    (hψ : ∀ (i : ℕ) (k : ℤ),
      ψ (includeSum p (DirectSum.of (Cyclic p) i (k : Cyclic p i))) = frac (p ^ i) k)
    (n : ℕ) (k : ℤ) : embed ψ k ∈ pPow p (Group ψ) n := by
  let b := includeSum p (DirectSum.of (Cyclic p) n (k : Cyclic p n))
  let r : ℚ := (k : ℚ) / (↑(p ^ n) : ℚ)
  have hmem : (r, b) ∈ extension ψ := extension_mem.2 (hψ n k).symm
  refine mem_pow.mpr ⟨⟨(r, b), hmem⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (p ^ n) • r = (k : ℚ)
    have hne : (↑(p ^ n) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero n hp
    rw [nsmul_eq_mul]
    dsimp [r]
    field_simp
  · change (p ^ n) • b = 0
    have hc : (p ^ n) • (k : Cyclic p n) = 0 := cyclic_killed p n _
    change (p ^ n) • includeSum p (DirectSum.of (Cyclic p) n (k : Cyclic p n)) = 0
    rw [← map_nsmul, ← map_nsmul, hc, map_zero, map_zero]

lemma pow_iff {p : ℕ} (hp : p ≠ 0) {ψ : Product p →+ Circle}
    (hψ : ∀ (i : ℕ) (k : ℤ),
      ψ (includeSum p (DirectSum.of (Cyclic p) i (k : Cyclic p i))) = frac (p ^ i) k)
    {n : ℕ} {x : Group ψ} :
    x ∈ pPow p (Group ψ) n ↔ project ψ x ∈ pPow p (Product p) n := by
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_pow.mpr ⟨project ψ y, (map_nsmul _ _ _).symm⟩
  · intro hx
    obtain ⟨b, hb⟩ := mem_pow.mp hx
    obtain ⟨y, hy⟩ := project_surj ψ b
    have hz : project ψ (x - (p ^ n) • y) = 0 := by
      rw [map_sub, map_nsmul, hy, hb, sub_self]
    obtain ⟨k, hk⟩ := project_zero_iff.mp hz
    have h₁ : x - (p ^ n) • y ∈ pPow p (Group ψ) n := hk ▸ embed_pow hp hψ n k
    have h₂ : (p ^ n) • y ∈ pPow p (Group ψ) n := mem_pow.mpr ⟨y, rfl⟩
    simpa using (pPow p (Group ψ) n).add_mem h₁ h₂

lemma product_coord {p i : ℕ} {b : Product p} (h : b ∈ pPow p (Product p) i) :
    b i = 0 := by
  obtain ⟨c, rfl⟩ := mem_pow.mp h
  exact cyclic_killed p i (c i)

lemma omega_iff {p : ℕ} (hp : p ≠ 0) {ψ : Product p →+ Circle}
    (hψ : ∀ (i : ℕ) (k : ℤ),
      ψ (includeSum p (DirectSum.of (Cyclic p) i (k : Cyclic p i))) = frac (p ^ i) k)
    {x : Group ψ} : x ∈ pOmega p (Group ψ) ↔ ∃ k : ℤ, embed ψ k = x := by
  rw [← project_zero_iff]
  constructor
  · intro hx
    funext i
    exact product_coord ((pow_iff hp hψ).mp (AddSubgroup.mem_iInf.mp hx i))
  · intro hx
    exact AddSubgroup.mem_iInf.mpr fun n => (pow_iff hp hψ).mpr
      (hx ▸ (pPow p (Product p) n).zero_mem)

lemma complete {p : ℕ} (hp : p ≠ 0) {ψ : Product p →+ Circle}
    (hψ : ∀ (i : ℕ) (k : ℤ),
      ψ (includeSum p (DirectSum.of (Cyclic p) i (k : Cyclic p i))) = frac (p ^ i) k)
    (a : ℕ → Group ψ) (ha : ∀ n, a (n + 1) - a n ∈ pPow p (Group ψ) n) :
    ∃ x : Group ψ, ∀ n, x - a n ∈ pPow p (Group ψ) n := by
  classical
  let b : Product p := fun i => project ψ (a i) i
  obtain ⟨x, hx⟩ := project_surj ψ b
  refine ⟨x, fun n => (pow_iff hp hψ).mpr ?_⟩
  rw [map_sub, hx]
  apply mem_pow.mpr
  have H (i : ℕ) : ∃ c : Cyclic p i, (p ^ n) • c = b i - project ψ (a n) i := by
    let m := max n i
    have hm : project ψ (a m) i = b i := by
      have hh := product_coord (i := i)
        ((pow_iff hp hψ).mp (differences ha (le_max_right n i)))
      rw [map_sub] at hh
      exact sub_eq_zero.mp hh
    obtain ⟨c, hc⟩ := mem_pow.mp
      ((pow_iff hp hψ).mp (differences ha (le_max_left n i)))
    refine ⟨c i, ?_⟩
    rw [map_sub] at hc
    have hi := congrFun hc i
    change (p ^ n) • c i = project ψ (a m) i - project ψ (a n) i at hi
    rwa [hm] at hi
  choose c hc using H
  exact ⟨c, funext hc⟩

lemma plus_iff {p : ℕ} (hp : p ≠ 0) {ψ : Product p →+ Circle}
    (hψ : ∀ (i : ℕ) (k : ℤ),
      ψ (includeSum p (DirectSum.of (Cyclic p) i (k : Cyclic p i))) = frac (p ^ i) k)
    {x : Group ψ} {n : ℕ} :
    x ∈ pOmegaPlus p (Group ψ) n ↔ ∃ k : ℤ, embed ψ ((p ^ n) • k) = x := by
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨k, rfl⟩ := (omega_iff hp hψ).mp hy
    exact ⟨k, (map_nsmul _ _ _).trans hx⟩
  · rintro ⟨k, rfl⟩
    exact ⟨embed ψ k, (omega_iff hp hψ).mpr ⟨k, rfl⟩, (map_nsmul _ _ _).symm⟩

def geom (p : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => geom p n + (-(p : ℤ)) ^ n

lemma geom_identity (p n : ℕ) : ((p : ℤ) + 1) * geom p n + (-(p : ℤ)) ^ n = 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, pow_succ]
    linarith only [ih, show ((p : ℤ) + 1) * (geom p n + (-(p : ℤ)) ^ n) +
      (-(p : ℤ)) ^ n * -(p : ℤ) =
      ((p : ℤ) + 1) * geom p n + (-(p : ℤ)) ^ n by ring]

lemma no_geom_limit {p : ℕ} (hp : 1 < p) (z : ℤ)
    (hz : ∀ n : ℕ, ((p : ℤ) ^ n) ∣ z - geom p n) : False := by
  have hdiv (n : ℕ) : ((p : ℤ) ^ n) ∣ ((p : ℤ) + 1) * z - 1 := by
    obtain ⟨k, hk⟩ := hz n
    refine ⟨((p : ℤ) + 1) * k - (-1 : ℤ) ^ n, ?_⟩
    have hi := geom_identity p n
    rw [neg_pow] at hi
    calc
      _ = ((p : ℤ) + 1) * (z - geom p n) - (-1 : ℤ) ^ n * (p : ℤ) ^ n := by
        linear_combination hi
      _ = _ := by rw [hk]; ring
  let w : ℤ := ((p : ℤ) + 1) * z - 1
  have hw : w = 0 := by
    apply Int.natAbs_eq_zero.mp
    by_contra hn
    have hd := Int.natAbs_dvd_natAbs.mpr (hdiv w.natAbs)
    rw [Int.natAbs_pow] at hd
    change p ^ w.natAbs ∣ w.natAbs at hd
    exact (not_le_of_gt (Nat.lt_pow_self hp)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  have he : ((p : ℤ) + 1) * z = 1 := sub_eq_zero.mp hw
  have hunit : ((p : ℤ) + 1) ∣ 1 := ⟨z, he.symm⟩
  have hlarge : |(1 : ℤ)| < (p : ℤ) + 1 := by
    have hp' : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp
    simpa using (show (1 : ℤ) < (p : ℤ) + 1 by omega)
  exact one_ne_zero (Int.eq_zero_of_abs_lt_dvd hunit hlarge)

lemma incomplete {p : ℕ} (hp : 1 < p) {ψ : Product p →+ Circle}
    (hψ : ∀ (i : ℕ) (k : ℤ),
      ψ (includeSum p (DirectSum.of (Cyclic p) i (k : Cyclic p i))) = frac (p ^ i) k) :
    ¬ (∀ a : ℕ → Group ψ,
      (∀ n, a (n + 1) - a n ∈ pOmegaPlus p (Group ψ) n) →
      ∃ x : Group ψ, ∀ n, x - a n ∈ pOmegaPlus p (Group ψ) n) := by
  intro h
  have hp0 : p ≠ 0 := by omega
  let a := fun n => embed ψ (geom p n)
  have ha (n : ℕ) : a (n + 1) - a n ∈ pOmegaPlus p (Group ψ) n := by
    refine (plus_iff hp0 hψ).mpr ⟨(-1 : ℤ) ^ n, ?_⟩
    change embed ψ ((p ^ n) • ((-1 : ℤ) ^ n)) =
      embed ψ (geom p (n + 1)) - embed ψ (geom p n)
    rw [← map_sub, geom, add_sub_cancel_left, neg_pow (p : ℤ) n,
      nsmul_eq_mul, Int.natCast_pow, mul_comm]
  obtain ⟨x, hx⟩ := h a ha
  obtain ⟨z, hz⟩ := (plus_iff hp0 hψ).mp (hx 0)
  have hz' : embed ψ z = x := by simpa [a, geom] using hz
  apply no_geom_limit hp z
  intro n
  obtain ⟨k, hk⟩ := (plus_iff hp0 hψ).mp (hx n)
  rw [← hz'] at hk
  change embed ψ ((p ^ n) • k) = embed ψ z - embed ψ (geom p n) at hk
  rw [← map_sub] at hk
  have he := embed_injective ψ hk
  exact ⟨k, by simpa [nsmul_eq_mul, Int.natCast_pow] using he.symm⟩

end Mo454737

theorem OMA.solution : type_of% @OMA.S_mo_454737.main := by
  intro p hp
  obtain ⟨ψ, hψ⟩ := Mo454737.character p hp.ne_zero
  exact ⟨Mo454737.Group ψ, inferInstance, Mo454737.complete hp.ne_zero hψ,
    Mo454737.incomplete hp.one_lt hψ⟩
