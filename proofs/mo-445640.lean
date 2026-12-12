import OMAStatements.S_mo_445640
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Tactic

namespace OMA.ZariskiProof

open OMA.S_mo_445640
open CategoryTheory Opposite TopologicalSpace PrimeSpectrum

variable {R : Type} [CommRing R]

private theorem dle {a b : R} : DistLe a b ↔ basicOpen a ≤ basicOpen b := by
  rw [basicOpen_le_basicOpen_iff, Ideal.mem_radical_iff]
  simp only [Ideal.mem_span_singleton', DistLe, eq_comm]

private theorem dmul {a b c d : R} (ha : DistLe a c) (hb : DistLe b d) :
    DistLe (a * b) (c * d) := by
  rw [dle, basicOpen_mul, basicOpen_mul]
  exact inf_le_inf (dle.mp ha) (dle.mp hb)

private theorem dr (a : R) : DistLe a a := dle.mpr le_rfl

private theorem dt {a b c : R} (ab : DistLe a b) (bc : DistLe b c) :
    DistLe a c := dle.mpr ((dle.mp ab).trans (dle.mp bc))

private theorem dl (a b : R) : DistLe (a * b) a := by
  rw [dle, basicOpen_mul]
  exact inf_le_left

private theorem dd (a b : R) : DistLe (a * b) b := by
  rw [dle, basicOpen_mul]
  exact inf_le_right

private theorem dm {a b c : R} (ab : DistLe a b) (ac : DistLe a c) :
    DistLe a (b * c) := by
  rw [dle, basicOpen_mul]
  exact le_inf (dle.mp ab) (dle.mp ac)

private def gen (fs : List R) : Ideal R := Ideal.span {x | x ∈ fs}

private theorem gen_cons (f : R) (fs : List R) :
    gen (f :: fs) = Ideal.span (insert f {x | x ∈ fs}) := by
  unfold gen
  congr 1
  ext x
  simp

private theorem gen_mem (fs : List R) (a : R) :
    a ∈ gen fs ↔ ∃ cs : List R, cs.length = fs.length ∧
      listSum (List.zipWith (· * ·) cs fs) = a := by
  induction fs generalizing a with
  | nil =>
    simp [gen, listSum, eq_comm]
  | cons f fs ih =>
    rw [gen_cons, Ideal.mem_span_insert]
    constructor
    · rintro ⟨c, b, hb, hab⟩
      obtain ⟨cs, hlen, hsum⟩ := (ih b).mp hb
      exact ⟨c :: cs, by simp [hlen], by simpa [listSum, hsum, add_comm, eq_comm] using hab⟩
    · rintro ⟨cs, hlen, hsum⟩
      cases cs with
      | nil => simp at hlen
      | cons c cs =>
        refine ⟨c, listSum (List.zipWith (· * ·) cs fs), (ih _).mpr ⟨cs, by simpa using hlen, rfl⟩, ?_⟩
        simpa [listSum, add_comm, eq_comm] using hsum

private theorem cover_rad (h : R) (fs : List R) :
    IsZariskiCover h fs ↔ h ∈ (gen fs).radical := by
  simp only [IsZariskiCover, Ideal.mem_radical_iff, gen_mem]

private theorem cover_down {a b : R} {fs : List R} (ab : DistLe a b)
    (hb : IsZariskiCover b fs) : IsZariskiCover a fs := by
  obtain ⟨k, c, hc⟩ := ab
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ((cover_rad _ _).mp hb)
  apply (cover_rad _ _).mpr
  exact Ideal.mem_radical_iff.mpr ⟨k * n, by
    rw [pow_mul, hc, mul_pow]
    exact (gen fs).mul_mem_left _ hn⟩

private theorem split_cover (h f : R) (fs : List R) (hc : IsZariskiCover h (f :: fs)) :
    ∃ u v : R, IsZariskiCover h [u, v] ∧ DistLe (h * u) (h * f) ∧ IsZariskiCover (h * v) fs := by
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp ((cover_rad _ _).mp hc)
  rw [gen_cons, Ideal.mem_span_insert] at hk
  obtain ⟨c, v, hv, hh⟩ := hk
  refine ⟨c * f, v, ⟨k, [1, 1], rfl, ?_⟩, dmul (dr h) (dd c f), ?_⟩
  · simpa [listSum, add_comm, eq_comm] using hh
  · exact (cover_rad _ _).mpr (Ideal.le_radical ((gen fs).mul_mem_left h hv))

private theorem binary_iff (F : ZariskiPresheaf R) (h f g : R) :
    SatisfiesCechOn F h [f, g] ↔ IsBinaryPullbackSquare F h f g := by
  constructor
  · rintro ⟨sep, glue⟩
    constructor
    · intro x y hf hg ex ey
      apply sep x y
      intro i hi
      fin_cases i
      · exact ex
      · exact ey
    · intro xf xg hf hg e
      let xs : (i : Fin [f, g].length) → F.sec (h * [f, g][i]) :=
        Fin.cases xf (Fin.cases xg (fun i => Fin.elim0 i))
      have hd : IsCechDatum F h [f, g] xs := by
        intro i j hi hj
        fin_cases i <;> fin_cases j
        · rfl
        · exact e
        · change F.res hi xg = F.res hj xf
          revert hi hj
          change ∀ (hi : DistLe (h * (g * f)) (h * g))
            (hj : DistLe (h * (g * f)) (h * f)), F.res hi xg = F.res hj xf
          rw [mul_comm g f]
          intro hi hj
          exact e.symm
        · rfl
      obtain ⟨x, hx⟩ := glue xs hd
      exact ⟨x, fun hi => hx 0 hi, fun hj => hx 1 hj⟩
  · rintro ⟨sep, glue⟩
    constructor
    · intro x y e
      exact sep x y (dl h f) (dl h g) (e 0 (dl h f)) (e 1 (dl h g))
    · intro xs hx
      have hf : DistLe (h * (f * g)) (h * f) := dmul (dr h) (dl f g)
      have hg : DistLe (h * (f * g)) (h * g) := dmul (dr h) (dd f g)
      obtain ⟨x, ex, ey⟩ := glue (xs 0) (xs 1) hf hg (hx 0 1 hf hg)
      refine ⟨x, ?_⟩
      intro i hi
      fin_cases i
      · exact ex hi
      · exact ey hi

private theorem empty_cover (h : R) :
    IsZariskiCover h [] ↔ ∃ k : ℕ, h ^ k = 0 := by
  simp [cover_rad, gen, Ideal.mem_radical_iff]

private theorem datum_rel (F : ZariskiPresheaf R) {h : R} {fs : List R}
    {xs : (i : Fin fs.length) → F.sec (h * fs[i])} (hx : IsCechDatum F h fs xs)
    {a : R} (i j : Fin fs.length) (ai : DistLe a (h * fs[i])) (aj : DistLe a (h * fs[j])) :
    F.res ai (xs i) = F.res aj (xs j) := by
  have ab : DistLe a (h * (fs[i] * fs[j])) :=
    dm (dt ai (dl _ _)) (dm (dt ai (dd _ _)) (dt aj (dd _ _)))
  have bi := dmul (dr h) (dl fs[i] fs[j])
  have bj := dmul (dr h) (dd fs[i] fs[j])
  rw [← F.res_comp ab bi ai, ← F.res_comp ab bj aj, hx i j bi bj]

private theorem cech (F : ZariskiPresheaf R) :
    SatisfiesCechDescent F ↔ SatisfiesBinaryZariskiDescent F := by
  constructor
  · intro hc
    constructor
    · intro h hn
      obtain ⟨sep, glue⟩ := hc h [] ((empty_cover h).mpr hn)
      obtain ⟨x, _⟩ := glue (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      exact ⟨⟨x, trivial⟩, fun x y => sep x y (fun i => Fin.elim0 i)⟩
    · intro h f g hc'
      exact (binary_iff F h f g).mp (hc h [f, g] hc')
  · rintro ⟨empty, bin⟩ h fs
    induction fs generalizing h with
    | nil =>
      intro hc
      obtain ⟨⟨x, _⟩, sep⟩ := empty h ((empty_cover h).mp hc)
      exact ⟨fun x y _ => sep x y, fun _ _ => ⟨x, fun i => Fin.elim0 i⟩⟩
    | cons f fs ih =>
      intro hc
      obtain ⟨u, v, huv, uf, cv⟩ := split_cover h f fs hc
      have uh := dl h u
      have vh := dl h v
      obtain ⟨sep, glue⟩ := bin h u v huv
      constructor
      · intro x y e
        apply sep x y uh vh
        · simp only [← F.res_comp uf (dl h f) uh]
          exact congrArg (F.res uf) (e 0 (dl h f))
        · apply (ih (h * v) cv).1
          intro j hj
          have jv := dmul vh (dr fs[j])
          have hj' := dl h fs[j]
          simpa only [F.res_comp hj vh (dt hj vh), F.res_comp jv hj' (dt hj vh)] using
            congrArg (F.res jv) (e j.succ hj')
      · intro xs hx
        let xu := F.res uf (xs 0)
        let ys (j : Fin fs.length) : F.sec ((h * v) * fs[j]) :=
          F.res (dmul vh (dr fs[j])) (xs j.succ)
        have hys : IsCechDatum F (h * v) fs ys := by
          intro i j hi hj
          simp only [ys, F.res_comp hi (dmul vh (dr fs[i])) (dt hi (dmul vh (dr fs[i]))),
            F.res_comp hj (dmul vh (dr fs[j])) (dt hj (dmul vh (dr fs[j])))]
          exact datum_rel F hx i.succ j.succ _ _
        obtain ⟨xv, exv⟩ := (ih (h * v) cv).2 ys hys
        have left {a : R} (i : Fin (f :: fs).length)
            (au : DistLe a (h * u)) (ai : DistLe a (h * (f :: fs)[i])) :
            F.res au xu = F.res ai (xs i) := by
          exact (F.res_comp au uf (dt au uf) _).trans (datum_rel F hx 0 i _ ai)
        have right {a : R} (i : Fin (f :: fs).length)
            (av : DistLe a (h * v)) (ai : DistLe a (h * (f :: fs)[i])) :
            F.res av xv = F.res ai (xs i) := by
          apply (ih a (cover_down av cv)).1
          intro j hj
          have jv := dmul av (dr fs[j])
          have ji := dt hj ai
          calc
            _ = F.res jv (ys j) := by
              rw [F.res_comp hj av (dt hj av), ← F.res_comp jv (dl _ _) (dt hj av), exv j]
            _ = F.res (dt jv (dmul vh (dr fs[j]))) (xs j.succ) :=
              F.res_comp jv (dmul vh (dr fs[j])) _ _
            _ = _ := (datum_rel F hx j.succ i _ ji).trans (F.res_comp hj ai ji _).symm
        have wu := dmul (dr h) (dl u v)
        have wv := dmul (dr h) (dd u v)
        obtain ⟨x, exu, exv'⟩ := glue xu xv wu wv
          ((left 0 wu (dt wu uf)).trans (right 0 wv (dt wu uf)).symm)
        refine ⟨x, fun i hi => ?_⟩
        apply (bin (h * (f :: fs)[i]) u v (cover_down hi huv)).1
          _ _ (dl _ _) (dl _ _)
        · have iu : DistLe ((h * (f :: fs)[i]) * u) (h * u) := dmul hi (dr u)
          rw [F.res_comp (dl _ _) hi (dt (dl _ _) hi),
            ← F.res_comp iu uh (dt (dl _ _) hi), exu uh]
          exact left i iu (dl _ _)
        · have iv : DistLe ((h * (f :: fs)[i]) * v) (h * v) := dmul hi (dr v)
          rw [F.res_comp (dl _ _) hi (dt (dl _ _) hi),
            ← F.res_comp iv vh (dt (dl _ _) hi), exv' vh]
          exact right i iv (dl _ _)

private theorem constant_counter (R : Type) [CommRing R] :
    ∃ (F : ZariskiPresheaf R),
      (∀ h f g : R, IsZariskiCover h [f, g] → IsBinaryPullbackSquare F h f g) ∧
      ¬ SatisfiesEmptyCover F ∧ ¬ SatisfiesCechDescent F := by
  let F : ZariskiPresheaf R := ⟨fun _ => PEmpty, fun _ x => x, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩
  have he : ¬ SatisfiesEmptyCover F := by
    intro he
    obtain ⟨⟨x, _⟩, _⟩ := he 0 ⟨1, pow_one 0⟩
    exact x.elim
  exact ⟨F, fun _ _ _ _ => ⟨fun x => x.elim, fun x => x.elim⟩, he,
    fun hc => he ((cech F).mp hc).1⟩

open AlgebraicGeometry

private noncomputable abbrev sh (R : Type) [CommRing R] :=
  AlgebraicGeometry.structureSheafInType R R

private noncomputable abbrev S (U : Opens (PrimeSpectrum R)) : Type := (sh R).obj.obj (op U)

private noncomputable def smap {U V : Opens (PrimeSpectrum R)} (e : U ≤ V) :
    S V →+* S U := ((Spec.structureSheaf R).obj.map (homOfLE e).op).hom

private theorem smap_alg {U V : Opens (PrimeSpectrum R)} (e : U ≤ V) (a : R) :
    smap e (algebraMap R (S V) a) = algebraMap R (S U) a := by
  exact congrArg (fun m : CommRingCat.of R ⟶ _ => m a)
    (StructureSheaf.algebraMap_self_map R (op U) (op V) (homOfLE e).op)

private theorem smap_comp {U V W : Opens (PrimeSpectrum R)} (e : U ≤ V) (d : V ≤ W)
    (x : S W) : smap e (smap d x) = smap (e.trans d) x := by
  rfl

private theorem smap_id (U : Opens (PrimeSpectrum R)) (x : S U) :
    smap (le_refl U) x = x := by
  rfl

private abbrev den (f : R) (n : ℕ) : Submonoid.powers f :=
  ⟨f ^ n, ⟨n, rfl⟩⟩

private noncomputable def fraction (f : R) (p : R × ℕ) : S (basicOpen f) :=
  IsLocalization.mk' _ p.1 (den f p.2)

private theorem fraction_eq (f : R) (p q : R × ℕ) :
    fraction f p = fraction f q ↔ RingLocRel R f p q := by
  rw [fraction, fraction, IsLocalization.mk'_eq_iff_eq,
    IsLocalization.eq_iff_exists (M := Submonoid.powers f)]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, hn⟩
    exact ⟨n, by rw [mul_sub, sub_eq_zero]; exact hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨den f n, by rw [mul_sub, sub_eq_zero] at hn; exact hn⟩

private noncomputable def fracEquiv (f : R) : RingLoc R f ≃ S (basicOpen f) :=
  Equiv.ofBijective (Quot.lift (fraction f) (fun p q H => (fraction_eq f p q).mpr H)) (by
    constructor
    · intro x y
      induction x using Quot.ind with
      | mk p =>
        induction y using Quot.ind with
        | mk q =>
          intro e
          exact Quot.sound ((fraction_eq f p q).mp e)
    · intro x
      obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ :=
        IsLocalization.mk'_surjective (Submonoid.powers f) x
      exact ⟨Quot.mk _ (a, n), ha⟩)

private noncomputable def locRes {g f : R} (e : DistLe g f) (x : RingLoc R f) :
    RingLoc R g :=
  (fracEquiv g).symm (smap (dle.mp e) (fracEquiv f x))

private theorem locRes_e (g f : R) (e : DistLe g f) (x : RingLoc R f) :
    fracEquiv g (locRes e x) = smap (dle.mp e) (fracEquiv f x) :=
  (fracEquiv g).apply_symm_apply _

private noncomputable def locPresheaf (R : Type) [CommRing R] : ZariskiPresheaf R where
  sec := RingLoc R
  res := locRes
  res_id f e x := (fracEquiv f).injective ((locRes_e f f e x).trans (smap_id _ _))
  res_comp hg gf hf x := by
    apply (fracEquiv _).injective
    simp only [locRes_e]
    exact smap_comp _ _ _

private theorem fraction_spec (f : R) (a : R) (m : ℕ) :
    algebraMap R (S (basicOpen f)) (f ^ m) * fraction f (a, m) =
      algebraMap R (S (basicOpen f)) a :=
  IsLocalization.mk'_spec' _ a (den f m)

private theorem locMap (g f : R) (e : DistLe g f) : IsRingLocMap R g f (locRes e) := by
  intro k c hc a m
  apply (fracEquiv g).injective
  refine (locRes_e g f e _).trans ?_
  change smap (dle.mp e) (fraction f (a, m)) = fraction g (c ^ m * a, k * m)
  apply (IsLocalization.map_units (S := S (basicOpen g)) (den g (k * m))).mul_left_cancel
  change algebraMap R (S (basicOpen g)) (g ^ (k * m)) * _ = _
  rw [fraction_spec]
  rw [pow_mul, hc, mul_pow, map_mul, mul_assoc]
  have hs := congrArg (smap (dle.mp e)) (fraction_spec f a m)
  simp only [map_mul, smap_alg] at hs
  rw [hs, map_mul]

private theorem cover_open (h : R) (fs : List R) (hc : IsZariskiCover h fs) :
    basicOpen h ≤ ⨆ i : Fin fs.length, basicOpen (h * fs[i]) := by
  intro p hp
  rw [Opens.mem_iSup]
  by_contra! hn
  have hp' := (mem_basicOpen h p).mp hp
  apply hp'
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp ((cover_rad h fs).mp hc)
  apply p.isPrime.mem_of_pow_mem k
  refine (Ideal.span_le.mpr ?_) hk
  intro a ha
  change a ∈ fs at ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hm := (mem_basicOpen _ p).not.mp (hn ⟨i, hi⟩)
  exact (p.isPrime.mem_or_mem (not_not.mp hm)).resolve_left hp'

private theorem loc_glue (h : R) (fs : List R) (hc : IsZariskiCover h fs)
    (xs : (i : Fin fs.length) → RingLoc R (h * fs[i]))
    (hx : IsCechDatum (locPresheaf R) h fs xs) :
    ∃! x : RingLoc R h, ∀ (i : Fin fs.length) (e : DistLe (h * fs[i]) h), locRes e x = xs i := by
  classical
  let U (i : Fin fs.length) := basicOpen (h * fs[i])
  let ys (i : Fin fs.length) : S (U i) := fracEquiv _ (xs i)
  have hy : TopCat.Presheaf.IsCompatible (sh R).obj U ys := by
    intro i j
    have e : basicOpen (h * (fs[i] * fs[j])) = U i ⊓ U j := by
      simp only [U, basicOpen_mul]
      exact le_antisymm
        (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
          (le_inf inf_le_left (inf_le_right.trans inf_le_right)))
        (le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
    have ei := dmul (dr h) (dl fs[i] fs[j])
    have ej := dmul (dr h) (dd fs[i] fs[j])
    have eq := congrArg (fracEquiv _) (hx i j ei ej)
    change fracEquiv _ (locRes ei (xs i)) = fracEquiv _ (locRes ej (xs j)) at eq
    simp only [locRes_e] at eq
    change smap (show U i ⊓ U j ≤ U i from inf_le_left) (ys i) =
      smap (show U i ⊓ U j ≤ U j from inf_le_right) (ys j)
    have sub : U i ⊓ U j ≤ basicOpen (h * (fs[i] * fs[j])) := le_of_eq e.symm
    exact (smap_comp sub (dle.mp ei) (ys i)).symm.trans
      ((congrArg (smap sub) eq).trans (smap_comp sub (dle.mp ej) (ys j)))
  obtain ⟨y, ey, uy⟩ := (sh R).existsUnique_gluing' U (basicOpen h)
    (fun i => homOfLE (dle.mp (dl h fs[i]))) (cover_open h fs hc) ys hy
  have eq_at (x : RingLoc R h) (i : Fin fs.length) (e : DistLe (h * fs[i]) h) :
      locRes e x = xs i ↔ (sh R).obj.map (homOfLE (dle.mp e)).op (fracEquiv h x) = ys i := by
    rw [← (fracEquiv (h * fs[i])).injective.eq_iff, locRes_e]
    rfl
  refine ⟨(fracEquiv h).symm y, fun i e => (eq_at _ i e).mpr ?_, fun x ex => ?_⟩
  · exact (congrArg ((sh R).obj.map (homOfLE (dle.mp e)).op)
      ((fracEquiv h).apply_symm_apply y)).trans (ey i)
  · apply (fracEquiv h).injective
    rw [Equiv.apply_symm_apply]
    exact uy _ (fun i => (eq_at x i (dl h fs[i])).mp (ex i (dl h fs[i])))

private theorem loc_cech (R : Type) [CommRing R] : SatisfiesCechDescent (locPresheaf R) := by
  intro h fs hc
  constructor
  · intro x y he
    let xs (i : Fin fs.length) := locRes (dl h fs[i]) x
    have hx : IsCechDatum (locPresheaf R) h fs xs := by
      intro i j hi hj
      change locRes hi (locRes (dl h fs[i]) x) = locRes hj (locRes (dl h fs[j]) x)
      exact ((locPresheaf R).res_comp hi (dl h fs[i]) (dt hi (dl h fs[i])) x).trans
        ((locPresheaf R).res_comp hj (dl h fs[j]) (dt hi (dl h fs[i])) x).symm
    obtain ⟨z, _, uz⟩ := loc_glue h fs hc xs hx
    exact (uz x (fun _ _ => rfl)).trans (uz y (fun i e => (he i e).symm)).symm
  · intro xs hx
    exact (loc_glue h fs hc xs hx).exists

end OMA.ZariskiProof

open OMA.ZariskiProof in
theorem OMA.solution : type_of% @OMA.S_mo_445640.main := by
  intro R _
  refine ⟨split_cover, binary_iff, cech, constant_counter R, ?_⟩
  let F := locPresheaf R
  exact ⟨F.res, F.res_id, F.res_comp, locMap, (cech F).mp (loc_cech R), loc_cech R⟩
