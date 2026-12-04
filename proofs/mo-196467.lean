import OMAStatements.S_mo_196467
open OMA.S_mo_196467
open Set
open scoped Pointwise

open scoped Topology
namespace Mo196467

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def rad (S : Set (E n)) (x : E n) : Set (E n) :=
  {d | ∃ t : ℝ, 0 < t ∧ x + t • d ∈ S}

def hs {ι : Type} (f : ι → E n →ₗ[ℝ] ℝ) (b : ι → ℝ) : Set (E n) :=
  {x | ∀ i, f i x ≤ b i}

lemma coneConvex {C : Set (E n)} (h : IsConvexCone C) : Convex ℝ C := by
  intro x hx y hy a b ha hb _
  exact h.2.1 _ (h.2.2 _ ha _ hx) _ (h.2.2 _ hb _ hy)

lemma hsConvex {ι : Type} (f : ι → E n →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    Convex ℝ (hs f b) := by
  intro x hx y hy a c ha hc hac i
  simp only [map_add, map_smul, smul_eq_mul]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hc)
  rwa [← add_mul, hac, one_mul] at h

lemma hsClosed {ι : Type} (f : ι → E n →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    IsClosed (hs f b) := by
  have he : hs f b = ⋂ i, {x | f i x ≤ b i} := by ext x; simp [hs]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le (f i).continuous_of_finiteDimensional continuous_const

lemma step {ι : Type} [Finite ι] (f : ι → E n →ₗ[ℝ] ℝ) (b : ι → ℝ)
    {x d : E n} (hx : x ∈ hs f b) (hd : ∀ i, f i x = b i → f i d ≤ 0) :
    d ∈ rad (hs f b) x := by
  classical
  have ho : IsOpen (⋂ i, if f i x = b i then (univ : Set ℝ)
      else {t | f i x + t * f i d < b i}) := by
    apply isOpen_iInter_of_finite
    intro i
    split_ifs
    · exact isOpen_univ
    · exact isOpen_lt (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
  have hz : (0 : ℝ) ∈ ⋂ i, if f i x = b i then (univ : Set ℝ)
      else {t | f i x + t * f i d < b i} := by
    apply mem_iInter.mpr
    intro i
    split_ifs with hi
    · trivial
    · simpa using lt_of_le_of_ne (hx i) hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  have he : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  have h := mem_iInter.mp (hball he)
  refine ⟨ε / 2, by positivity, ?_⟩
  intro i
  simp only [map_add, map_smul, smul_eq_mul]
  by_cases hi : f i x = b i
  · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ε / 2 by positivity) (hd i hi)
    linarith
  · exact le_of_lt (by simpa [hi] using h i)

lemma active {ι : Type} (f : ι → E n →ₗ[ℝ] ℝ) (b : ι → ℝ)
    {x d : E n} (hd : d ∈ rad (hs f b) x) (i : ι) (hi : f i x = b i) :
    f i d ≤ 0 := by
  obtain ⟨t, ht, h⟩ := hd
  have hh := h i
  simp only [map_add, map_smul, smul_eq_mul, hi] at hh
  exact nonpos_of_mul_nonpos_right (by linarith : t * f i d ≤ 0) ht

lemma radCone {C : Set (E n)} (h : IsConvexCone C) {x : E n} (hx : x ∈ C) :
    rad C x = C + (↑(ℝ ∙ x) : Set (E n)) := by
  ext d
  constructor
  · rintro ⟨t, ht, hp⟩
    refine ⟨t⁻¹ • (x + t • d), h.2.2 _ (by positivity) _ hp,
      (-t⁻¹) • x, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x), ?_⟩
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, neg_smul]
    abel
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    let t : ℝ := (|a| + 1)⁻¹
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨t, ht, ?_⟩
    have he : x + t • (u + a • x) = t • u + (1 + t * a) • x := by module
    rw [he]
    apply h.2.1 _ (h.2.2 _ ht.le _ hu) _ (h.2.2 _ ?_ _ hx)
    have hta : t * (|a| + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have := mul_nonneg ht.le (sub_nonneg.mpr (neg_abs_le a))
    linarith

lemma addSubCone {C : Set (E n)} (h : IsConvexCone C) (L : Submodule ℝ (E n)) :
    IsConvexCone (C + (↑L : Set (E n))) := by
  refine ⟨⟨0, h.1, 0, L.zero_mem, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, v, hv, rfl⟩ _ ⟨w, hw, z, hz, rfl⟩
    exact ⟨u+w, h.2.1 _ hu _ hw, v+z, L.add_mem hv hz, by module⟩
  · rintro a ha _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨a • u, h.2.2 _ ha _ hu, a • v, L.smul_mem _ hv, by rw [smul_add]⟩

lemma rr {C : Set (E n)} (h : IsConvexCone C) {x : E n} (hx : x ∈ C)
    {d : E n} (hd : d ∈ rad C x) :
    ∃ p ∈ C, rad (rad C x) d = rad C p := by
  obtain ⟨t, ht, hq⟩ := hd
  let p := x + (t / 2) • d
  have hp : p ∈ C := by
    have he : p = (1/2 : ℝ) • x + (1/2 : ℝ) • (x + t • d) := by
      dsimp [p]
      module
    rw [he]
    exact (coneConvex h) hx hq (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p, hp, ?_⟩
  have hc : IsConvexCone (rad C x) := radCone h hx ▸ addSubCone h _
  rw [radCone hc (show d ∈ rad C x from ⟨t, ht, hq⟩), radCone h hx, radCone h hp]
  have hcp : IsConvexCone (C + (↑(ℝ ∙ p) : Set (E n))) := addSubCone h _
  have hdall (a : ℝ) : a • d ∈ C + (↑(ℝ ∙ p) : Set (E n)) := by
    rw [← radCone h hp]
    have hpos : 0 < t / 2 := by positivity
    by_cases ha : 0 ≤ a
    · by_cases ha0 : a = 0
      · exact ⟨1, zero_lt_one, by simpa [ha0] using hp⟩
      · refine ⟨(t / 2) / a, div_pos hpos (lt_of_le_of_ne ha (Ne.symm ha0)), ?_⟩
        rw [smul_smul, div_mul_cancel₀ _ ha0]
        convert hq using 1
        dsimp [p]
        module
    · have ha' : 0 < -a := by linarith
      refine ⟨(t / 2) / (-a), div_pos hpos ha', ?_⟩
      have hh : (t / 2) / (-a) * a = -(t / 2) := by field_simp [show a ≠ 0 by linarith]
      rw [smul_smul, hh]
      convert hx using 1
      dsimp [p]
      module
  have hall (u : E n) (hu : u ∈ C) (a : ℝ) :
      u + a • p ∈ C + (↑(ℝ ∙ p) : Set (E n)) :=
    ⟨u, hu, _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p), rfl⟩
  ext w
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    convert hcp.2.1 _ (hall u hu a) _ (hdall (b - a * (t / 2))) using 1
    dsimp [p]
    module
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨u + a • x, ⟨u, hu, _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x), rfl⟩,
      (a * (t / 2)) • d, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d), ?_⟩
    dsimp [p]
    module

end Mo196467

namespace Mo196467
variable {n : ℕ}

lemma finiteExtreme {ι : Type} [Finite ι] (f : ι → E n →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    (extremePoints ℝ (hs f b)).Finite := by
  classical
  let A (x : E n) : Set ι := {i | f i x = b i}
  apply Set.Finite.of_finite_image (f := A) (Set.toFinite _)
  intro x hx y hy he
  rw [mem_extremePoints] at hx hy
  have hd : ∀ i, f i x = b i → f i (x - y) ≤ 0 := by
    intro i hi
    have hiy : i ∈ A y := he ▸ (show i ∈ A x from hi)
    change f i y = b i at hiy
    simp [map_sub, hi, hiy]
  obtain ⟨t, ht, hxt⟩ := step f b hx.1 hd
  have ht1 : 0 < 1 + t := by positivity
  have hseg : x ∈ openSegment ℝ (x + t • (x - y)) y := by
    have hsum : (1 / (1 + t) : ℝ) + t / (1 + t) = 1 := by field_simp [ht1.ne']
    have hmul : (1 / (1 + t) : ℝ) * t = t / (1 + t) := by ring
    refine ⟨1 / (1 + t), t / (1 + t), by positivity, by positivity, hsum, ?_⟩
    have he' : (1 / (1 + t) : ℝ) • (x + t • (x - y)) + (t / (1 + t)) • y =
        ((1 / (1 + t) : ℝ) + t / (1 + t)) • x := by
      simp only [smul_add, smul_smul, hmul, smul_sub, add_smul]
      abel
    rw [he', hsum, one_smul]
  exact (hx.2 _ hxt _ hy.1 hseg).2.symm

def coord (i : Fin n) : E n →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

lemma coord_apply (i : Fin n) (x : E n) : coord i x = x.ofLp i := rfl

lemma localHS {C : Set (E n)} (hC : IsConvexCone C) {x : E n}
    {m : ℕ} (f : Fin m → E n →ₗ[ℝ] ℝ) (hf : rad C x = hs f 0) :
    ∃ U : Set (E n), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, (∀ i, f i (y - x) ≤ 0) → y ∈ C := by
  classical
  let g : Fin m ⊕ (Fin n ⊕ Fin n) → E n →ₗ[ℝ] ℝ :=
    Sum.elim f (Sum.elim coord (fun i => -coord i))
  let b : Fin m ⊕ (Fin n ⊕ Fin n) → ℝ := Sum.elim 0 (fun _ => 1)
  let K := hs g b
  have hK (z : E n) : z ∈ K ↔ (∀ i, f i z ≤ 0) ∧ ∀ i, |coord i z| ≤ 1 := by
    simp only [K, hs, mem_ofPred_eq, g, b, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, LinearMap.neg_apply, abs_le]
    constructor
    · rintro ⟨h, h₁, h₂⟩
      exact ⟨h, fun i => ⟨by linarith [h₂ i], h₁ i⟩⟩
    · rintro ⟨h, hi⟩
      exact ⟨h, fun i => (hi i).2, fun i => by linarith [(hi i).1]⟩
  have hcK : IsCompact K := by
    apply IsCompact.of_isClosed_subset
      ((isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (α := ℝ) (a := -1) (b := 1))).image
        (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)))
      (hsClosed g b)
    intro z hz
    refine ⟨z.ofLp, ?_, rfl⟩
    intro i hi
    simpa only [mem_Icc, ← abs_le, coord_apply] using ((hK z).mp hz).2 i
  have hfin : (extremePoints ℝ K).Finite := finiteExtreme g b
  have hHull : convexHull ℝ (extremePoints ℝ K) = K := by
    have h := closure_convexHull_extremePoints hcK (hsConvex g b)
    rwa [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at h
  have he (z : extremePoints ℝ K) : ∃ t : ℝ, 0 < t ∧ x + t • (z : E n) ∈ C := by
    suffices (z : E n) ∈ rad C x from this
    rw [hf]
    exact ((hK z).mp (mem_extremePoints.mp z.property).1).1
  choose t ht hxt using he
  let _ : Finite (extremePoints ℝ K) := hfin.to_subtype
  have ho : IsOpen (⋂ z, Iio (t z)) := isOpen_iInter_of_finite fun _ => isOpen_Iio
  have hz : (0 : ℝ) ∈ ⋂ z, Iio (t z) := mem_iInter.mpr ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let s := ε / 2
  have hsp : 0 < s := by dsimp [s]; positivity
  have hst (z) : s < t z := by
    apply mem_iInter.mp (hball ?_) z
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsp]
    dsimp [s]
    linarith
  have hsmall : K ⊆ {z | x + s • z ∈ C} := by
    rw [← hHull]
    apply convexHull_min
    · intro z hz
      let v : extremePoints ℝ K := ⟨z, hz⟩
      have hx : x ∈ C := by
        have h0 : (0 : E n) ∈ rad C x := by rw [hf]; intro i; simp
        obtain ⟨r, hr, h⟩ := h0
        simpa using h
      have hs0 : 0 ≤ s / t v := by positivity [ht v]
      have hs1 : 0 ≤ 1 - s / t v := by
        linarith [(div_le_one (ht v)).2 (hst v).le]
      have hc := (coneConvex hC) hx (hxt v) hs1 hs0 (by ring)
      have hh := div_mul_cancel₀ s (ht v).ne'
      change x + s • z ∈ C
      convert hc using 1
      change x + s • z = (1 - s / t v) • x + (s / t v) • (x + t v • z)
      rw [smul_add, smul_smul, hh]
      module
    · intro u hu v hv a c ha hc hac
      change x + s • (a • u + c • v) ∈ C
      have hh := (coneConvex hC) hu hv ha hc hac
      have he : a • (x + s • u) + c • (x + s • v) =
          (a + c) • x + s • (a • u + c • v) := by module
      rwa [he, hac, one_smul] at hh
  refine ⟨⋂ i, {y : E n | |coord i (y - x)| < s}, isOpen_iInter_of_finite (fun i => ?_),
    mem_iInter.mpr (fun i => ?_), ?_⟩
  · exact isOpen_lt (((coord i).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).abs) continuous_const
  · simpa using hsp
  · intro y hy hyf
    let d := s⁻¹ • (y - x)
    have hd : d ∈ K := by
      apply (hK d).mpr
      constructor
      · intro i
        simpa [d] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hsp.le) (hyf i)
      · intro i
        have hi : |coord i (y - x)| < s := mem_iInter.mp hy i
        change |coord i (s⁻¹ • (y - x))| ≤ 1
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hsp)]
        exact (inv_mul_le_iff₀ hsp).mpr (by simpa using hi.le)
    have h := hsmall hd
    change x + s • (s⁻¹ • (y - x)) ∈ C at h
    simpa [smul_smul, hsp.ne', add_sub_cancel] using h

end Mo196467

namespace Mo196467
variable {n : ℕ}

lemma nearCombo {D : Set (E n)} (hD : IsConvexCone D) {w z : E n}
    (hw : w ∈ intrinsicInterior ℝ D) (hz : z ∈ closure D) {s : ℝ} (hs : 0 < s) :
    s • w + z ∈ D := by
  obtain ⟨w', hw', rfl⟩ := mem_intrinsicInterior.mp hw
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw')
  obtain ⟨b, hb, hzb⟩ := Metric.mem_closure_iff.mp hz (s * ε) (mul_pos hs hε)
  have hzA : z ∈ affineSpan ℝ D :=
    (closure_minimal (subset_affineSpan ℝ D) (affineSpan ℝ D).closed_of_finiteDimensional) hz
  have hbA : b ∈ affineSpan ℝ D := subset_affineSpan ℝ D hb
  let v : affineSpan ℝ D :=
    ⟨(w' : E n) + s⁻¹ • (z - b), by
      simpa only [vadd_eq_add, add_comm, vsub_eq_sub] using
        (affineSpan ℝ D).vadd_mem_of_mem_direction
          ((affineSpan ℝ D).direction.smul_mem s⁻¹
            ((affineSpan ℝ D).vsub_mem_direction hzA hbA)) w'.property⟩
  have hv : (v : E n) ∈ D := by
    apply hball
    change dist ((w' : E n) + s⁻¹ • (z - b)) (w' : E n) < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), ← dist_eq_norm]
    exact (inv_mul_lt_iff₀ hs).mpr hzb
  have hh := hD.2.1 _ (hD.2.2 s hs.le _ hv) _ hb
  have he : s • (v : E n) + b = s • (w' : E n) + z := by
    change s • ((w' : E n) + s⁻¹ • (z - b)) + b = _
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    module
  exact he ▸ hh

lemma closedRad {C : Set (E n)} (hC : IsConvexCone C)
    (hsec : ∀ P : AffineSubspace ℝ (E n), Module.finrank ℝ P.direction = 2 →
      IsPolyhedralSet (C ∩ (P : Set (E n)))) {x : E n} (hx : x ∈ C) :
    IsClosed (rad C x) := by
  classical
  let D := rad C x
  have hD : IsConvexCone D := by
    change IsConvexCone (rad C x)
    rw [radCone hC hx]
    exact addSubCone hC _
  apply isClosed_of_closure_subset
  intro z hz
  by_contra hn
  have hz0 : z ≠ 0 := by rintro rfl; exact hn hD.1
  obtain ⟨w, hw⟩ := Set.Nonempty.intrinsicInterior (coneConvex hD) ⟨0,hD.1⟩
  by_cases hdep : ∃ a : ℝ, a • z = w
  · obtain ⟨a, rfl⟩ := hdep
    let s : ℝ := (|a| + 1)⁻¹
    have hs : 0 < s := by dsimp [s]; positivity
    have hh := nearCombo hD hw hz hs
    have hsa : 0 < s * a + 1 := by
      have h := mul_nonneg hs.le (sub_nonneg.mpr (neg_abs_le a))
      have he : s * (|a| + 1) = 1 := inv_mul_cancel₀ (by positivity)
      linarith
    have hmem : (s * a + 1) • z ∈ D := by
      convert hh using 1
      module
    have hh' := hD.2.2 ((s * a + 1)⁻¹) (by positivity) _ hmem
    exact hn (by simpa [smul_smul, hsa.ne'] using hh')
  let v : Fin 2 → E n := ![w,z]
  have hv : LinearIndependent ℝ v := by
    apply linearIndependent_fin2.mpr
    exact ⟨hz0, fun a ha => hdep ⟨a, ha⟩⟩
  let L := Submodule.span ℝ (range v)
  let P := AffineSubspace.mk' x L
  have hp : Module.finrank ℝ P.direction = 2 := by
    have he : P.direction = L := AffineSubspace.direction_mk' x L
    exact (congrArg (fun A : Submodule ℝ (E n) => Module.finrank ℝ A) he).trans
      (by simpa [L] using (finrank_span_eq_card hv))
  have hwL : w ∈ L := Submodule.subset_span (mem_range_self (0 : Fin 2))
  have hzL : z ∈ L := Submodule.subset_span (mem_range_self (1 : Fin 2))
  obtain ⟨m, f, b, he⟩ := hsec P hp
  have hEq : C ∩ (P : Set (E n)) = hs f b := by
    rw [he]
    ext y
    simp [hs]
  have hPlane (d : E n) (hd : d ∈ L) :
      d ∈ D ↔ d ∈ rad (hs f b) x := by
    rw [← hEq]
    constructor
    · rintro ⟨t, ht, h⟩
      refine ⟨t, ht, h, AffineSubspace.mem_mk'.mpr ?_⟩
      simpa [vsub_eq_sub] using L.smul_mem t hd
    · rintro ⟨t, ht, h, _⟩
      exact ⟨t, ht, h⟩
  have hxhs : x ∈ hs f b := by
    rw [← hEq]
    exact ⟨hx, AffineSubspace.mem_mk'.mpr (by simp)⟩
  apply hn ((hPlane z hzL).mpr (step f b hxhs ?_))
  intro i hi
  have hcl : IsClosed {u : E n | f i u ≤ 0} :=
    isClosed_le (f i).continuous_of_finiteDimensional continuous_const
  apply closure_minimal (t := {u : E n | f i u ≤ 0}) ?_ hcl
    (show z ∈ closure {u : E n | ∃ s : ℝ, 0 < s ∧ u = s • w + z} from ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact active f b ((hPlane _ (L.add_mem (L.smul_mem s hwL) hzL)).mp
      (nearCombo hD hw hz hs)) i hi
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    let s := ε / (‖w‖ + 1)
    have hs : 0 < s := by dsimp [s]; positivity
    refine ⟨s • w + z, ⟨s, hs, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have he : s * (‖w‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith

end Mo196467

namespace Mo196467
variable {n : ℕ}

lemma polySet {ι : Type} [Finite ι] (f : ι → E n →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    IsPolyhedralSet (hs f b) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨m, f ∘ e.symm, b ∘ e.symm, ?_⟩
  ext x
  simp only [hs, mem_ofPred_eq, mem_iInter, Function.comp_apply]
  exact ⟨fun h i => h (e.symm i), fun h i => by simpa using h (e i)⟩

lemma polyCone {ι : Type} [Finite ι] (f : ι → E n →ₗ[ℝ] ℝ) :
    IsPolyhedralCone (hs f 0) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨m, f ∘ e.symm, ?_⟩
  ext x
  simp only [hs, mem_ofPred_eq, mem_iInter, Function.comp_apply, Pi.zero_apply]
  exact ⟨fun h i => h (e.symm i), fun h i => by simpa using h (e i)⟩

lemma separate {C : Set (E n)} (hC : IsConvexCone C) (hc : IsClosed C)
    {x : E n} (hx : x ∉ C) :
    ∃ f : E n →ₗ[ℝ] ℝ, (∀ y ∈ C, f y ≤ 0) ∧ 0 < f x := by
  obtain ⟨f, u, hu, hux⟩ := geometric_hahn_banach_closed_point (coneConvex hC) hc hx
  have hu0 : 0 < u := by simpa using hu 0 hC.1
  refine ⟨f.toLinearMap, ?_, hu0.trans hux⟩
  intro y hy
  change f y ≤ 0
  by_contra! h
  have ht : 0 < (u + 1) / f y := by positivity
  have hh := hu _ (hC.2.2 _ ht.le _ hy)
  simp only [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne'] at hh
  linarith

lemma closedRadPoly (k : ℕ) {C : Set (E n)} (hC : IsConvexCone C)
    (hclosed : ∀ x ∈ C, IsClosed (rad C x)) (L : Submodule ℝ (E n))
    (hL : (L : Set (E n)) ⊆ C)
    (hk : Module.finrank ℝ (E n) ≤ Module.finrank ℝ L + k) :
    IsPolyhedralCone C := by
  classical
  induction k using Nat.strong_induction_on generalizing C L with
  | h k ih =>
    have hc : IsClosed C := by
      convert hclosed 0 hC.1 using 1
      ext z
      exact ⟨fun hz => ⟨1, zero_lt_one, by simpa using hz⟩,
        fun ⟨t, ht, hz⟩ => by
          have hh := hC.2.2 t⁻¹ (by positivity) _ (by simpa using hz : t • z ∈ C)
          simpa [smul_smul, ht.ne'] using hh⟩
    let K := Metric.sphere (0 : E n) 1 ∩ (↑Lᗮ : Set (E n))
    have hK : IsCompact K := (isCompact_sphere _ _).inter_right Lᗮ.closed_of_finiteDimensional
    have H (x : K) : ∃ (U : Set (E n)) (m : ℕ) (f : Fin m → E n →ₗ[ℝ] ℝ),
        IsOpen U ∧ (x : E n) ∈ U ∧ (∀ y ∈ C, ∀ i, f i y ≤ 0) ∧
        ∀ y ∈ U, (∀ i, f i y ≤ 0) → y ∈ C := by
      let z : E n := x
      by_cases hz : z ∈ C
      · let L' := L ⊔ (ℝ ∙ z)
        have hne : z ≠ 0 := by
          intro h
          have hh : z ∈ Metric.sphere (0 : E n) 1 := x.property.1
          simp [h] at hh
        have hlt : L < L' := by
          apply lt_of_le_of_ne le_sup_left
          intro he
          have hzL : z ∈ L := by
            rw [he]
            exact Submodule.mem_sup.mpr ⟨0, L.zero_mem, z, Submodule.mem_span_singleton_self z, zero_add _⟩
          have hzO : z ∈ Lᗮ := x.property.2
          exact hne (inner_self_eq_zero.mp ((L.mem_orthogonal z).mp hzO z hzL))
        have hd := Submodule.finrank_lt_finrank_of_lt hlt
        have hle : Module.finrank ℝ L' ≤ Module.finrank ℝ (E n) :=
          Submodule.finrank_le L'
        have hk0 : k - 1 < k := by omega
        have hkle : Module.finrank ℝ (E n) ≤ Module.finrank ℝ L' + (k - 1) := by omega
        have hradC : IsConvexCone (rad C z) := radCone hC hz ▸ addSubCone hC _
        have hrclosed (d : E n) (hd : d ∈ rad C z) : IsClosed (rad (rad C z) d) := by
          obtain ⟨p, hp, he⟩ := rr hC hz hd
          rw [he]
          exact hclosed p hp
        have hL' : (L' : Set (E n)) ⊆ rad C z := by
          rw [radCone hC hz]
          intro d hd
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hd
          exact ⟨a, hL ha, b, hb, rfl⟩
        obtain ⟨m, f, hf⟩ := ih (k - 1) hk0 hradC hrclosed L' hL' hkle
        have hEq : rad C z = hs f 0 := by
          rw [hf]
          ext y
          simp [hs]
        obtain ⟨U, hU, hzU, hlocal⟩ := localHS hC f hEq
        have hz0 (i : Fin m) : f i z = 0 := by
          have hmem (a : ℝ) : a • z ∈ rad C z := by
            rw [radCone hC hz]
            exact ⟨0, hC.1, _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z),
              zero_add _⟩
          have hp : z ∈ hs f 0 := hEq ▸ (by simpa using hmem 1 : z ∈ rad C z)
          have hn : -z ∈ hs f 0 := hEq ▸ (by simpa using hmem (-1) : -z ∈ rad C z)
          have hpi := hp i
          have hni := hn i
          simp only [Pi.zero_apply, map_neg] at hpi hni
          linarith
        refine ⟨U, m, f, hU, hzU, ?_, ?_⟩
        · intro y hy i
          have hmem : y ∈ rad C z := by
            rw [radCone hC hz]
            exact ⟨y, hy, 0, Submodule.zero_mem _, add_zero _⟩
          exact (hEq ▸ hmem : y ∈ hs f 0) i
        · intro y hy hfy
          apply hlocal y hy
          intro i
          simpa [map_sub, hz0 i] using hfy i
      · obtain ⟨f, hf, hfx⟩ := separate hC hc hz
        refine ⟨{y | 0 < f y}, 1, fun _ => f,
          isOpen_lt continuous_const f.continuous_of_finiteDimensional, hfx,
          fun y hy _ => hf y hy, ?_⟩
        intro y hy hfy
        exact False.elim ((not_lt_of_ge (hfy 0)) hy)
    choose U m f hU hxU hvalid hlocal using H
    have hcover : K ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
    let I := Σ j : (t : Set K), Fin (m j.1)
    let g : I → E n →ₗ[ℝ] ℝ := fun i => f i.1.1 i.2
    have hcEq : C = hs g 0 := by
      ext y
      refine ⟨fun hy i => hvalid i.1.1 y hy i.2, ?_⟩
      intro hy
      obtain ⟨a, ha, z, hz, rfl⟩ := L.exists_add_mem_mem_orthogonal y
      have ha0 (i : I) : g i a = 0 := by
        have hp := hvalid i.1.1 a (hL ha) i.2
        have hn := hvalid i.1.1 (-a) (hL (L.neg_mem ha)) i.2
        rw [map_neg] at hn
        change f i.1.1 i.2 a = 0
        linarith
      have hzC : z ∈ C := by
        by_cases hz0 : z = 0
        · simpa [hz0] using hC.1
        have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        let w := ‖z‖⁻¹ • z
        have hw : w ∈ K := by
          refine ⟨?_, Lᗮ.smul_mem _ hz⟩
          simp [w, norm_smul, hn.ne']
        obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hw)
        obtain ⟨hj', hwU⟩ := mem_iUnion.mp hj
        have hwC : w ∈ C := by
          apply hlocal j w hwU
          intro i
          let p : I := ⟨⟨j, hj'⟩, i⟩
          have hh := hy p
          simp only [map_add, ha0 p, zero_add, Pi.zero_apply] at hh
          change g p w ≤ 0
          simpa [w] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn.le) hh
        have hh := hC.2.2 ‖z‖ hn.le w hwC
        simpa [w, smul_smul, hn.ne'] using hh
      exact hC.2.1 _ (hL ha) _ hzC
    rw [hcEq]
    exact polyCone g

lemma sectionPoly {C : Set (E n)} (h : IsPolyhedralCone C)
    (P : AffineSubspace ℝ (E n)) (hp : Module.finrank ℝ P.direction = 2) :
    IsPolyhedralSet (C ∩ (P : Set (E n))) := by
  obtain ⟨m, f, hf⟩ := h
  obtain hbot | ⟨p, hpP⟩ := P.eq_bot_or_nonempty
  · subst P
    refine ⟨1, fun _ => 0, fun _ => -1, ?_⟩
    ext x
    simp
  let L := P.direction
  let q : E n →ₗ[ℝ] E n := LinearMap.id - L.starProjection.toLinearMap
  have hq (y : E n) : q y = q p ↔ y ∈ P := by
    have he : q (y - p) = 0 ↔ y - p ∈ L := by
      change y - p - L.starProjection (y - p) = 0 ↔ _
      rw [sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
    rw [map_sub, sub_eq_zero] at he
    exact he.trans (P.vsub_right_mem_direction_iff_mem hpP y)
  let a (i : Fin n) := (coord i).comp q
  let g : Fin m ⊕ (Fin n ⊕ Fin n) → E n →ₗ[ℝ] ℝ :=
    Sum.elim f (Sum.elim a (fun i => -a i))
  let b : Fin m ⊕ (Fin n ⊕ Fin n) → ℝ :=
    Sum.elim 0 (Sum.elim (fun i => a i p) (fun i => -a i p))
  have he : C ∩ (P : Set (E n)) = hs g b := by
    ext y
    simp only [hf, mem_inter_iff, mem_iInter, mem_ofPred_eq, hs, g, b, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, LinearMap.neg_apply]
    have hqp : q y = q p ↔ y ∈ (P : Set (E n)) := hq y
    rw [← hqp]
    constructor
    · rintro ⟨hy, hpy⟩
      have hh (i : Fin n) : a i y = a i p := congrArg (coord i) hpy
      exact ⟨hy, fun i => (hh i).le, fun i => (congrArg Neg.neg (hh i)).le⟩
    · rintro ⟨hy, h₁, h₂⟩
      refine ⟨hy, ?_⟩
      apply PiLp.ext
      intro i
      have hh : a i y = a i p := le_antisymm (h₁ i) (by linarith [h₂ i])
      exact hh
  rw [he]
  exact polySet g b

end Mo196467

theorem OMA.solution : type_of% @OMA.S_mo_196467.main := by
  intro n C hC
  refine ⟨Mo196467.sectionPoly, ?_⟩
  intro h
  apply Mo196467.closedRadPoly (Module.finrank ℝ (Mo196467.E n)) hC
    (fun x hx => Mo196467.closedRad hC h hx) ⊥
  · intro x hx
    have ho : x = 0 := by
      change x ∈ (⊥ : Submodule ℝ (Mo196467.E n)) at hx
      simpa using hx
    exact ho.symm ▸ hC.1
  · simp
