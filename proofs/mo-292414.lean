import OMAStatements.S_mo_292414

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Topology BigOperators

namespace OMA.MoHelper

open OMA.S_mo_292414

variable (X : Scheme) [IsIntegral X]

private abbrev res {U V : X.Opens} (h : U ≤ V) : Γ(X, V) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom

private abbrev value (U : X.Opens) (h : Nonempty U) : Γ(X, U) →+* X.functionField :=
  (X.germToFunctionField U).hom

private lemma value_res {U V : X.Opens} (h : U ≤ V)
    (hu : Nonempty U) (hv : Nonempty V) (s : Γ(X, V)) :
    value X U hu (res X h s) = value X V hv s := by
  change valAt X U hu (X.presheaf.map (homOfLE h).op s) = valAt X V hv s
  dsimp [valAt, Scheme.germToFunctionField]
  rw [X.presheaf.germ_res_apply]

private lemma value_injective {U : X.Opens} (h : Nonempty U) :
    Function.Injective (value X U h) :=
  Scheme.germToFunctionField_injective X U

private lemma ne_inf {U V : X.Opens} (hu : Nonempty U) (hv : Nonempty V) :
    Nonempty ↥(U ⊓ V) := by
  obtain ⟨⟨x, hx⟩⟩ := hu
  obtain ⟨⟨y, hy⟩⟩ := hv
  obtain ⟨z, -, hzU, hzV⟩ :=
    PreirreducibleSpace.isPreirreducible_univ (X := X) (U : Set X) (V : Set X)
      U.isOpen V.isOpen
      ⟨x, Set.mem_univ x, hx⟩ ⟨y, Set.mem_univ y, hy⟩
  exact ⟨⟨z, hzU, hzV⟩⟩

private lemma nonempty_basic {U : X.Opens} (s : Γ(X, U)) :
    Nonempty ↥(X.basicOpen s) ↔ s ≠ 0 := by
  classical
  rw [TopologicalSpace.Opens.nonempty_coeSort, ← not_iff_not,
    TopologicalSpace.Opens.not_nonempty_iff_eq_bot, basicOpen_eq_bot_iff, not_not]

omit [IsIntegral X] in
private lemma affine_basic {V : X.Opens} (hV : IsAffineOpen V) (f : Γ(X, ⊤))
    (hf : X.basicOpen f ≤ V) : IsAffineOpen (X.basicOpen f) := by
  simpa only [res, Scheme.basicOpen_res, inf_eq_right.mpr hf] using
    hV.basicOpen (res X (le_top : V ≤ ⊤) f)

private lemma reg_res {U V : X.Opens} (h : U ≤ V) {a : X.functionField}
    (ha : RegularOn X V a) : RegularOn X U a := by
  intro hu
  have hv : Nonempty V := Nonempty.map (fun x : U ↦ ⟨x.1, h x.2⟩) hu
  obtain ⟨s, hs⟩ := ha hv
  exact ⟨res X h s, (value_res X h hu hv s).trans hs⟩

private lemma reg_mul {U : X.Opens} {a b : X.functionField}
    (ha : RegularOn X U a) (hb : RegularOn X U b) : RegularOn X U (a * b) := by
  intro hu
  obtain ⟨s, hs⟩ := ha hu
  obtain ⟨t, ht⟩ := hb hu
  exact ⟨s * t, (map_mul (value X U hu) s t).trans (congrArg₂ (· * ·) hs ht)⟩

private lemma reg_cover {ι : Type*} {U : X.Opens} (V : ι → X.Opens)
    (hle : ∀ i, V i ≤ U) (hcov : U ≤ ⨆ i, V i) (hne : ∀ i, Nonempty (V i))
    {a : X.functionField} (ha : ∀ i, RegularOn X (V i) a) : RegularOn X U a := by
  intro hu
  choose s hs using fun i ↦ ha i (hne i)
  have hc : ∀ i j,
      res X (inf_le_left : V i ⊓ V j ≤ V i) (s i) =
      res X (inf_le_right : V i ⊓ V j ≤ V j) (s j) := by
    intro i j
    have hij := ne_inf X (hne i) (hne j)
    apply value_injective X hij
    rw [value_res X inf_le_left hij (hne i), value_res X inf_le_right hij (hne j)]
    exact (hs i).trans (hs j).symm
  obtain ⟨g, hg, -⟩ := X.sheaf.existsUnique_gluing' (U := V) U
    (fun i ↦ homOfLE (hle i)) hcov s hc
  obtain ⟨⟨x, hx⟩⟩ := hu
  obtain ⟨i, -⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov hx)
  refine ⟨g, ?_⟩
  change value X U _ g = a
  rw [← value_res X (hle i) (hne i) _ g]
  exact (congrArg (value X (V i) (hne i)) (hg i)).trans (hs i)

omit [IsIntegral X] in
private lemma finite_cover [CompactSpace X] (U : X → X.Opens) (hU : ∀ x, x ∈ U x) :
    ∃ t : Finset X, (⊤ : X.Opens) ≤ ⨆ i : t, U i.1 := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hU x⟩)
  refine ⟨t, fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
  exact ⟨⟨i, hit⟩, hxi⟩

private lemma clear_global [CompactSpace X] (f : Γ(X, ⊤))
    (hf : Nonempty ↥(X.basicOpen f)) (s : Γ(X, X.basicOpen f)) (htop : Nonempty (⊤ : X.Opens)) :
    ∃ (n : ℕ) (g : Γ(X, ⊤)),
      value X ⊤ htop g = value X ⊤ htop f ^ n * value X (X.basicOpen f) hf s := by
  classical
  have hcov : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    intro x
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    exact ⟨U, hU, hx⟩
  choose U hU hmem using hcov
  obtain ⟨t, ht⟩ := finite_cover X U hmem
  have hne (i : t) : Nonempty (U i.1) := ⟨⟨i.1, hmem i.1⟩⟩
  have hloc (i : t) : ∃ (n : ℕ) (g : Γ(X, U i.1)),
      value X (U i.1) (hne i) g = value X ⊤ htop f ^ n * value X (X.basicOpen f) hf s := by
    let r : Γ(X, U i.1) := res X le_top f
    have hr : X.basicOpen r = U i.1 ⊓ X.basicOpen f := X.basicOpen_res f _
    have hle : X.basicOpen r ≤ X.basicOpen f := hr.le.trans inf_le_right
    have hnr : Nonempty ↥(X.basicOpen r) := hr.symm ▸ ne_inf X (hne i) hf
    let _ := (hU i.1).isLocalization_basicOpen r
    obtain ⟨n, g, hg⟩ := IsLocalization.Away.surj r (res X hle s)
    change res X hle s * res X (X.basicOpen_le r) r ^ n =
      res X (X.basicOpen_le r) g at hg
    refine ⟨n, g, ?_⟩
    have he := congrArg (value X (X.basicOpen r) hnr) hg.symm
    rw [map_mul, map_pow, value_res X (X.basicOpen_le r) hnr (hne i),
      value_res X (X.basicOpen_le r) hnr (hne i), value_res X hle hnr hf,
      show value X (U i.1) (hne i) r = value X ⊤ htop f from value_res X le_top (hne i) htop f,
      mul_comm] at he
    exact he
  choose n g hg using hloc
  let N := t.attach.sup n
  refine ⟨N, reg_cover X (fun i : t ↦ U i.1) (fun _ ↦ le_top) ht hne ?_ htop⟩
  intro i hi
  have hni : n i ≤ N := Finset.le_sup (Finset.mem_attach t i)
  refine ⟨(res X le_top f) ^ (N - n i) * g i, ?_⟩
  change value X (U i.1) hi _ = _
  rw [map_mul, map_pow, value_res X le_top hi htop, hg i, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hni]

variable {X}

private lemma transition (L : Line X) (i j : X) : L.g i j * L.g j i = 1 :=
  (L.cocycle i j i).trans (L.diag i)

private lemma transition_ne (L : Line X) (i j : X) : L.g i j ≠ 0 := by
  intro h
  exact zero_ne_one (by simpa only [h, zero_mul] using transition L i j)

private lemma glues_coordinate (L : Line X) (n : ℤ)
    (s : ∀ i, Γ(X, L.U i)) (j : X) :
    Glues L n s ↔ ∃ a : X.functionField, ∀ i, coeff L s i = L.g i j ^ n * a := by
  constructor
  · intro hs
    exact ⟨coeff L s j, fun i ↦ hs i j⟩
  · rintro ⟨a, ha⟩ i k
    rw [ha i, ha k, ← mul_assoc, ← mul_zpow, L.cocycle]

private lemma dual_multipliers (L : Line X) : HasDual L ↔ Nontrivial (Multipliers L) := by
  let z : Multipliers L := ⟨fun _ ↦ 0, by
    intro i j h u hu
    change res X inf_le_left 0 * u = res X inf_le_right 0
    rw [map_zero, zero_mul, map_zero]⟩
  have hc (s : ∀ i, Γ(X, L.U i)) (i j : X) :
      coeff L s i * L.g i j = coeff L s j ↔
        coeff L s i = L.g i j ^ (-1 : ℤ) * coeff L s j := by
    rw [zpow_neg_one, eq_inv_mul_iff_mul_eq₀ (transition_ne L i j), mul_comm (L.g i j)]
  constructor
  · rintro ⟨s, hs, i, hi⟩
    let m : Multipliers L := ⟨s, by
      intro j k h u hu
      change res X inf_le_left (s j) * u = res X inf_le_right (s k)
      apply value_injective X h
      rw [map_mul, value_res X inf_le_left h ⟨⟨j, L.mem j⟩⟩,
        value_res X inf_le_right h ⟨⟨k, L.mem k⟩⟩]
      change coeff L s j * valAt X _ h u = coeff L s k
      rw [hu]
      exact (hc s j k).mpr (hs j k)⟩
    exact ⟨⟨m, z, fun he ↦ hi (congrArg (fun m : Multipliers L ↦ m.1 i) he)⟩⟩
  · intro hn
    obtain ⟨m, hm⟩ := exists_ne z
    refine ⟨m.1, ?_, ?_⟩
    · intro i j
      apply (hc m.1 i j).mp
      have h := ne_inf X (U := L.U i) (V := L.U j) ⟨⟨i, L.mem i⟩⟩ ⟨⟨j, L.mem j⟩⟩
      obtain ⟨u, hu⟩ := L.reg i j h
      have he := congrArg (value X _ h) (m.2 i j h u hu)
      change value X _ h (res X inf_le_left (m.1 i) * u) =
        value X _ h (res X inf_le_right (m.1 j)) at he
      rw [map_mul, value_res X inf_le_left h ⟨⟨i, L.mem i⟩⟩,
        value_res X inf_le_right h ⟨⟨j, L.mem j⟩⟩] at he
      change coeff L m.1 i * valAt X _ h u = coeff L m.1 j at he
      rwa [hu] at he
    · by_contra h
      apply hm
      apply Subtype.ext
      funext i
      exact not_ne_iff.mp (fun hi ↦ h ⟨i, hi⟩)

private lemma small_dual [CompactSpace X] (hsmall : SmallOpens X) (L : Line X) :
    HasDual L := by
  classical
  let j : X := Classical.arbitrary X
  have htop : Nonempty (⊤ : X.Opens) := ⟨⟨j, trivial⟩⟩
  obtain ⟨t, hcov⟩ := finite_cover X L.U L.mem
  have hne (i : X) : Nonempty (L.U i) := ⟨⟨i, L.mem i⟩⟩
  have hden (i : t) : ∃ b c : Γ(X, ⊤), b ≠ 0 ∧
      value X ⊤ htop c = L.g j i.1 * value X ⊤ htop b := by
    obtain ⟨f, hf, hle⟩ := hsmall _ (ne_inf X (hne j) (hne i.1))
    obtain ⟨s, hs⟩ := reg_res X hle (L.reg j i.1) hf
    obtain ⟨n, c, hc⟩ := clear_global X f hf s htop
    refine ⟨f ^ n, c, pow_ne_zero n ((nonempty_basic X f).mp hf), ?_⟩
    change value X (X.basicOpen f) hf s = _ at hs
    rw [map_pow, hc, hs, mul_comm]
  choose b c hb hc using hden
  let B : Γ(X, ⊤) := ∏ i : t, b i
  let a := value X ⊤ htop B
  have ha : a ≠ 0 := by
    intro h
    apply (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hb i) : B ≠ 0)
    exact value_injective X htop (h.trans (map_zero _).symm)
  have hreg (i : t) : RegularOn X (L.U i.1) (L.g j i.1 * a) := by
    let d : Γ(X, ⊤) := ∏ k ∈ Finset.univ.erase i, b k
    have hB : B = b i * d := (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)).symm
    apply reg_res X le_top
    intro h
    refine ⟨c i * d, ?_⟩
    change value X ⊤ htop _ = _
    rw [map_mul, hc, mul_assoc, ← map_mul, ← hB]
  have hall (i : X) : RegularOn X (L.U i) (L.g j i * a) := by
    apply reg_cover X (fun k : t ↦ L.U i ⊓ L.U k.1) (fun _ ↦ inf_le_left)
    · rw [← inf_iSup_eq]
      exact le_inf le_rfl (le_top.trans hcov)
    · intro k
      exact ne_inf X (hne i) (hne k.1)
    · intro k
      have he : L.g k.1 i * (L.g j k.1 * a) = L.g j i * a := by
        rw [← mul_assoc, mul_comm (L.g k.1 i), L.cocycle]
      rw [← he]
      exact reg_mul X (inf_comm (L.U i) (L.U k.1) ▸ L.reg k.1 i)
        (reg_res X inf_le_right (hreg k))
  choose s hs using fun i ↦ hall i (hne i)
  have hcoeff (i : X) : coeff L s i = L.g j i * a := hs i
  refine ⟨s, (glues_coordinate L (-1) s j).mpr ⟨a, fun i ↦ ?_⟩, j, ?_⟩
  · rw [hcoeff, zpow_neg_one, inv_eq_of_mul_eq_one_right (transition L i j)]
  · intro h
    have he := hcoeff j
    change value X (L.U j) (hne j) (s j) = L.g j j * a at he
    rw [h, map_zero, L.diag, one_mul] at he
    exact ha he.symm

private lemma ample_dual_small (L : Line X) (hL : Ample L) (hD : HasDual L) :
    SmallOpens X := by
  intro V hV
  obtain ⟨⟨x, hx⟩⟩ := hV
  obtain ⟨n, hn, s, hs, W, -, hxW, hWV, hW⟩ := hL V x hx
  obtain ⟨t, ht, j, hj⟩ := hD
  have hne (i : X) : Nonempty (L.U i) := ⟨⟨i, L.mem i⟩⟩
  let p (i : X) : Γ(X, L.U i) := t i ^ n * s i
  let a := coeff L t x ^ n * coeff L s x
  have hp (i : X) : value X (L.U i) (hne i) (p i) = a := by
    dsimp only [p]
    rw [map_mul, map_pow]
    change coeff L t i ^ n * coeff L s i = a
    rw [ht i x, hs i x, zpow_neg_one, zpow_natCast, mul_pow, inv_pow]
    have hgi := pow_ne_zero n (transition_ne L i x)
    calc
      _ = ((L.g i x ^ n)⁻¹ * L.g i x ^ n) * a := by dsimp [a]; ring
      _ = a := by rw [inv_mul_cancel₀ hgi, one_mul]
  have hcov : (⊤ : X.Opens) ≤ ⨆ i, L.U i :=
    fun i _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨i, L.mem i⟩
  have htop : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  obtain ⟨f, hf⟩ := reg_cover X L.U (fun _ ↦ le_top) hcov hne
    (fun i _ ↦ ⟨p i, hp i⟩) htop
  have hres (i : X) : res X le_top f = p i := by
    apply value_injective X (hne i)
    rw [value_res X le_top (hne i) htop, hp i]
    exact hf
  have hsx : s x ≠ 0 := by
    apply (nonempty_basic X (s x)).mp
    rw [← hW x]
    exact ⟨⟨x, hxW, L.mem x⟩⟩
  have ha : a ≠ 0 := by
    have htj : coeff L t j ≠ 0 := by
      change value X (L.U j) (hne j) (t j) ≠ 0
      exact fun he ↦ hj (value_injective X (hne j) (he.trans (map_zero _).symm))
    have htx : coeff L t x ≠ 0 := by
      intro h
      apply htj
      rw [ht j x, h, mul_zero]
    exact mul_ne_zero (pow_ne_zero n htx) (fun he ↦
      hsx (value_injective X (hne x) (he.trans (map_zero (value X (L.U x) (hne x))).symm)))
  refine ⟨f, (nonempty_basic X f).mpr ?_, ?_⟩
  · intro h
    apply ha
    change value X ⊤ htop f = a at hf
    rw [h, map_zero] at hf
    exact hf.symm
  · intro i hi
    have he : L.U i ⊓ X.basicOpen f = X.basicOpen (p i) := by
      rw [← X.basicOpen_res f (homOfLE (le_top : L.U i ≤ ⊤)).op]
      exact congrArg X.basicOpen (hres i)
    have hpi : i ∈ X.basicOpen (p i) := he ▸ ⟨L.mem i, hi⟩
    simp only [p, X.basicOpen_mul] at hpi
    have hw : i ∈ W ⊓ L.U i := hW i ▸ hpi.2
    exact hWV hw.1

variable (X)

private lemma ample_unit : Ample (unitLine X) ↔ Separates X := by
  constructor
  · intro h V x hx
    obtain ⟨n, -, s, -, W, -, hxW, hWV, hW⟩ := h V x hx
    have he := hW x
    change W ⊓ ⊤ = X.basicOpen (s x) at he
    rw [inf_top_eq] at he
    exact ⟨s x, he ▸ hxW, he ▸ hWV⟩
  · intro h V x hx
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    obtain ⟨f, hf, hle⟩ := h (U ⊓ V) x ⟨hxU, hx⟩
    refine ⟨1, Nat.one_pos, fun _ ↦ f, ?_, X.basicOpen f,
      affine_basic X hU f (hle.trans inf_le_left), hf, hle.trans inf_le_right, ?_⟩
    · intro i j
      change value X ⊤ ⟨⟨i, trivial⟩⟩ f = (1 : X.functionField) ^ (1 : ℤ) *
        value X ⊤ ⟨⟨j, trivial⟩⟩ f
      rw [one_zpow, one_mul]
    · intro i
      exact inf_top_eq _

omit [IsIntegral X] in
private lemma separates_quasiAffine [CompactSpace X] : Separates X ↔ X.IsQuasiAffine := by
  constructor
  · intro h
    apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
    intro x
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    obtain ⟨f, hf, hle⟩ := h U x hx
    exact ⟨f, affine_basic X hU f hle, hf⟩
  · intro h V x hx
    obtain ⟨_, ⟨_, ⟨f, -, rfl⟩, rfl⟩, hf, hle⟩ :=
      (Scheme.IsQuasiAffine.isBasis_basicOpen X).exists_subset_of_mem_open hx V.isOpen
    exact ⟨f, hf, hle⟩

private lemma small_affine [CompactSpace X] :
    SmallOpens X ↔ ∃ f : Γ(X, ⊤), Nonempty ↥(X.basicOpen f) ∧ IsAffineOpen (X.basicOpen f) := by
  constructor
  · intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    obtain ⟨f, hf, hle⟩ := h U ⟨⟨x, hx⟩⟩
    exact ⟨f, hf, affine_basic X hU f hle⟩
  · rintro ⟨f, hf, ha⟩ V hV
    obtain ⟨⟨x, hx, hxV⟩⟩ := ne_inf X hf hV
    obtain ⟨s, hsle, hsx⟩ := ha.exists_basicOpen_le ⟨x, hxV⟩ hx
    have htop : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
    obtain ⟨n, g, hg⟩ := clear_global X f hf s htop
    let r : Γ(X, X.basicOpen f) := res X le_top f
    have hres : res X le_top g = r ^ n * s := by
      apply value_injective X hf
      rw [map_mul, map_pow, value_res X le_top hf htop]
      exact hg.trans (congrArg (fun z ↦ z ^ n * value X (X.basicOpen f) hf s)
        (value_res X le_top hf htop f).symm)
    have hr : X.basicOpen r = X.basicOpen f := by
      change X.basicOpen (X.presheaf.map (homOfLE le_top).op f) = X.basicOpen f
      rw [X.basicOpen_res, inf_idem]
    have he : X.basicOpen (f * g) = X.basicOpen s := by
      rw [X.basicOpen_mul, ← X.basicOpen_res g (homOfLE (le_top : X.basicOpen f ≤ ⊤)).op]
      change X.basicOpen (res X le_top g) = _
      rw [hres]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [pow_zero, one_mul]
      · rw [X.basicOpen_mul, X.basicOpen_pow _ hn, hr]
        exact inf_eq_right.mpr (X.basicOpen_le s)
    exact ⟨f * g, he.symm ▸ ⟨⟨x, hsx⟩⟩, he.symm ▸ hsle⟩

private lemma obstruction_small : Obstruction X ↔ ¬ SmallOpens X := by
  classical
  constructor
  · rintro ⟨V, hV, h⟩ hs
    obtain ⟨f, hf, hle⟩ := hs V hV
    exact (nonempty_basic X f).mp hf (h f hle)
  · intro hs
    by_contra ho
    apply hs
    intro V hV
    by_contra hf
    apply ho
    refine ⟨V, hV, fun f hle ↦ ?_⟩
    by_contra h
    exact hf ⟨f, (nonempty_basic X f).mpr h, hle⟩

end OMA.MoHelper

open OMA.S_mo_292414 OMA.MoHelper

theorem OMA.solution : type_of% @OMA.S_mo_292414.main := by
  intro Y _ _ ⟨L, hL⟩
  refine ⟨ample_unit Y, ?_, ?_, ?_, small_dual, separates_quasiAffine Y, small_affine Y,
    dual_multipliers, glues_coordinate⟩
  · exact ⟨fun ⟨M, hM, hd⟩ ↦ ample_dual_small M hM hd, fun h ↦ ⟨L, hL, small_dual h L⟩⟩
  · rw [obstruction_small]
    exact ⟨fun ⟨M, _, hd⟩ h ↦ hd (small_dual h M),
      fun h ↦ ⟨L, hL, fun hd ↦ h (ample_dual_small L hL hd)⟩⟩
  · rw [obstruction_small]
    exact ⟨fun ha h ↦ ha L hL (small_dual h L), fun h M hM hd ↦ h (ample_dual_small M hM hd)⟩
