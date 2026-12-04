import OMAStatements.S_mo_432424
import Mathlib

open OMA.S_mo_432424

section

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

abbrev moLine (x : V) : Submodule D V := Submodule.span D {x}

abbrev moT (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module D V] :=
  Subgroup.closure (LinearEquiv.transvections D V)

def moTr {f : Module.Dual D V} {x : V} (h : f x = 0) : moT D V :=
  ⟨LinearEquiv.transvection h, Subgroup.subset_closure ⟨f, x, h, rfl⟩⟩

lemma moGen {B : Subgroup (moT D V)}
    (h : ∀ (f : Module.Dual D V) (x : V) (hx : f x = 0), moTr hx ∈ B) :
    B = ⊤ := by
  apply top_unique
  intro t _
  have ht : (t : V ≃ₗ[D] V) ∈ B.map (moT D V).subtype := by
    refine ((Subgroup.closure_le _).2 ?_) t.property
    rintro g ⟨f, x, hx, rfl⟩
    exact ⟨moTr hx, h f x hx, rfl⟩
  obtain ⟨s, hs, he⟩ := ht
  exact (Subtype.ext he : s = t) ▸ hs

lemma moTrApply {f : Module.Dual D V} {x : V} (h : f x = 0) (y : V) :
    (moTr h : V ≃ₗ[D] V) y = y + f y • x :=
  LinearEquiv.transvection.apply h y

lemma moTrAdd (f : Module.Dual D V) {x y : V} (hx : f x = 0) (hy : f y = 0) :
    moTr hx * moTr hy = moTr (show f (x + y) = 0 by simp [hx, hy]) := by
  apply Subtype.ext
  ext w
  simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, moTrApply, map_add, map_smul,
    hy, zero_smul, add_zero, smul_add]
  abel

lemma moTrComm (f g : Module.Dual D V) {x : V} (hf : f x = 0) (hg : g x = 0) :
    moTr hf * moTr hg = moTr hg * moTr hf := by
  apply Subtype.ext
  ext w
  simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, moTrApply, map_add, map_smul,
    hf, hg, zero_smul, add_zero]
  abel

lemma moTrZero (f : Module.Dual D V) :
    moTr (map_zero f) = (1 : moT D V) := by
  apply Subtype.ext
  ext w
  simp [moTrApply]

lemma moSeparate (S : Submodule D V) {x : V} (hx : x ∉ S) :
    ∃ f : Module.Dual D V, (∀ y ∈ S, f y = 0) ∧ f x = 1 := by
  classical
  let b := Module.Basis.ofVectorSpace D (V ⧸ S)
  have hn : S.mkQ x ≠ 0 := by simpa using hx
  have he : ∃ i, b.coord i (S.mkQ x) ≠ 0 := by
    by_contra! h
    apply hn
    apply b.ext_elem
    intro i
    simpa [Module.Basis.coord_apply] using h i
  obtain ⟨i, hi⟩ := he
  let g := (b.coord i).comp S.mkQ
  let f := (LinearMap.toSpanSingleton D D (g x)⁻¹).comp g
  refine ⟨f, ?_, ?_⟩
  · intro y hy
    have hz : S.mkQ y = 0 := by simpa using hy
    simp [f, g, hz]
  · change g x * (g x)⁻¹ = 1
    exact mul_inv_cancel₀ hi

lemma moOutside (x : V) (hr : 2 ≤ Module.rank D V) :
    ∃ y : V, y ∉ moLine (D := D) x := by
  by_contra! h
  have ht : moLine (D := D) x = ⊤ := top_unique fun y _ => h y
  have hb := rank_span_le (R := D) ({x} : Set V)
  rw [Cardinal.mk_singleton] at hb
  change Module.rank D (moLine (D := D) x) ≤ 1 at hb
  rw [ht, rank_top] at hb
  exact (by norm_num : ¬ (2 : Cardinal) ≤ 1) (hr.trans hb)

lemma moOutsidePair (x y : V) (hr : 2 < Module.rank D V) :
    ∃ z : V, z ∉ Submodule.span D ({x, y} : Set V) := by
  by_contra! h
  have ht : Submodule.span D ({x, y} : Set V) = ⊤ := top_unique fun z _ => h z
  have hb := rank_span_le (R := D) ({x, y} : Set V)
  rw [ht, rank_top] at hb
  have hc : Cardinal.mk ({x, y} : Set V) ≤ 2 := by
    simpa [Cardinal.mk_singleton, one_add_one_eq_two] using
      (Cardinal.mk_insert_le (a := x) (s := ({y} : Set V)))
  exact (not_le_of_gt hr) (hb.trans hc)

lemma moLineScale {x : V} {a : D} (ha : a ≠ 0) :
    moLine (D := D) (a • x) = moLine (D := D) x := by
  apply (Submodule.span_singleton_eq_span_singleton).2
  refine ⟨(Units.mk0 a ha)⁻¹, ?_⟩
  change a⁻¹ • (a • x) = x
  simp [smul_smul, ha]

lemma moLineCoeff {x y : V} (hx : x ≠ 0)
    (h : moLine (D := D) x = moLine (D := D) y) :
    ∃ a : D, a ≠ 0 ∧ x = a • y := by
  have hm : x ∈ moLine (D := D) y := h ▸ Submodule.subset_span (Set.mem_singleton x)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  exact hx (by simpa using ha.symm)

lemma moLineMap (e : V ≃ₗ[D] V) {x y : V}
    (h : moLine (D := D) x = moLine (D := D) y) :
    moLine (D := D) (e x) = moLine (D := D) (e y) := by
  rcases (Submodule.span_singleton_eq_span_singleton).1 h with ⟨a, rfl⟩
  apply (Submodule.span_singleton_eq_span_singleton).2
  exact ⟨a, (e.map_smul (a : D) x).symm⟩

lemma moMove {x y z : V} (hy : y ∉ moLine (D := D) x) (hz : z ∉ moLine (D := D) x) :
    ∃ t : moT D V, (t : V ≃ₗ[D] V) x = x ∧
      moLine (D := D) ((t : V ≃ₗ[D] V) y) = moLine (D := D) z := by
  classical
  obtain ⟨f, hf, hfy⟩ := moSeparate _ hy
  obtain ⟨g, hg, hgz⟩ := moSeparate _ hz
  have hall : ∃ k : Module.Dual D V, k x = 0 ∧ k y ≠ 0 ∧ k z ≠ 0 := by
    have hx : x ∈ moLine (D := D) x := Submodule.subset_span (Set.mem_singleton x)
    by_cases hfz : f z = 0
    · by_cases hgy : g y = 0
      · exact ⟨f + g, by simp [hf x hx, hg x hx], by simp [hfy, hgy],
          by simp [hfz, hgz]⟩
      · exact ⟨g, hg x hx, hgy, hgz.symm ▸ one_ne_zero⟩
    · exact ⟨f, hf x hx, hfy.symm ▸ one_ne_zero, hfz⟩
  obtain ⟨k, hkx, hky, hkz⟩ := hall
  let a := k y * (k z)⁻¹
  have ha : a ≠ 0 := mul_ne_zero hky (inv_ne_zero hkz)
  let v := (k y)⁻¹ • (a • z - y)
  have hv : k v = 0 := by
    simp [v, a, smul_eq_mul, hkz]
  refine ⟨moTr hv, by simp [moTrApply, hkx], ?_⟩
  rw [moTrApply]
  have he : y + k y • v = a • z := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hky, one_smul]
    abel
  rw [he]
  exact moLineScale ha

lemma moCompare {e : V ≃ₗ[D] V} {x y : V} (hx : x ≠ 0)
    (hy : y ∉ moLine (D := D) x) {a b c : D} (ha : e x = a • x) (hb : e y = b • y)
    (hc : e (x + y) = c • (x + y)) : a = b := by
  obtain ⟨f, hf, hfy⟩ := moSeparate _ hy
  have hfx := hf x (Submodule.subset_span (Set.mem_singleton x))
  rw [map_add, ha, hb, smul_add] at hc
  have hbc : b = c := by
    simpa [map_add, map_smul, hfx, hfy] using congrArg f hc
  subst c
  have hs : a • x = b • x := add_right_cancel hc
  have hz : (a - b) • x = 0 := by rw [sub_smul, hs, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx)

lemma moCentral (hr : 2 ≤ Module.rank D V) (e : V ≃ₗ[D] V)
    (he : ∀ x : V, moLine (D := D) (e x) = moLine (D := D) x) :
    e ∈ Subgroup.center (V ≃ₗ[D] V) := by
  have hs (x : V) : ∃ a : D, e x = a • x := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · obtain ⟨a, _, ha⟩ := moLineCoeff (e.map_ne_zero_iff.mpr hx) (he x)
      exact ⟨a, ha⟩
  obtain ⟨x, hx⟩ := moOutside (0 : V) hr
  have hx0 : x ≠ 0 := by intro h; subst x; exact hx (Submodule.zero_mem _)
  obtain ⟨z, hz⟩ := moOutside x hr
  obtain ⟨a, ha⟩ := hs x
  obtain ⟨b, hb⟩ := hs z
  obtain ⟨c, hc⟩ := hs (x + z)
  have hab := moCompare hx0 hz ha hb hc
  have hall (y : V) : e y = a • y := by
    by_cases hy0 : y = 0
    · simp [hy0]
    obtain ⟨d, hd⟩ := hs y
    by_cases hy : y ∈ moLine (D := D) x
    · have hle : moLine (D := D) y ≤ moLine (D := D) x :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy)
      obtain ⟨p, hp⟩ := hs (y + z)
      have hdb := moCompare hy0 (fun h => hz (hle h)) hd hb hp
      simpa [hab, hdb] using hd
    · obtain ⟨p, hp⟩ := hs (x + y)
      have had := moCompare hx0 hy ha hd hp
      simpa [had] using hd
  apply Subgroup.mem_center_iff.mpr
  intro g
  ext y
  simp only [LinearEquiv.mul_apply, hall, map_smul]

lemma moOrbit (K : Subgroup (moT D V)) (hK : K.Normal) {n : moT D V} (hn : n ∈ K)
    {x : V} (hx : moLine (D := D) ((n : V ≃ₗ[D] V) x) ≠ moLine (D := D) x) :
    ∀ y z : V, y ≠ 0 → z ≠ 0 →
      ∃ k ∈ K, moLine (D := D) ((k : V ≃ₗ[D] V) y) = moLine (D := D) z := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  have hnx : (n : V ≃ₗ[D] V) x ∉ moLine (D := D) x := by
    intro hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    have han : a ≠ 0 := by
      rintro rfl
      exact hx0 ((n : V ≃ₗ[D] V).map_eq_zero_iff.mp (by simpa using ha.symm))
    exact hx (ha ▸ moLineScale han)
  have hbase (y : V) (hy0 : y ≠ 0) :
       ∃ k ∈ K, moLine (D := D) ((k : V ≃ₗ[D] V) x) = moLine (D := D) y := by
    by_cases hy : y ∈ moLine (D := D) x
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
      have han : a ≠ 0 := by
        rintro rfl
        exact hy0 (by simpa using ha.symm)
      refine ⟨1, K.one_mem, ?_⟩
      change moLine (D := D) x = moLine (D := D) y
      exact (ha ▸ moLineScale han).symm
    · obtain ⟨t, ht, hty⟩ := moMove hnx hy
      refine ⟨t * n * t⁻¹, hK.conj_mem n hn t, ?_⟩
      have hi : (↑(t⁻¹) : V ≃ₗ[D] V) x = x := by
        change (t : V ≃ₗ[D] V).symm x = x
        exact (congrArg (t : V ≃ₗ[D] V).symm ht).symm.trans
          ((t : V ≃ₗ[D] V).symm_apply_apply x)
      simpa only [Subgroup.coe_mul, LinearEquiv.mul_apply, hi] using hty
  intro y z hy hz
  obtain ⟨s, hs, hsy⟩ := hbase y hy
  obtain ⟨t, ht, htz⟩ := hbase z hz
  refine ⟨t * s⁻¹, K.mul_mem ht (K.inv_mem hs), ?_⟩
  have h := moLineMap ((↑(t * s⁻¹) : V ≃ₗ[D] V)) hsy
  rw [← htz, ← h]
  simp

lemma moConjLine {k : moT D V} {f : Module.Dual D V} {x y : V}
    (hf : f x = 0) {a : D} (ha : a ≠ 0) (hk : (k : V ≃ₗ[D] V) x = a • y) :
    ∃ g : Module.Dual D V, ∃ hg : g y = 0, k * moTr hf = moTr hg * k := by
  let F := f.comp (k : V ≃ₗ[D] V).symm.toLinearMap
  let g := (LinearMap.toSpanSingleton D D a).comp F
  have hF : F ((k : V ≃ₗ[D] V) x) = 0 := by simp [F, hf]
  rw [hk, map_smul, smul_eq_mul] at hF
  have hg : g y = 0 := by
    change F y * a = 0
    rw [(mul_eq_zero.mp hF).resolve_left ha, zero_mul]
  refine ⟨g, hg, ?_⟩
  apply Subtype.ext
  ext w
  simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, moTrApply, map_add, map_smul, hk,
    smul_smul]
  change _ + (f w * a) • y = _ + (F ((k : V ≃ₗ[D] V) w) * a) • y
  simp [F]

lemma moAbelian {K : Subgroup (moT D V)} [K.Normal]
    (ho : ∀ y z : V, y ≠ 0 → z ≠ 0 →
      ∃ k ∈ K, moLine (D := D) ((k : V ≃ₗ[D] V) y) = moLine (D := D) z)
    (s t : moT D V) :
    QuotientGroup.mk' K s * QuotientGroup.mk' K t =
      QuotientGroup.mk' K t * QuotientGroup.mk' K s := by
  let q := QuotientGroup.mk' K
  have hgen (f g : Module.Dual D V) (x y : V) (hx : f x = 0) (hy : g y = 0) :
      q (moTr hx) * q (moTr hy) = q (moTr hy) * q (moTr hx) := by
    by_cases hxn : x = 0
    · subst x
      simp [moTrZero]
    by_cases hyn : y = 0
    · subst y
      simp [moTrZero]
    obtain ⟨k, hk, hkl⟩ := ho x y hxn hyn
    obtain ⟨a, ha, hka⟩ := moLineCoeff ((k : V ≃ₗ[D] V).map_ne_zero_iff.mpr hxn) hkl
    obtain ⟨F, hF, he⟩ := moConjLine hx ha hka
    have hqk : q k = 1 := (QuotientGroup.eq_one_iff k).2 hk
    have heq : q (moTr hx) = q (moTr hF) := by
      simpa [map_mul, hqk] using congrArg q he
    rw [heq]
    simpa only [map_mul] using congrArg q (moTrComm F g hF hy)
  have aux (a : moT D V)
      (ha : ∀ (f : Module.Dual D V) (x : V) (hx : f x = 0),
        q (moTr hx) * q a = q a * q (moTr hx)) (b : moT D V) :
      q a * q b = q b * q a := by
    let B := (Subgroup.centralizer ({q a} : Set (moT D V ⧸ K))).comap q
    have hB : B = ⊤ := moGen fun f x hx =>
      Subgroup.mem_centralizer_iff.mpr (by simpa using (ha f x hx).symm)
    have hb : b ∈ B := hB.symm ▸ Subgroup.mem_top b
    exact Subgroup.mem_centralizer_iff.mp hb (q a) (Set.mem_singleton _)
  apply aux s _ t
  intro f x hx
  exact aux (moTr hx) (fun g y hy => hgen g f y x hy hx) s

lemma moScalar (D : Type*) [DivisionRing D] (h2 : Nat.card D ≠ 2)
    (h3 : Nat.card D ≠ 3) : ∃ a : D, a ≠ 0 ∧ a * a ≠ 1 := by
  classical
  by_contra! h
  have hh (a : D) : a = 0 ∨ a = 1 ∨ a = -1 := by
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have hz : (a - 1) * (a + 1) = 0 := by
      calc
        _ = a * a - 1 := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr (h a ha)
    rcases mul_eq_zero.mp hz with hb | hb
    · exact Or.inl (sub_eq_zero.mp hb)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hb)
  by_cases hn : (-1 : D) = 1
  · apply h2
    apply Nat.card_eq_two_iff.mpr
    refine ⟨0, 1, zero_ne_one, Set.eq_univ_of_forall fun x => ?_⟩
    simpa [hn] using hh x
  · apply h3
    let f : Fin 3 → D := ![0, 1, -1]
    have hi : Function.Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f, hn, Ne.symm hn]
    have hs : Function.Surjective f := by
      intro a
      rcases hh a with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    simpa using (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm

lemma moCancelTr {G : Type*} [Group G] (q : moT D V →* G)
    (hq : ∀ s t, q s * q t = q t * q s)
    {f : Module.Dual D V} {x y : V} (hx : f x = 0) (hy : f y = 0)
    (s : moT D V)
    (hs : s * moTr hy = moTr (show f (y + x) = 0 by simp [hx, hy]) * s) :
    q (moTr hx) = 1 := by
  have he := congrArg q hs
  rw [← moTrAdd f hy hx, map_mul, map_mul, map_mul, hq s, mul_assoc] at he
  have he' := mul_left_cancel he
  have he'' : 1 * q s = q (moTr hx) * q s := by simpa using he'
  exact (mul_right_cancel he'').symm

lemma moLargeRank {G : Type*} [Group G] (q : moT D V →* G)
    (hq : ∀ s t, q s * q t = q t * q s)
    (hr : 2 < Module.rank D V) (f : Module.Dual D V) {x y : V}
    (hx : f x = 0) (hy : f y = 1) : q (moTr hx) = 1 := by
  obtain ⟨w, hw⟩ := moOutsidePair x y hr
  let z := w - f w • y
  have hzf : f z = 0 := by simp [z, hy]
  have hzl : z ∉ moLine (D := D) x := by
    intro hz
    apply hw
    have hl : moLine (D := D) x ≤ Submodule.span D ({x, y} : Set V) :=
      Submodule.span_mono (by simp)
    have hm := Submodule.add_mem _ (hl hz)
      (Submodule.smul_mem (Submodule.span D ({x, y} : Set V)) (f w)
        (Submodule.subset_span (show y ∈ ({x, y} : Set V) by simp)))
    simpa [z] using hm
  obtain ⟨g, hg, hgz⟩ := moSeparate _ hzl
  have hgx := hg x (Submodule.subset_span (Set.mem_singleton x))
  apply moCancelTr q hq hx hzf (moTr hgx)
  apply Subtype.ext
  ext u
  simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, moTrApply, map_add, map_smul,
    hgz, hx, one_smul, zero_smul, add_zero, smul_add]
  abel

def moSwap (f g : Module.Dual D V) {x y : V} (hf : f x = 0) (hg : g y = 0)
    (a : D) : moT D V :=
  moTr (show f (a • x) = 0 by simp [hf]) *
    moTr (show g ((-a⁻¹) • y) = 0 by simp [hg]) *
    moTr (show f (a • x) = 0 by simp [hf])

lemma moSwapX (f g : Module.Dual D V) {x y : V}
    (hf : f x = 0) (hg : g y = 0) (hfy : f y = 1) (hgx : g x = 1)
    {a : D} (ha : a ≠ 0) :
    (moSwap f g hf hg a : V ≃ₗ[D] V) x = (-a⁻¹) • y := by
  simp [moSwap, moTrApply, hf, hgx, hfy, smul_smul, ha]

lemma moSwapY (f g : Module.Dual D V) {x y : V}
    (hf : f x = 0) (hg : g y = 0) (hfy : f y = 1) (hgx : g x = 1)
    {a : D} (ha : a ≠ 0) :
    (moSwap f g hf hg a : V ≃ₗ[D] V) y = a • x := by
  have hs : (moTr (show g ((-a⁻¹) • y) = 0 by simp [hg]) : V ≃ₗ[D] V)
      (y + a • x) = a • x := by
    simp [moTrApply, hg, hgx, smul_smul, ha]
  simp only [moSwap, Subgroup.coe_mul, LinearEquiv.mul_apply]
  have hstart : (moTr (show f (a • x) = 0 by simp [hf]) : V ≃ₗ[D] V) y =
      y + a • x := by simp [moTrApply, hfy]
  rw [hstart, hs, moTrApply]
  simp [hf]

lemma moSwapF (f g : Module.Dual D V) {x y : V}
    (hf : f x = 0) (hg : g y = 0) (hfy : f y = 1) (hgx : g x = 1)
    {a : D} (ha : a ≠ 0) (w : V) :
    f ((moSwap f g hf hg a : V ≃ₗ[D] V) w) = -(g w * a⁻¹) := by
  simp [moSwap, moTrApply, hf, hfy, hgx]
  rw [add_mul, mul_assoc (f w) a a⁻¹, mul_inv_cancel₀ ha, mul_one]
  abel

lemma moSwapG (f g : Module.Dual D V) {x y : V}
    (hf : f x = 0) (hg : g y = 0) (hfy : f y = 1) (hgx : g x = 1)
    {a : D} (ha : a ≠ 0) (w : V) :
    g ((moSwap f g hf hg a : V ≃ₗ[D] V) w) = f w * a := by
  simp [moSwap, moTrApply, hf, hg, hfy, hgx]
  rw [add_mul (f w), neg_mul, mul_assoc (g w + f w * a) a⁻¹ a,
    inv_mul_cancel₀ ha, mul_one]
  abel

lemma moLargeField {G : Type*} [Group G] (q : moT D V →* G)
    (hq : ∀ s t, q s * q t = q t * q s)
    {a : D} (ha : a ≠ 0) (haa : a * a ≠ 1)
    (f : Module.Dual D V) {x y : V} (hx : f x = 0) (hy : f y = 1) :
    q (moTr hx) = 1 := by
  by_cases hxn : x = 0
  · subst x
    simp [moTrZero]
  let b := a * a - 1
  have hb : b ≠ 0 := sub_ne_zero.mpr haa
  let z := b⁻¹ • x
  have hz : f z = 0 := by simp [z, hx]
  have hzn : z ≠ 0 := smul_ne_zero (inv_ne_zero hb) hxn
  have hzl : z ∉ moLine (D := D) y := by
    intro hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hc0 : c = 0 := by simpa [map_smul, hy, hz] using congrArg f hc
    exact hzn (by simpa [hc0] using hc.symm)
  obtain ⟨g, hg, hgz⟩ := moSeparate _ hzl
  have hgy := hg y (Submodule.subset_span (Set.mem_singleton y))
  let s := moSwap f g hz hgy a * moSwap f g hz hgy (-1)
  have hsZ : (s : V ≃ₗ[D] V) z = a • z := by
    simp only [s, Subgroup.coe_mul, LinearEquiv.mul_apply]
    rw [moSwapX f g hz hgy hy hgz (neg_ne_zero.mpr one_ne_zero)]
    simp only [inv_neg, inv_one, neg_neg, one_smul]
    exact moSwapY f g hz hgy hy hgz ha
  have hsF (w : V) : f ((s : V ≃ₗ[D] V) w) = f w * a⁻¹ := by
    simp only [s, Subgroup.coe_mul, LinearEquiv.mul_apply, moSwapF f g hz hgy hy hgz ha,
      moSwapG f g hz hgy hy hgz (neg_ne_zero.mpr one_ne_zero), mul_neg, mul_one,
      neg_mul, neg_neg]
  have he : z + x = (a * a) • z := by
    have hh : b • z = x := by simp [z, smul_smul, hb]
    calc
      z + x = (1 : D) • z + b • z := by rw [one_smul, hh]
      _ = (a * a) • z := by rw [← add_smul]; congr 1; dsimp [b]; abel
  apply moCancelTr q hq hx hz s
  apply Subtype.ext
  ext w
  simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, moTrApply, map_add, map_smul, hsZ,
    hsF, he, smul_smul, mul_assoc]
  rw [← mul_assoc a⁻¹ a a, inv_mul_cancel₀ ha, one_mul]

lemma moPerfect {G : Type*} [Group G] (q : moT D V →* G)
    (hq : ∀ s t, q s * q t = q t * q s) (hr : 2 ≤ Module.rank D V)
    (he : Module.rank D V = 2 → Nat.card D ≠ 2 ∧ Nat.card D ≠ 3) :
    ∀ (f : Module.Dual D V) (x : V) (hx : f x = 0), q (moTr hx) = 1 := by
  intro f x hx
  by_cases hh : ∃ y, f y = 1
  · obtain ⟨y, hy⟩ := hh
    rcases lt_or_eq_of_le hr with h | h
    · exact moLargeRank q hq h f hx hy
    · obtain ⟨a, ha, haa⟩ := moScalar D (he h.symm).1 (he h.symm).2
      exact moLargeField q hq ha haa f hx hy
  · have hf : ∀ w, f w = 0 := by
      intro w
      by_contra hw
      apply hh
      refine ⟨(f w)⁻¹ • w, ?_⟩
      simp [hw]
    have hw : moTr hx = (1 : moT D V) := by
      apply Subtype.ext
      ext w
      simp [moTrApply, hf]
    rw [hw, map_one]

def moProject : moT D V →* projectiveSpecialLinear D V where
  toFun t := ⟨QuotientGroup.mk' (Subgroup.center (V ≃ₗ[D] V)) t.1, ⟨t.1, t.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' s t := Subtype.ext (map_mul _ s.1 t.1)

lemma moProjectSurj : Function.Surjective (moProject (D := D) (V := V)) := by
  rintro ⟨_, ⟨t, ht, rfl⟩⟩
  exact ⟨⟨t, ht⟩, rfl⟩

lemma moProjectOne (t : moT D V) :
    moProject t = 1 ↔ (t : V ≃ₗ[D] V) ∈ Subgroup.center (V ≃ₗ[D] V) := by
  rw [← QuotientGroup.eq_one_iff (t : V ≃ₗ[D] V)]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    exact h

lemma moProjectNontrivial (hr : 2 ≤ Module.rank D V) :
    Nontrivial (projectiveSpecialLinear D V) := by
  obtain ⟨x, hx⟩ := moOutside (0 : V) hr
  have hx0 : x ≠ 0 := by intro h; subst x; exact hx (Submodule.zero_mem _)
  obtain ⟨y, hy⟩ := moOutside x hr
  have hyx : x ∉ moLine (D := D) y := by
    intro hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    have han : a ≠ 0 := by
      rintro rfl
      exact hx0 (by simpa using ha.symm)
    have he : moLine (D := D) x = moLine (D := D) y := ha ▸ moLineScale han
    exact hy (he.symm ▸ Submodule.subset_span (Set.mem_singleton y))
  obtain ⟨f, hf, hfy⟩ := moSeparate _ hy
  obtain ⟨g, hg, hgx⟩ := moSeparate _ hyx
  have hfx := hf x (Submodule.subset_span (Set.mem_singleton x))
  have hgy := hg y (Submodule.subset_span (Set.mem_singleton y))
  refine ⟨⟨moProject (moTr hfx), 1, ?_⟩⟩
  intro he
  have hh := Subgroup.mem_center_iff.mp ((moProjectOne _).1 he) (moTr hgy : V ≃ₗ[D] V)
  have hc := congrArg (fun e : V ≃ₗ[D] V => e x) hh
  have hh' : x + y = x + y + x := by
    simpa [LinearEquiv.mul_apply, moTrApply, hfx, hgx, map_add, hfy] using hc
  exact hx0 (add_left_cancel (show x + y + x = x + y + 0 by simpa using hh'.symm))

end

theorem OMA.solution : type_of% @OMA.S_mo_432424.main := by
  classical
  intro D V _ _ _ hr he
  apply (isSimpleGroup_iff _).2
  refine ⟨moProjectNontrivial hr, ?_⟩
  intro N hN
  by_cases hn : N = ⊥
  · exact Or.inl hn
  right
  let _ : N.Normal := hN
  let p := moProject (D := D) (V := V)
  let K := N.comap p
  let _ : K.Normal := inferInstanceAs (N.comap p).Normal
  have hm : ∃ n : projectiveSpecialLinear D V, n ∈ N ∧ n ≠ 1 := by
    by_contra! hh
    apply hn
    apply le_antisymm _ bot_le
    intro n hn'
    exact Subgroup.mem_bot.mpr (hh n hn')
  obtain ⟨n, hnm, hn1⟩ := hm
  obtain ⟨t, rfl⟩ := moProjectSurj n
  have ht : t ∈ K := hnm
  have hmove : ∃ x : V, moLine (D := D) ((t : V ≃ₗ[D] V) x) ≠ moLine (D := D) x := by
    by_contra! hx
    exact hn1 ((moProjectOne t).2 (moCentral hr _ hx))
  obtain ⟨x, hx⟩ := hmove
  let q := QuotientGroup.mk' K
  have hab : ∀ s t, q s * q t = q t * q s := moAbelian (moOrbit K inferInstance ht hx)
  have hker : q.ker = ⊤ := moGen (moPerfect q hab hr he)
  apply top_unique
  intro n _
  obtain ⟨s, rfl⟩ := moProjectSurj n
  have hs : s ∈ q.ker := hker.symm ▸ Subgroup.mem_top s
  exact (QuotientGroup.eq_one_iff s).1 hs
