import OMAStatements.S_mo_405217
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_405217

noncomputable def sh : Equiv.Perm (ℤ × ℤ) where
  toFun x := (x.1 + 1, x.2)
  invFun x := (x.1 - 1, x.2)
  left_inv x := by simp
  right_inv x := by simp

noncomputable def tw : Equiv.Perm (ℤ × ℤ) where
  toFun x := (x.1, if x.1 = 0 then x.2 + 1 else x.2)
  invFun x := (x.1, if x.1 = 0 then x.2 - 1 else x.2)
  left_inv x := by ext <;> dsimp <;> split_ifs <;> simp
  right_inv x := by ext <;> dsimp <;> split_ifs <;> simp

noncomputable def psi : FreeGroup (Fin 2) →* Equiv.Perm (ℤ × ℤ) :=
  FreeGroup.lift (fun i => if i = 0 then sh else tw)

lemma psi_far (g : FreeGroup (Fin 2)) : ∃ N : ℕ, ∀ n m : ℤ, (N : ℤ) < n →
    psi g (n, m) = (n + Multiplicative.toAdd (freeGroupProj g), m) := by
  have key : ∀ i : Fin 2, ∀ n m : ℤ, (1 : ℤ) < n →
      psi (FreeGroup.of i) (n, m) = (n + Multiplicative.toAdd (freeGroupProj (FreeGroup.of i)), m) ∧
      psi (FreeGroup.of i)⁻¹ (n, m) = (n + Multiplicative.toAdd (freeGroupProj (FreeGroup.of i)⁻¹), m) := by
    intro i n m h
    have h0 : n ≠ 0 := by omega
    rw [map_inv, map_inv, Equiv.Perm.inv_def]
    fin_cases i
    · simp [psi, freeGroupProj, sh, sub_eq_add_neg]
    · simp [psi, freeGroupProj, tw, h0]
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp⟩
  | of i => exact ⟨1, fun n m h => (key i n m (by exact_mod_cast h)).1⟩
  | inv_of i _ => exact ⟨1, fun n m h => (key i n m (by exact_mod_cast h)).2⟩
  | mul x y hx hy =>
    obtain ⟨A, hA⟩ := hx
    obtain ⟨B, hB⟩ := hy
    refine ⟨A + B + (Multiplicative.toAdd (freeGroupProj y)).natAbs, fun n m h => ?_⟩
    rw [Nat.cast_add, Nat.cast_add] at h
    rw [map_mul, Equiv.Perm.mul_apply, hB n m (by omega), hA _ m (by omega), map_mul, toAdd_mul]
    ext <;> dsimp
    ring

lemma sh_pow (k : ℕ) (n m : ℤ) : (sh ^ k) (n, m) = (n + k, m) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [sh]; ring

lemma part3 : Function.Surjective freeGroupProj ∧ ¬ Group.FG freeGroupProj.ker := by
  constructor
  · intro z
    refine ⟨FreeGroup.of 0 ^ (Multiplicative.toAdd z), ?_⟩
    rw [map_zpow]
    simp [freeGroupProj, ← ofAdd_zsmul]
  · intro h
    rw [Group.fg_iff_subgroup_fg] at h
    obtain ⟨S, hS⟩ := h
    choose N hN using psi_far
    have hall : ∀ g ∈ freeGroupProj.ker, ∀ m : ℤ,
        psi g (((S.sup N + 1 : ℕ) : ℤ), m) = (((S.sup N + 1 : ℕ) : ℤ), m) := by
      intro g hg
      rw [← hS] at hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        intro m
        have h1 : N x ≤ S.sup N := Finset.le_sup hx
        have h2 : x ∈ freeGroupProj.ker := hS ▸ Subgroup.subset_closure hx
        rw [hN x _ m (by push_cast; omega), MonoidHom.mem_ker.1 h2]
        simp
      | one => simp
      | mul x y _ _ hx hy => intro m; rw [map_mul, Equiv.Perm.mul_apply, hy, hx]
      | inv x _ hx => intro m; rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx]
    have := hall (FreeGroup.of 0 ^ (S.sup N + 1) * FreeGroup.of 1 * (FreeGroup.of 0 ^ (S.sup N + 1))⁻¹)
      (by rw [MonoidHom.mem_ker]; simp [freeGroupProj]) 0
    have e0 : psi (FreeGroup.of 0) = sh := by simp [psi]
    have e1 : psi (FreeGroup.of 1) = tw := by simp [psi]
    have e2 : (sh ^ (S.sup N + 1))⁻¹ (((S.sup N + 1 : ℕ) : ℤ), 0) = (0, 0) := by
      rw [Equiv.Perm.inv_eq_iff_eq, sh_pow]; simp
    rw [map_mul, map_mul, map_inv, map_pow, e0, e1, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e2] at this
    have e3 : tw (0, 0) = (0, 1) := by simp [tw]
    rw [e3, sh_pow] at this
    simp at this

lemma part2 (G E : Type) [Group G] [Group E]
        (i : G →* E) (p : E →* Multiplicative ℤ)
      (hi : Function.Injective i) (hp : Function.Surjective p) (hk : p.ker = i.range) :
      (∃ (α : Multiplicative ℤ →* MulAut G)
         (e : E ≃* SemidirectProduct G (Multiplicative ℤ) α),
        (∀ g : G, e (i g) = SemidirectProduct.inl g) ∧
        (∀ x : E, (e x).right = p x)) ∧
      (∀ t₁ t₂ : E, p t₁ = Multiplicative.ofAdd 1 → p t₂ = Multiplicative.ofAdd 1 →
        ∃ h : G, ∀ g : G, t₂ * i g * t₂⁻¹ = i h * (t₁ * i g * t₁⁻¹) * (i h)⁻¹) ∧
      (Group.FG G → Group.FG E) := by
  have hpi : ∀ g, p (i g) = 1 := fun g => by
    rw [← MonoidHom.mem_ker, hk]; exact ⟨g, rfl⟩
  have hex : ∀ x, p x = 1 → ∃ g, i g = x := fun x hx => by
    rw [← MonoidHom.mem_ker, hk] at hx; exact hx
  obtain ⟨t, ht⟩ := hp (Multiplicative.ofAdd 1)
  have hs : ∀ n : Multiplicative ℤ, p (zpowersHom E t n) = n := by
    intro n
    rw [zpowersHom_apply, map_zpow, ht, ← ofAdd_zsmul]; simp
  refine ⟨?_, ?_, ?_⟩
  · let j : G ≃* p.ker := (MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hk.symm)
    have hj : ∀ g, (j g : E) = i g := fun g => rfl
    let α : Multiplicative ℤ →* MulAut G :=
      (MulAut.congr j.symm).toMonoidHom.comp (MulAut.conjNormal.comp (zpowersHom E t))
    have hα : ∀ n g, i (α n g) = zpowersHom E t n * i g * (zpowersHom E t n)⁻¹ := by
      intro n g
      rw [← hj, ← hj]
      have : j (α n g) = MulAut.conjNormal (zpowersHom E t n) (j g) := by
        simp [α, MulAut.congr]
      rw [this, MulAut.conjNormal_apply]
    let f : SemidirectProduct G (Multiplicative ℤ) α →* E :=
      SemidirectProduct.lift i (zpowersHom E t) (by
        intro n; ext g; exact hα n g)
    have hf : ∀ x, f x = i x.left * zpowersHom E t x.right := fun x => rfl
    have hpf : ∀ x, p (f x) = x.right := by
      intro x; rw [hf, map_mul, hpi, hs, one_mul]
    have hb : Function.Bijective f := by
      constructor
      · intro x y hxy
        have h1 : x.right = y.right := by rw [← hpf, ← hpf, hxy]
        rw [hf, hf, h1] at hxy
        exact SemidirectProduct.ext (hi (mul_right_cancel hxy)) h1
      · intro x
        obtain ⟨g, hg⟩ := hex (x * (zpowersHom E t (p x))⁻¹) (by rw [map_mul, map_inv, hs]; simp)
        exact ⟨⟨g, p x⟩, by rw [hf]; dsimp only; rw [hg]; simp⟩
    refine ⟨α, (MulEquiv.ofBijective f hb).symm, fun g => ?_, fun x => ?_⟩
    · rw [MulEquiv.symm_apply_eq]
      simp [f]
    · obtain ⟨y, rfl⟩ := hb.2 x
      rw [hpf]
      congr 1
      exact (MulEquiv.ofBijective f hb).symm_apply_apply y
  · intro t₁ t₂ h₁ h₂
    obtain ⟨h, hh⟩ := hex (t₂ * t₁⁻¹) (by rw [map_mul, map_inv, h₁, h₂]; simp)
    exact ⟨h, fun g => by rw [hh]; group⟩
  · rintro ⟨S, hS⟩
    classical
    refine ⟨insert t (S.image i), ?_⟩
    rw [eq_top_iff]
    intro x _
    have h1 : i.range ≤ Subgroup.closure ((insert t (S.image i) : Finset E) : Set E) := by
      rw [MonoidHom.range_eq_map, ← hS, MonoidHom.map_closure]
      apply Subgroup.closure_mono
      intro y hy
      simpa using Or.inr hy
    have h2 : t ∈ Subgroup.closure ((insert t (S.image i) : Finset E) : Set E) :=
      Subgroup.subset_closure (by simp)
    obtain ⟨g, hg⟩ := hex (x * (zpowersHom E t (p x))⁻¹) (by rw [map_mul, map_inv, hs]; simp)
    have h3 : x = i g * zpowersHom E t (p x) := by rw [hg]; simp
    rw [h3]
    exact mul_mem (h1 ⟨g, rfl⟩) (by rw [zpowersHom_apply]; exact zpow_mem h2 _)

section
variable (F : Type) [TopologicalSpace F] (φ : F ≃ₜ F)

def mk (p : F × ℝ) : MappingTorus F φ := Quotient.mk (mappingTorusSetoid F φ) p

lemma mk_cont : Continuous (mk F φ) := continuous_quotient_mk'

lemma mk_eq (p q : F × ℝ) : mk F φ p = mk F φ q ↔
    ∃ n : ℤ, q.1 = (φ.toEquiv ^ n) p.1 ∧ q.2 = p.2 + (n : ℝ) :=
  Quotient.eq (r := mappingTorusSetoid F φ)

lemma zpow_cont (n : ℤ) : Continuous (φ.toEquiv ^ n : Equiv.Perm F) := by
  have h : ∀ k : ℕ, Continuous (φ.toEquiv ^ k : Equiv.Perm F) := by
    intro k
    rw [Equiv.Perm.coe_pow]
    exact φ.continuous.iterate k
  cases n with
  | ofNat k => simpa using h k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    exact φ.symm.continuous.iterate _

lemma mk_open : IsOpenMap (mk F φ) := by
  intro W hW
  have : IsOpen (mk F φ ⁻¹' (mk F φ '' W)) := by
    have e : mk F φ ⁻¹' (mk F φ '' W) =
        ⋃ n : ℤ, (fun p : F × ℝ => ((φ.toEquiv ^ n : Equiv.Perm F) p.1, p.2 + (n : ℝ))) ⁻¹' W := by
      ext p
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨q, hq, h⟩
        obtain ⟨n, h1, h2⟩ := (mk_eq F φ p q).1 h.symm
        exact ⟨n, by rw [← h1, ← h2]; exact hq⟩
      · rintro ⟨n, hn⟩
        exact ⟨_, hn, ((mk_eq F φ _ _).2 ⟨n, rfl, rfl⟩).symm⟩
    rw [e]
    exact isOpen_iUnion fun n => hW.preimage
      (((zpow_cont F φ n).comp continuous_fst).prodMk (continuous_snd.add continuous_const))
  exact this

lemma proj_cont : Continuous (mappingTorusProj F φ) :=
  Continuous.quotient_lift ((AddCircle.continuous_mk' 1).comp continuous_snd) _

lemma proj_mk (x : F) (t : ℝ) : mappingTorusProj F φ (mk F φ (x, t)) = (t : AddCircle (1 : ℝ)) := rfl

def loc (a : ℝ) (p : F × Set.Ioo a (a + 1)) : MappingTorus F φ := mk F φ (p.1, p.2.1)

lemma loc_emb (a : ℝ) : Topology.IsOpenEmbedding (loc F φ a) := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (mk_cont F φ).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · rintro ⟨x, t, h1, h2⟩ ⟨y, s, h3, h4⟩ h
    obtain ⟨n, h5, h6⟩ := (mk_eq F φ _ _).1 h
    dsimp at h5 h6
    have h7 : (n : ℝ) < 1 := by linarith
    have h8 : (-1 : ℝ) < n := by linarith
    have h9 : n < 1 := by exact_mod_cast h7
    have h10 : -1 < n := by exact_mod_cast h8
    obtain rfl : n = 0 := by omega
    simp at h5 h6
    subst h5 h6
    rfl
  · exact (mk_open F φ).comp (IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtype_val)

lemma triv (a : ℝ) : ∃ e : {q : MappingTorus F φ // mappingTorusProj F φ q ∈
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).target} ≃ₜ
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).target × F,
      ∀ q, (e q).1.1 = mappingTorusProj F φ q.1 := by
  let c := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  have hr : Set.range (loc F φ a) = {q | mappingTorusProj F φ q ∈ c.target} := by
    ext q
    constructor
    · rintro ⟨⟨x, t⟩, rfl⟩
      exact c.map_source t.2
    · intro hq
      obtain ⟨⟨x, t⟩, rfl⟩ := Quotient.exists_rep q
      have h1 := c.map_target hq
      have h2 := c.right_inv hq
      set s := c.symm (mappingTorusProj F φ (mk F φ (x, t))) with hsdef
      have h3 : (s : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := h2
      rw [eq_comm, QuotientAddGroup.eq] at h3
      obtain ⟨n, hn⟩ := h3
      refine ⟨⟨(φ.toEquiv ^ n) x, ⟨s, h1⟩⟩, ?_⟩
      refine ((mk_eq F φ _ _).2 ⟨n, rfl, ?_⟩).symm
      simp at hn
      dsimp
      linarith
  let e1 := (loc_emb F φ a).isEmbedding.toHomeomorph
  let e2 : Set.range (loc F φ a) ≃ₜ {q : MappingTorus F φ // mappingTorusProj F φ q ∈ c.target} :=
    Homeomorph.setCongr hr
  let e3 : Set.Ioo a (a + 1) ≃ₜ c.target := c.toHomeomorphSourceTarget
  let E := (Homeomorph.prodComm _ _).trans ((e1.trans e2))
  refine ⟨E.symm.trans (e3.prodCongr (Homeomorph.refl F)), fun q => ?_⟩
  obtain ⟨⟨t, x⟩, rfl⟩ := E.surjective q
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

lemma part1 [Nonempty F] :
      Continuous (mappingTorusProj F φ) ∧
      Function.Surjective (mappingTorusProj F φ) ∧
      (∀ z : AddCircle (1 : ℝ),
        ∃ (U : Set (AddCircle (1 : ℝ))), IsOpen U ∧ z ∈ U ∧
          ∃ e : {q : MappingTorus F φ // mappingTorusProj F φ q ∈ U} ≃ₜ U × F,
            ∀ q, (e q).1.1 = mappingTorusProj F φ q.1) ∧
      (∀ z : AddCircle (1 : ℝ),
        Nonempty ({q : MappingTorus F φ // mappingTorusProj F φ q = z} ≃ₜ F)) := by
  have H : ∀ z : AddCircle (1 : ℝ),
        ∃ (U : Set (AddCircle (1 : ℝ))), IsOpen U ∧ z ∈ U ∧
          ∃ e : {q : MappingTorus F φ // mappingTorusProj F φ q ∈ U} ≃ₜ U × F,
            ∀ q, (e q).1.1 = mappingTorusProj F φ q.1 := by
    intro z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨(AddCircle.openPartialHomeomorphCoe (1 : ℝ) (t - 1/2)).target,
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (t - 1/2)).open_target, ?_, triv F φ _⟩
    refine (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (t - 1/2)).map_source (x := t) ?_
    change t ∈ Set.Ioo _ _
    constructor <;> linarith
  refine ⟨proj_cont F φ, ?_, H, ?_⟩
  · intro z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨mk F φ (Classical.arbitrary F, t), rfl⟩
  · intro z
    obtain ⟨U, -, hz, e, he⟩ := H z
    have hU : ∀ q : {q : MappingTorus F φ // mappingTorusProj F φ q = z},
        mappingTorusProj F φ q.1 ∈ U := fun q => by rw [q.2]; exact hz
    refine ⟨{ toFun := fun q => (e ⟨q.1, hU q⟩).2
              invFun := fun x => ⟨(e.symm (⟨z, hz⟩, x)).1, by rw [← he, e.apply_symm_apply]⟩
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }⟩
    · intro q
      apply Subtype.ext
      have : ((⟨z, hz⟩ : U), (e ⟨q.1, hU q⟩).2) = e ⟨q.1, hU q⟩ :=
        Prod.ext (Subtype.ext (by rw [he]; exact q.2.symm)) rfl
      dsimp only
      rw [this, e.symm_apply_apply]
    · intro x
      simp
    · exact continuous_snd.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
    · exact (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _
end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_405217.main := by
  exact ⟨fun F _ _ φ => OMA_Helpers.part1 F φ,
    fun G E _ _ i p h1 h2 h3 => OMA_Helpers.part2 G E i p h1 h2 h3, OMA_Helpers.part3⟩
