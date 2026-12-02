import OMAStatements.S_mo_294278
import Mathlib

namespace OMA.F4S

abbrev V := Fin 4 → ℤ

def dotZ (u v : V) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def Φ : Finset V :=
  (Fintype.piFinset (fun _ : Fin 4 => ((Finset.range 5).image (fun n : ℕ => (n : ℤ) - 2)))).filter
    (fun v => dotZ v v = 4 ∨ dotZ v v = 8)

def refl (v u : V) : V := u - (2 * dotZ u v / dotZ v v) • v

lemma card_Φ : Φ.card = 48 := by decide +kernel

lemma dvd_Φ : ∀ u ∈ Φ, ∀ v ∈ Φ, dotZ v v ∣ 2 * dotZ u v := by decide +kernel

lemma refl_mem : ∀ u ∈ Φ, ∀ v ∈ Φ, refl v u ∈ Φ := by decide +kernel

lemma refl_norm : ∀ u ∈ Φ, ∀ v ∈ Φ, dotZ (refl v u) (refl v u) = dotZ u u := by decide +kernel

lemma coroot_inj : ∀ u ∈ Φ, ∀ v ∈ Φ, (∀ k, u k * dotZ v v = v k * dotZ u u) → u = v := by
  decide +kernel


lemma refl_refl : ∀ u ∈ Φ, ∀ v ∈ Φ, refl v (refl v u) = u := by decide +kernel

lemma dot_pos : ∀ v ∈ Φ, 0 < dotZ v v := by decide +kernel

abbrev ι := {v // v ∈ Φ}

abbrev E := Fin 4 → ℝ

def rootR (v : V) : E := fun k => (v k : ℝ)

noncomputable def lam (v : V) : Module.Dual ℝ E := ∑ k, (v k : ℝ) • LinearMap.proj k

lemma lam_apply (v : V) (x : E) : lam v x = ∑ k, (v k : ℝ) * x k := by
  simp [lam]

lemma lam_root (u v : V) : lam v (rootR u) = (dotZ u v : ℝ) := by
  simp [lam_apply, rootR, dotZ, Fin.sum_univ_four]; ring

noncomputable def corootR (v : V) : Module.Dual ℝ E := (2 / (dotZ v v : ℝ)) • lam v

lemma dotR_pos {v : V} (h : v ∈ Φ) : (0 : ℝ) < dotZ v v := by exact_mod_cast dot_pos v h

lemma dotZ_comm (u v : V) : dotZ u v = dotZ v u := by
  simp only [dotZ]; ring

lemma coroot_root' (u v : V) (hv : v ∈ Φ) :
    corootR v (rootR u) = 2 * (dotZ u v : ℝ) / dotZ v v := by
  have := dotR_pos hv
  simp only [corootR, LinearMap.smul_apply, lam_root, smul_eq_mul]
  field_simp

lemma coroot_root {u v : V} (hu : u ∈ Φ) (hv : v ∈ Φ) :
    corootR v (rootR u) = ((2 * dotZ u v / dotZ v v : ℤ) : ℝ) := by
  have := dotR_pos hv
  rw [Int.cast_div (dvd_Φ u hu v hv) this.ne', coroot_root' u v hv]
  push_cast; ring

lemma rootR_inj : Function.Injective rootR := fun a b h => by
  ext k; have := congrFun h k; simpa [rootR] using this

lemma corootR_inj {u v : V} (hu : u ∈ Φ) (hv : v ∈ Φ) (h : corootR u = corootR v) : u = v := by
  apply coroot_inj u hu v hv
  intro k
  have h1 := congrArg (fun f => f (Pi.single k 1)) h
  have a := dotR_pos hu
  have b := dotR_pos hv
  simp [corootR, lam_apply, Pi.single_apply] at h1
  field_simp at h1
  exact_mod_cast (by linarith : (u k : ℝ) * dotZ v v = v k * dotZ u u)

lemma rootR_refl (v u : V) (hu : u ∈ Φ) (hv : v ∈ Φ) :
    rootR (refl v u) = rootR u - corootR v (rootR u) • rootR v := by
  ext k
  simp [coroot_root hu hv, refl, rootR]

noncomputable def P : RootPairing ι ℝ E (Module.Dual ℝ E) where
  toLinearMap := Module.Dual.eval ℝ E
  root := ⟨fun v => rootR v.1, fun a b h => Subtype.ext (rootR_inj h)⟩
  coroot := ⟨fun v => corootR v.1, fun a b h => Subtype.ext (corootR_inj a.2 b.2 h)⟩
  root_coroot_two v := by
    have := dotR_pos v.2
    show corootR v.1 (rootR v.1) = 2
    rw [coroot_root' _ _ v.2]
    field_simp
  reflectionPerm v := Function.Involutive.toPerm
    (fun u : ι => (⟨refl v.1 u.1, refl_mem _ u.2 _ v.2⟩ : ι))
    (fun u => Subtype.ext (refl_refl _ u.2 _ v.2))
  reflectionPerm_root v u := by
    show rootR u.1 - corootR v.1 (rootR u.1) • rootR v.1 = rootR (refl v.1 u.1)
    exact (rootR_refl v.1 u.1 u.2 v.2).symm
  reflectionPerm_coroot i j := by
    show corootR j.1 - corootR j.1 (rootR i.1) • corootR i.1 = corootR (refl i.1 j.1)
    have hi := dotR_pos i.2
    have hj := dotR_pos j.2
    have hn : (dotZ (refl i.1 j.1) (refl i.1 j.1) : ℝ) = dotZ j.1 j.1 := by
      exact_mod_cast refl_norm j.1 j.2 i.1 i.2
    have ht : (((2 * dotZ j.1 i.1 / dotZ i.1 i.1 : ℤ)) : ℝ) = 2 * dotZ j.1 i.1 / dotZ i.1 i.1 := by
      rw [← coroot_root j.2 i.2, coroot_root' _ _ i.2]
    have hl : ∀ x, lam (refl i.1 j.1) x = lam j.1 x - ((2 * dotZ j.1 i.1 / dotZ i.1 i.1 : ℤ) : ℝ) * lam i.1 x := by
      intro x
      simp only [lam_apply, refl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, corootR, hl, hn,
      coroot_root' _ _ i.2, dotZ_comm i.1 j.1, ht]
    field_simp
    rw [lam_root, dotZ_comm i.1 j.1]
    ring


instance : P.IsCrystallographic where
  exists_value i j := ⟨2 * dotZ i.1 j.1 / dotZ j.1 j.1, by
    show ((_ : ℤ) : ℝ) = corootR j.1 (rootR i.1)
    rw [coroot_root i.2 j.2]⟩

lemma minor : ∀ u ∈ Φ, ∀ v ∈ Φ, u ≠ v → u ≠ -v →
    ∃ a b : Fin 4, u a * v b - u b * v a ≠ 0 := by decide +kernel

instance : P.IsReduced where
  eq_or_eq_neg i j h := by
    by_contra hne
    push Not at hne
    apply h
    have hi : i.1 ≠ j.1 := fun e => hne.1 (by
      have : i = j := Subtype.ext e
      subst this; rfl)
    have hj : i.1 ≠ -j.1 := fun e => hne.2 (by
      show rootR i.1 = -rootR j.1
      rw [e]; ext k; simp [rootR])
    obtain ⟨a, b, hab⟩ := minor i.1 i.2 j.1 j.2 hi hj
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ha : s * (i.1 a : ℝ) + t * j.1 a = 0 := by
      have := congrFun hst a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact this
    have hb : s * (i.1 b : ℝ) + t * j.1 b = 0 := by
      have := congrFun hst b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact this
    have hab' : (i.1 a : ℝ) * j.1 b - i.1 b * j.1 a ≠ 0 := by exact_mod_cast hab
    have h1 : s * ((i.1 a : ℝ) * j.1 b - i.1 b * j.1 a) = 0 := by
      linear_combination (j.1 b : ℝ) * ha - (j.1 a : ℝ) * hb
    have h2 : t * ((i.1 a : ℝ) * j.1 b - i.1 b * j.1 a) = 0 := by
      linear_combination (i.1 a : ℝ) * hb - (i.1 b : ℝ) * ha
    exact ⟨(mul_eq_zero.1 h1).resolve_right hab', (mul_eq_zero.1 h2).resolve_right hab'⟩

def sv : Fin 4 → V := ![![0, 2, -2, 0], ![0, 0, 2, -2], ![0, 0, 0, 2], ![1, -1, -1, -1]]

lemma sv_mem : ∀ i, sv i ∈ Φ := by decide +kernel

def g : Fin 4 → ι := fun i => ⟨sv i, sv_mem i⟩

lemma g_inj : Function.Injective g := by
  intro a b h
  have : sv a = sv b := congrArg Subtype.val h
  revert a b; decide +kernel


def cf (v : V) : Fin 4 → ℤ :=
  let c4 := v 0
  let c1 := (v 1 + c4) / 2
  let c2 := (v 2 + 2 * c1 + c4) / 2
  let c3 := (v 3 + 2 * c2 + c4) / 2
  ![c1, c2, c3, c4]

def df (v : V) (i : Fin 4) : ℤ := cf v i * dotZ (sv i) (sv i) / dotZ v v

lemma cf_spec : ∀ v ∈ Φ, (∀ k, v k = cf v 0 * sv 0 k + cf v 1 * sv 1 k + cf v 2 * sv 2 k + cf v 3 * sv 3 k) ∧
    ((∀ i, 0 ≤ cf v i) ∨ (∀ i, cf v i ≤ 0)) := by decide +kernel

lemma df_spec : ∀ v ∈ Φ, (∀ i, df v i * dotZ v v = cf v i * dotZ (sv i) (sv i)) ∧
    ((∀ i, 0 ≤ df v i) ∨ (∀ i, df v i ≤ 0)) := by decide +kernel


lemma mem_closure_aux {A : Type*} [AddCommGroup A] {S : Set A} {x : A} {w : Fin 4 → A}
    (hw : ∀ i, w i ∈ S) {c : Fin 4 → ℤ} (hx : x = ∑ i, c i • w i) (hc : ∀ i, 0 ≤ c i) :
    x ∈ AddSubmonoid.closure S := by
  rw [hx]
  refine AddSubmonoid.sum_mem _ fun i _ => ?_
  have : c i • w i = (c i).toNat • w i := by
    rw [← natCast_zsmul, Int.toNat_of_nonneg (hc i)]
  rw [this]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (hw i)) _

lemma mem_closure_or_neg {A : Type*} [AddCommGroup A] {S : Set A} {x : A} {w : Fin 4 → A}
    (hw : ∀ i, w i ∈ S) {c : Fin 4 → ℤ} (hx : x = ∑ i, c i • w i)
    (hc : (∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0)) :
    x ∈ AddSubmonoid.closure S ∨ -x ∈ AddSubmonoid.closure S := by
  rcases hc with hc | hc
  · exact Or.inl (mem_closure_aux hw hx hc)
  · refine Or.inr (mem_closure_aux (c := fun i => - c i) hw ?_ (fun i => by simpa using hc i))
    rw [hx, ← Finset.sum_neg_distrib]
    simp

lemma P_root (v : ι) : P.root v = rootR v.1 := rfl

lemma P_coroot (v : ι) : P.coroot v = corootR v.1 := rfl

lemma coroot_expand {v : V} (hv : v ∈ Φ) : corootR v = ∑ i, df v i • corootR (sv i) := by
  obtain ⟨h1, -⟩ := cf_spec v hv
  obtain ⟨h3, -⟩ := df_spec v hv
  have hv' := dotR_pos hv
  have e : ∀ i, (df v i : ℝ) * (2 / dotZ (sv i) (sv i)) = cf v i * 2 / dotZ v v := by
    intro i
    have := dotR_pos (sv_mem i)
    have h : (df v i : ℝ) * dotZ v v = cf v i * dotZ (sv i) (sv i) := by exact_mod_cast h3 i
    field_simp
    linarith
  have hk : ∀ k, (v k : ℝ) = cf v 0 * sv 0 k + cf v 1 * sv 1 k + cf v 2 * sv 2 k + cf v 3 * sv 3 k := by
    intro k; exact_mod_cast h1 k
  refine LinearMap.ext fun x => ?_
  rw [Fin.sum_univ_four]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zsmul_eq_mul, corootR, lam_apply,
    Fin.sum_univ_four]
  linear_combination (2 / (dotZ v v : ℝ)) * (x 0 * hk 0 + x 1 * hk 1 + x 2 * hk 2 + x 3 * hk 3)
    - ((sv 0 0 : ℝ) * x 0 + (sv 0 1 : ℝ) * x 1 + (sv 0 2 : ℝ) * x 2 + (sv 0 3 : ℝ) * x 3) * e 0
    - ((sv 1 0 : ℝ) * x 0 + (sv 1 1 : ℝ) * x 1 + (sv 1 2 : ℝ) * x 2 + (sv 1 3 : ℝ) * x 3) * e 1
    - ((sv 2 0 : ℝ) * x 0 + (sv 2 1 : ℝ) * x 1 + (sv 2 2 : ℝ) * x 2 + (sv 2 3 : ℝ) * x 3) * e 2
    - ((sv 3 0 : ℝ) * x 0 + (sv 3 1 : ℝ) * x 1 + (sv 3 2 : ℝ) * x 2 + (sv 3 3 : ℝ) * x 3) * e 3

noncomputable def b : P.Base where
  support := Finset.univ.image g
  linearIndepOn_root := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, linearIndepOn_range_iff g_inj,
      Fintype.linearIndependent_iff]
    intro c hc i
    have h := fun k => congrFun hc k
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [Fin.sum_univ_four, P_root, g, sv, rootR] at h0 h1 h2 h3
    fin_cases i <;> simp <;> linarith
  linearIndepOn_coroot := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, linearIndepOn_range_iff g_inj,
      Fintype.linearIndependent_iff]
    intro c hc i
    have h := fun k => LinearMap.congr_fun hc (Pi.single k 1)
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [Fin.sum_univ_four, P_coroot, g, sv, corootR, lam_apply, dotZ, Pi.single_apply] at h0 h1 h2 h3
    replace h0 : c 3 = 0 := by
      rcases h0 with h | h
      · exact h
      · norm_num at h
    fin_cases i <;> simp <;> linarith
  root_mem_or_neg_mem v := by
    obtain ⟨h1, h2⟩ := cf_spec v.1 v.2
    refine mem_closure_or_neg (S := P.root '' ↑(Finset.univ.image g)) (w := fun i => rootR (sv i))
      (c := cf v.1) ?_ ?_ h2
    · intro i
      exact ⟨g i, by simp, rfl⟩
    · ext k
      have := h1 k
      simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply]
      simp only [rootR, zsmul_eq_mul]
      show (v.1 k : ℝ) = _
      exact_mod_cast this
  coroot_mem_or_neg_mem v := by
    obtain ⟨-, h2⟩ := df_spec v.1 v.2
    refine mem_closure_or_neg (S := P.coroot '' ↑(Finset.univ.image g)) (w := fun i => corootR (sv i))
      (c := df v.1) ?_ (coroot_expand v.2) h2
    intro i
    exact ⟨g i, by simp, rfl⟩

lemma P_coroot' (i : ι) (x : E) : P.coroot' i x = corootR i.1 x := rfl

lemma u_eq : (![0, 2, 2, 0] : E) = P.root (g 0) + (2 : ℤ) • P.root (g 1) + (2 : ℤ) • P.root (g 2) := by
  ext k
  fin_cases k <;> simp [P_root, g, sv, rootR] <;> norm_num

lemma pair_vals :
    corootR (sv 0) (![0, 2, 2, 0] : E) = 0 ∧ corootR (sv 1) (![0, 2, 2, 0] : E) = 1 ∧
    corootR (sv 2) (![0, 2, 2, 0] : E) = 0 ∧ corootR (sv 3) (![0, 2, 2, 0] : E) = -2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [corootR, lam_apply, dotZ, sv, Fin.sum_univ_four] <;> norm_num

end OMA.F4S

open OMA.F4S in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294278.main) := by
  intro h
  have hI : ({g 0, g 1, g 2} : Finset ι) ⊆ b.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  have hj : g 1 ∈ ({g 0, g 1, g 2} : Finset ι) := by simp
  have hspan : (![0, 2, 2, 0] : E) ∈ Submodule.span ℝ
      ((fun i => P.root i) '' (({g 0, g 1, g 2} : Finset ι) : Set ι)) := by
    rw [u_eq]
    have m : ∀ i ∈ ({g 0, g 1, g 2} : Finset ι), P.root i ∈ Submodule.span ℝ
        ((fun i => P.root i) '' (({g 0, g 1, g 2} : Finset ι) : Set ι)) :=
      fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ (m _ (by simp)) ?_) ?_
    · exact Submodule.smul_of_tower_mem _ _ (m _ (by simp))
    · exact Submodule.smul_of_tower_mem _ _ (m _ (by simp))
  obtain ⟨v0, v1, v2, v3⟩ := pair_vals
  have n01 : g 0 ≠ g 1 := g_inj.ne (by decide)
  have n21 : g 2 ≠ g 1 := g_inj.ne (by decide)
  have hval : ∀ i ∈ ({g 0, g 1, g 2} : Finset ι),
      P.coroot' i (![0, 2, 2, 0] : E) = if i = g 1 then (1 : ℝ) else 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [if_neg n01, P_coroot']; exact v0
    · rw [if_pos rfl, P_coroot']; exact v1
    · rw [if_neg n21, P_coroot']; exact v2
  have key := h ι E (Module.Dual ℝ E) P b ({g 0, g 1, g 2} : Finset ι) (g 1) (![0, 2, 2, 0] : E)
    hI hj hspan hval (g 3) (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
  rw [P_coroot'] at key
  have := v3
  change corootR (g 3).1 _ = _ at this
  rw [this] at key
  norm_num at key
