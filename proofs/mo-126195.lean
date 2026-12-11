import OMAStatements.S_mo_126195

namespace OMA.SCLHelpers

open Filter Topology
open OMA.S_mo_126195 (cl)

variable {G : Type*} [Group G]

private def HasLength (g : G) (k : ℕ) : Prop :=
  ∃ a b : Fin k → G, (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = g

private theorem hasLength_mul {g h : G} {m n : ℕ}
    (hg : HasLength g m) (hh : HasLength h n) : HasLength (g * h) (m + n) := by
  obtain ⟨a, b, hab⟩ := hg
  obtain ⟨c, d, hcd⟩ := hh
  refine ⟨Fin.append a c, Fin.append b d, ?_⟩
  have he : (fun i => Fin.append a c i * Fin.append b d i *
        (Fin.append a c i)⁻¹ * (Fin.append b d i)⁻¹) =
      Fin.append (fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹)
        (fun i => c i * d i * (c i)⁻¹ * (d i)⁻¹) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [he, List.ofFn_fin_append, List.prod_append, hab, hcd]

private theorem hasLength_inv {g : G} {k : ℕ} (h : HasLength g k) :
    HasLength g⁻¹ k := by
  obtain ⟨a, b, rfl⟩ := h
  let l := List.ofFn (fun i => (a i, b i))
  have hl : l.reverse.length = k := by simp [l]
  let f (i : Fin k) := l.reverse.get (i.cast hl.symm)
  have hf : List.ofFn f = l.reverse := by
    apply List.ext_get
    · simp [hl]
    · intro n h₁ h₂
      simp [f]
  let c (p : G × G) := p.1 * p.2 * p.1⁻¹ * p.2⁻¹
  let d (p : G × G) := p.2 * p.1 * p.2⁻¹ * p.1⁻¹
  refine ⟨fun i => (f i).2, fun i => (f i).1, ?_⟩
  change (List.ofFn fun i => d (f i)).prod = (List.ofFn fun i => c (a i, b i)).prod⁻¹
  rw [List.ofFn_comp' f d, List.ofFn_comp' (fun i => (a i, b i)) c, hf]
  change (l.reverse.map d).prod = (l.map c).prod⁻¹
  rw [List.prod_inv_reverse, List.map_map, List.map_reverse]
  have hd : d = (fun x : G => x⁻¹) ∘ c := by
    funext p
    dsimp [c, d]
    group
  rw [hd]

private theorem commutator_hasLength {g : G} (h : g ∈ commutator G) :
    ∃ k, HasLength g k := by
  rw [commutator_eq_closure] at h
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    exact ⟨1, fun _ => a, fun _ => b, by simp [commutatorElement_def]⟩
  | one =>
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m+n, hasLength_mul hm hn⟩
  | inv x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, hasLength_inv hn⟩

private theorem hasLength_cl {g : G} (h : g ∈ commutator G) : HasLength g (cl g) :=
  Nat.sInf_mem (commutator_hasLength h)

private theorem cl_le {g : G} {k : ℕ} (h : HasLength g k) : cl g ≤ k :=
  Nat.sInf_le h

private theorem cl_limit (g : G) (hg : g ∈ commutator G) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => (cl (g ^ n) : ℝ) / n) atTop (𝓝 L) := by
  have ha : Subadditive (fun n : ℕ => (cl (g ^ n) : ℝ)) := by
    intro m n
    dsimp only
    rw [pow_add]
    norm_cast
    exact cl_le (hasLength_mul (hasLength_cl ((commutator G).pow_mem hg m))
      (hasLength_cl ((commutator G).pow_mem hg n)))
  exact ⟨ha.lim, ha.tendsto_lim ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩⟩

private theorem cl_limit_bound (g : G) (hg : g ∈ commutator G)
    (h : ∀ n k : ℕ, HasLength (g ^ n) k → n ≤ 2 * k) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => (cl (g ^ n) : ℝ) / n) atTop (𝓝 L) ∧ (1 / 2 : ℝ) ≤ L := by
  obtain ⟨L, hL⟩ := cl_limit g hg
  refine ⟨L, hL, ge_of_tendsto hL ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hh := h n _ (hasLength_cl ((commutator G).pow_mem hg n))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ hn').2
  have hh' : (n : ℝ) ≤ 2 * (cl (g ^ n) : ℝ) := by exact_mod_cast hh
  linarith


noncomputable section

private def interp (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  f ⌊x⌋ + Int.fract x * (f (⌊x⌋ + 1) - f ⌊x⌋)

private theorem interp_int (f : ℤ → ℝ) (n : ℤ) : interp f n = f n := by
  simp [interp, Int.fract]

private theorem interp_segment (f : ℤ → ℝ) (x : ℝ) (n : ℤ)
    (hl : (n : ℝ) ≤ x) (hu : x < (n : ℝ) + 1) :
    interp f x = f n + (x - n) * (f (n + 1) - f n) := by
  have hn : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hl, by simpa using hu⟩
  simp [interp, Int.fract, hn]

private theorem interp_strict {f : ℤ → ℝ} (hf : StrictMono f) : StrictMono (interp f) := by
  intro x y hxy
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  have hy := Int.floor_le y
  have hy' := Int.lt_floor_add_one y
  rw [interp_segment f x _ hx hx', interp_segment f y _ hy hy']
  have hfx := hf (show ⌊x⌋ < ⌊x⌋ + 1 by omega)
  have hfy := hf (show ⌊y⌋ < ⌊y⌋ + 1 by omega)
  have hle : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy.le
  rcases hle.eq_or_lt with he | he
  · rw [he] at hfx hx hx' ⊢
    linarith only [mul_lt_mul_of_pos_right (sub_lt_sub_right hxy (⌊y⌋ : ℝ)) (sub_pos.mpr hfy)]
  · have hb := hf.monotone (show ⌊x⌋ + 1 ≤ ⌊y⌋ by omega)
    have h₁ := mul_lt_mul_of_pos_right (show x - (⌊x⌋ : ℝ) < 1 by linarith) (sub_pos.mpr hfx)
    have h₂ := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hfy.le)
    linarith

private theorem interp_surj {f : ℤ → ℝ} (hf : StrictMono f)
    (hb : ∀ i, |f i - (i : ℝ)| ≤ 1) : Function.Surjective (interp f) := by
  intro y
  let m := ⌊y⌋
  have hm : (m : ℝ) ≤ y := Int.floor_le y
  have hm' : y < (m : ℝ) + 1 := Int.lt_floor_add_one y
  have hlo : f (m - 1) ≤ y := by
    have := (abs_le.mp (hb (m - 1))).2
    push_cast at this
    linarith
  have hhi : y < f (m + 2) := by
    have := (abs_le.mp (hb (m + 2))).1
    push_cast at this
    linarith
  obtain ⟨i, hi, hi'⟩ : ∃ i : ℤ, f i ≤ y ∧ y < f (i + 1) := by
    by_cases h : y < f m
    · exact ⟨m - 1, hlo, by simpa using h⟩
    by_cases h' : y < f (m + 1)
    · exact ⟨m, le_of_not_gt h, h'⟩
    · exact ⟨m + 1, le_of_not_gt h', by convert hhi using 2; omega⟩
  have hd : 0 < f (i + 1) - f i := sub_pos.mpr (hf (by omega))
  let t := (y - f i) / (f (i + 1) - f i)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi) hd.le
  have ht' : t < 1 := (div_lt_one hd).2 (by linarith)
  refine ⟨i + t, ?_⟩
  rw [interp_segment f _ i (by linarith) (by linarith)]
  have he : t * (f (i + 1) - f i) = y - f i := div_mul_cancel₀ _ hd.ne'
  linarith

private theorem interp_period {f : ℤ → ℝ} {p : ℤ}
    (hp : ∀ i, f (i + p) = f i + p) (x : ℝ) :
    interp f (x + p) = interp f x + p := by
  simp only [interp, Int.floor_add_intCast, Int.fract_add_intCast]
  rw [show ⌊x⌋ + p + 1 = (⌊x⌋ + 1) + p by omega, hp, hp]
  ring


private def circleLift (f : ℤ → ℝ) (p : ℤ) (hp : 0 < p)
    (hf : StrictMono f) (hper : ∀ i, f (i + p) = f i + p) : CircleDeg1Lift where
  toOrderHom := ⟨fun x => interp f (x * p) / p, fun x y h => by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    exact div_le_div_of_nonneg_right
      ((interp_strict hf).monotone (mul_le_mul_of_nonneg_right h hp'.le)) hp'.le⟩
  map_add_one' x := by
    change interp f ((x + 1) * (p : ℝ)) / p = interp f (x * p) / p + 1
    rw [add_mul, one_mul, interp_period hper, add_div, div_self (by exact_mod_cast hp.ne')]

private def liftUnits (f : ℤ → ℝ) (p : ℤ) (hp : 0 < p)
    (hf : StrictMono f) (hb : ∀ i, |f i - (i : ℝ)| ≤ 1)
    (hper : ∀ i, f (i + p) = f i + p) : CircleDeg1Liftˣ := by
  let F := circleLift f p hp hf hper
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : StrictMono F := by
    intro x y hxy
    exact div_lt_div_of_pos_right
      (interp_strict hf (mul_lt_mul_of_pos_right hxy hp')) hp'
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨x, hx⟩ := interp_surj hf hb (y * p)
    refine ⟨x / p, ?_⟩
    change interp f (x / p * p) / p = y
    rw [div_mul_cancel₀ _ hp'.ne', hx, mul_div_cancel_right₀ _ hp'.ne']
  let E := Equiv.ofBijective F ⟨hs.injective, hsurj⟩
  let G : CircleDeg1Lift := {
    toOrderHom := ⟨E.symm, fun x y h => by
      apply hs.le_iff_le.mp
      simpa only [show F = (E : ℝ → ℝ) from rfl, Equiv.apply_symm_apply] using h⟩
    map_add_one' := fun x => by
      apply hs.injective
      change E (E.symm (x + 1)) = F (E.symm x + 1)
      rw [Equiv.apply_symm_apply, F.map_add_one]
      change x + 1 = E (E.symm x) + 1
      rw [Equiv.apply_symm_apply] }
  refine ⟨F, G, ?_, ?_⟩
  · ext x
    exact E.apply_symm_apply x
  · ext x
    exact E.symm_apply_apply x

private theorem liftUnits_int (f : ℤ → ℝ) (p : ℤ) (hp : 0 < p)
    (hf : StrictMono f) (hb : ∀ i, |f i - (i : ℝ)| ≤ 1)
    (hper : ∀ i, f (i + p) = f i + p) (i : ℤ) :
    liftUnits f p hp hf hb hper ((i : ℝ) / p) = f i / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  change interp f ((i : ℝ) / p * p) / p = f i / p
  rw [div_mul_cancel₀ _ hp'.ne', interp_int]


private def knot (r : ℤ → ℤ) (i : ℤ) : ℝ :=
  (i : ℝ) + if r i = 1 then 1 else if r (i - 1) = -1 then -1
    else ((r (i - 1) : ℝ) + r i) / 3

private theorem knot_strict {r : ℤ → ℤ}
    (hr : ∀ i, r i = -1 ∨ r i = 0 ∨ r i = 1)
    (hadj : ∀ i, r i * r (i + 1) ≠ -1) : StrictMono (knot r) := by
  apply strictMono_int_of_lt_succ
  intro i
  have h₁ := hadj (i - 1)
  have h₂ := hadj i
  have he : i - 1 + 1 = i := by omega
  have he' : i + 1 - 1 = i := by omega
  rw [he] at h₁
  rw [knot, knot, he', Int.cast_add, Int.cast_one]
  rcases hr (i - 1) with ha | ha | ha <;>
    rcases hr i with hb | hb | hb <;>
    rcases hr (i + 1) with hc | hc | hc <;>
    norm_num [ha, hb] at h₁ <;>
    norm_num [hb, hc] at h₂ <;>
    norm_num [ha, hb, hc] <;> linarith

private theorem knot_dist {r : ℤ → ℤ}
    (hr : ∀ i, r i = -1 ∨ r i = 0 ∨ r i = 1) (i : ℤ) :
    |knot r i - (i : ℝ)| ≤ 1 := by
  rw [knot, add_sub_cancel_left]
  rcases hr (i - 1) with ha | ha | ha <;>
    rcases hr i with hb | hb | hb <;>
    norm_num [ha, hb, abs_le]

private theorem knot_period {r : ℤ → ℤ} {p : ℤ} (h : ∀ i, r (i + p) = r i) (i : ℤ) :
    knot r (i + p) = knot r i + p := by
  rw [knot, knot, show i + p - 1 = i - 1 + p by omega, h, h]
  push_cast
  ring

private theorem knot_pos {r : ℤ → ℤ} {i : ℤ} (h : r i = 1) :
    knot r i = (i : ℝ) + 1 := by simp [knot, h]

private theorem knot_neg {r : ℤ → ℤ} {i : ℤ} (h : r i = -1)
    (hadj : ∀ j, r j * r (j + 1) ≠ -1) : knot r (i + 1) = i := by
  have hn : r (i + 1) ≠ 1 := by
    intro he
    simpa [he, h] using hadj i
  simp [knot, hn, h]

private theorem shift (F : CircleDeg1Liftˣ) (x : ℝ) (i : ℤ) :
    F (x + i) = F x + i := (F : CircleDeg1Lift).map_add_int x i

private theorem unit_mono (F : CircleDeg1Liftˣ) : Monotone F :=
  (F : CircleDeg1Lift).monotone

private theorem comm_bound (F G : CircleDeg1Liftˣ) (x : ℝ) :
    (F * G * F⁻¹ * G⁻¹) x ≤ x + 2 := by
  let m := ⌊F x - x⌋
  let n := ⌊G x - x⌋
  have hm := Int.floor_le (F x - x)
  have hn := Int.floor_le (G x - x)
  have hm' := Int.lt_floor_add_one (F x - x)
  have hn' := Int.lt_floor_add_one (G x - x)
  change (m : ℝ) ≤ F x - x at hm
  change (n : ℝ) ≤ G x - x at hn
  change F x - x < (m : ℝ) + 1 at hm'
  change G x - x < (n : ℝ) + 1 at hn'
  change F (G (F⁻¹ (G⁻¹ x))) ≤ x + 2
  have h₁ : G⁻¹ x ≤ x + ((-n : ℤ) : ℝ) := by
    have hh := unit_mono G⁻¹ (show x ≤ G x + ((-n : ℤ) : ℝ) by push_cast; linarith)
    rwa [shift, CircleDeg1Lift.units_inv_apply_apply] at hh
  have h₂ : F⁻¹ (G⁻¹ x) ≤ x + ((-n - m : ℤ) : ℝ) := by
    have hz : F⁻¹ x ≤ x + ((-m : ℤ) : ℝ) := by
      have hh := unit_mono F⁻¹ (show x ≤ F x + ((-m : ℤ) : ℝ) by push_cast; linarith)
      rwa [shift, CircleDeg1Lift.units_inv_apply_apply] at hh
    have hh := unit_mono F⁻¹ h₁
    rw [shift] at hh
    push_cast at hh hz ⊢
    linarith
  have h₃ : G (F⁻¹ (G⁻¹ x)) ≤ x + ((1 - m : ℤ) : ℝ) := by
    have hh := unit_mono G h₂
    rw [shift] at hh
    push_cast at hh ⊢
    linarith
  have hh := unit_mono F h₃
  rw [shift] at hh
  push_cast at hh
  linarith


variable {α : Type*}

private def letter (w : List (α × Bool)) (hw : w ≠ []) (i : ℤ) : α × Bool :=
  w[(i % (w.length : ℤ)).toNat]'(by
    have hp : (0 : ℤ) < w.length := by exact_mod_cast List.length_pos_iff.mpr hw
    have hl := Int.emod_nonneg i (ne_of_gt hp)
    have hu := Int.emod_lt_of_pos i hp
    omega)

private theorem letter_period (w : List (α × Bool)) (hw : w ≠ []) (i : ℤ) :
    letter w hw (i + w.length) = letter w hw i := by
  simp [letter]

private theorem letter_at (w : List (α × Bool)) (hw : w ≠ []) (j : ℕ) (hj : j < w.length) :
    letter w hw j = w[j] := by
  have he : (j : ℤ) % (w.length : ℤ) = j :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)
  simp [letter, he]

private theorem letter_adj (w : List (α × Bool)) (hw : w ≠ [])
    (hr : FreeGroup.IsCyclicallyReduced w) (i : ℤ)
    (h : (letter w hw i).1 = (letter w hw (i + 1)).1) :
    (letter w hw i).2 = (letter w hw (i + 1)).2 := by
  let p : ℤ := w.length
  have hp : 0 < p := by dsimp [p]; exact_mod_cast List.length_pos_iff.mpr hw
  let j := i % p
  have hj : 0 ≤ j := Int.emod_nonneg _ hp.ne'
  have hj' : j < p := Int.emod_lt_of_pos _ hp
  have hnext : (i + 1) % p = (j + 1) % p := by
    dsimp [j]
    calc
      (i + 1) % p = (i % p + 1 % p) % p := Int.add_emod _ _ _
      _ = (i % p + 1) % p := by
        simpa only [Int.emod_emod] using (Int.add_emod (i % p) 1 p).symm
  by_cases hn : j + 1 < p
  · rw [Int.emod_eq_of_lt (by omega) hn] at hnext
    have hidx : (j + 1).toNat = j.toNat + 1 := by omega
    have hrel := List.isChain_iff_getElem.mp hr.1 j.toNat (by dsimp [p] at *; omega)
    simp only [letter, show i % (w.length : ℤ) = j from rfl, show (i + 1) % (w.length : ℤ) = j + 1 from hnext, hidx] at h ⊢
    exact hrel h
  · have he : j + 1 = p := by omega
    rw [he, Int.emod_self] at hnext
    have hidx : j.toNat = w.length - 1 := by dsimp [p] at *; omega
    simp only [letter, show i % (w.length : ℤ) = j from rfl,
      show (i + 1) % (w.length : ℤ) = 0 from hnext, hidx, Int.toNat_zero] at h ⊢
    rw [← List.getLast_eq_getElem hw, ← List.head_eq_getElem_zero hw] at h ⊢
    exact hr.2 _ (by simp [List.getLast?_eq_some_getLast hw])
      _ (by simp [List.head?_eq_some_head hw]) h

private def signAt [DecidableEq α] (w : List (α × Bool)) (hw : w ≠ []) (a : α) (i : ℤ) : ℤ :=
  if (letter w hw i).1 = a then if (letter w hw i).2 then 1 else -1 else 0

private theorem signAt_cases [DecidableEq α] (w : List (α × Bool)) (hw : w ≠ []) (a : α) (i : ℤ) :
    signAt w hw a i = -1 ∨ signAt w hw a i = 0 ∨ signAt w hw a i = 1 := by
  unfold signAt
  split
  · split <;> simp
  · simp

private theorem signAt_adj [DecidableEq α] (w : List (α × Bool)) (hw : w ≠ [])
    (hr : FreeGroup.IsCyclicallyReduced w) (a : α) (i : ℤ) :
    signAt w hw a i * signAt w hw a (i + 1) ≠ -1 := by
  classical
  by_cases h : (letter w hw i).1 = a
  · by_cases h' : (letter w hw (i + 1)).1 = a
    · have he := letter_adj w hw hr i (h.trans h'.symm)
      simp only [signAt, h, h', he, if_true]
      split <;> norm_num
    · simp [signAt, h']
  · simp [signAt, h]

private def genLift [DecidableEq α] (w : List (α × Bool)) (hw : w ≠ [])
    (hr : FreeGroup.IsCyclicallyReduced w) (a : α) : CircleDeg1Liftˣ :=
  liftUnits (knot (signAt w hw a)) w.length
    (by exact_mod_cast List.length_pos_iff.mpr hw)
    (knot_strict (signAt_cases w hw a) (signAt_adj w hw hr a))
    (knot_dist (signAt_cases w hw a))
    (knot_period (by intro i; simp [signAt, letter_period]))

private theorem genLift_at [DecidableEq α] (w : List (α × Bool)) (hw : w ≠ [])
    (hr : FreeGroup.IsCyclicallyReduced w) (a : α) (i : ℤ) :
    genLift w hw hr a ((i : ℝ) / w.length) = knot (signAt w hw a) i / w.length := by
  unfold genLift
  have he := liftUnits_int (knot (signAt w hw a)) (w.length : ℤ)
    (by exact_mod_cast List.length_pos_iff.mpr hw)
    (knot_strict (signAt_cases w hw a) (signAt_adj w hw hr a))
    (knot_dist (signAt_cases w hw a))
    (knot_period (by intro j; simp [signAt, letter_period])) i
  exact_mod_cast he

private theorem genLift_step [DecidableEq α] (w : List (α × Bool)) (hw : w ≠ [])
    (hr : FreeGroup.IsCyclicallyReduced w) (i : ℤ) :
    (if (letter w hw i).2 then genLift w hw hr (letter w hw i).1
      else (genLift w hw hr (letter w hw i).1)⁻¹)
        ((i : ℝ) / w.length) = (i + 1 : ℝ) / w.length := by
  cases h : (letter w hw i).2
  · simp only [Bool.false_eq_true, if_false]
    have he : genLift w hw hr (letter w hw i).1
        ((i + 1 : ℝ) / w.length) = (i : ℝ) / w.length := by
      conv_lhs => rw [← Int.cast_one, ← Int.cast_add]
      rw [genLift_at, knot_neg (by simp [signAt, h]) (signAt_adj w hw hr _)]
    rw [← he, CircleDeg1Lift.units_inv_apply_apply]
  · simp only [if_true]
    rw [genLift_at, knot_pos (by simp [signAt, h])]


private def wordLift [DecidableEq α] (w : List (α × Bool)) (hw : w ≠ [])
    (hr : FreeGroup.IsCyclicallyReduced w) : FreeGroup α →* CircleDeg1Liftˣ :=
  FreeGroup.lift (fun a => (genLift w hw hr a)⁻¹)

private theorem wordLift_walk [DecidableEq α] (w : List (α × Bool)) (hw : w ≠ [])
    (hr : FreeGroup.IsCyclicallyReduced w) (v : List (α × Bool)) (i : ℤ)
    (hv : ∀ (j : ℕ) (hj : j < v.length), letter w hw (i + j) = v[j]) :
    ((wordLift w hw hr (FreeGroup.mk v))⁻¹ : CircleDeg1Liftˣ)
      ((i : ℝ) / w.length) = ((i : ℝ) + v.length) / w.length := by
  induction v generalizing i with
  | nil => simp [wordLift, FreeGroup.lift_mk]
  | cons a v ih =>
    have hh : letter w hw i = a := by
      have hh := hv 0 (by simp)
      change letter w hw (i + (↑(0 : ℕ) : ℤ)) = a at hh
      simpa using hh
    have ht (j : ℕ) (hj : j < v.length) : letter w hw (i + 1 + j) = v[j] := by
      have hh := hv (j + 1) (by simp; omega)
      change letter w hw (i + (↑(j + 1 : ℕ) : ℤ)) = v[j] at hh
      simpa only [Nat.cast_add, Nat.cast_one,
        show i + ((j : ℤ) + 1) = i + 1 + j by omega] using hh
    have he := genLift_step w hw hr i
    rw [hh] at he
    have hc : wordLift w hw hr (FreeGroup.mk (a :: v)) =
        (if a.2 then (genLift w hw hr a.1)⁻¹ else genLift w hw hr a.1) *
          wordLift w hw hr (FreeGroup.mk v) := by
      cases ha : a.2 <;> simp [wordLift, FreeGroup.lift_mk, ha]
    rw [hc, mul_inv_rev]
    change (wordLift w hw hr (FreeGroup.mk v))⁻¹
        ((if a.2 then (genLift w hw hr a.1)⁻¹ else genLift w hw hr a.1)⁻¹
          ((i : ℝ) / w.length)) = _
    have hi : (if a.2 then (genLift w hw hr a.1)⁻¹ else genLift w hw hr a.1)⁻¹ =
        (if a.2 then genLift w hw hr a.1 else (genLift w hw hr a.1)⁻¹) := by
      cases a.2 <;> simp
    rw [hi, he]
    push_cast [List.length_cons] at ⊢
    convert ih (i + 1) ht using 1 <;> push_cast <;> ring

private theorem wordLift_atZero [DecidableEq α] (w : List (α × Bool)) (hw : w ≠ [])
    (hr : FreeGroup.IsCyclicallyReduced w) :
    ((wordLift w hw hr (FreeGroup.mk w))⁻¹ : CircleDeg1Liftˣ) 0 = 1 := by
  have he := wordLift_walk w hw hr w 0 (by intro j hj; simpa using letter_at w hw j hj)
  have hn : (w.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.mpr hw).ne'
  simpa [hn] using he

private theorem powers_atZero (F : CircleDeg1Liftˣ) (hF : F 0 = 1) (n : ℕ) :
    (F ^ n) 0 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change F ((F ^ n) 0) = _
    rw [ih]
    simpa [hF, add_comm] using shift F 0 (n : ℤ)

private theorem prod_bound (l : List CircleDeg1Liftˣ)
    (hl : ∀ F ∈ l, ∀ x : ℝ, F x ≤ x + 2) (x : ℝ) :
    l.prod x ≤ x + 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := hl a (by simp) (l.prod x)
    have h₂ := ih (fun F hF => hl F (by simp [hF]))
    change a (l.prod x) ≤ _
    simp only [List.length_cons, Nat.cast_succ]
    linarith


private theorem hasLength_map {H : Type*} [Group H] (f : G →* H) {g : G} {k : ℕ}
    (h : HasLength g k) : HasLength (f g) k := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨fun i => f (a i), fun i => f (b i), ?_⟩
  rw [map_list_prod, List.map_ofFn]
  simp [Function.comp_def]

private theorem length_bounds_lift {F : CircleDeg1Liftˣ} {k : ℕ}
    (h : HasLength F k) (x : ℝ) : F x ≤ x + 2 * k := by
  obtain ⟨a, b, rfl⟩ := h
  have he := prod_bound (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹)
    (by
      intro A hA
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
      exact comm_bound (a i) (b i)) x
  simpa only [List.length_ofFn] using he

private theorem cyclic_bound (w : List (α × Bool)) (hw : w ≠ [])
    (hr : FreeGroup.IsCyclicallyReduced w) (n k : ℕ)
    (h : HasLength (FreeGroup.mk w ^ n) k) : n ≤ 2 * k := by
  classical
  let f := wordLift w hw hr
  have hh := length_bounds_lift (hasLength_map f (hasLength_inv h)) 0
  rw [map_inv, map_pow, ← inv_pow, powers_atZero _ (wordLift_atZero w hw hr)] at hh
  have hh' : (n : ℝ) ≤ 2 * k := by simpa using hh
  exact_mod_cast hh'

private theorem free_bound (g : FreeGroup α) (hg : g ≠ 1) (n k : ℕ)
    (h : HasLength (g ^ n) k) : n ≤ 2 * k := by
  classical
  let w := FreeGroup.reduceCyclically g.toWord
  let c := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord)
  have hc : c * FreeGroup.mk w * c⁻¹ = g := by
    dsimp [c, w]
    rw [FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, FreeGroup.mk_toWord]
  have hw : w ≠ [] := by
    intro he
    apply hg
    rw [← hc, he]
    change c * 1 * c⁻¹ = 1
    simp
  have hr : FreeGroup.IsCyclicallyReduced w :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  let f := (MulAut.conj c⁻¹).toMonoidHom
  have hf : f g = FreeGroup.mk w := by
    rw [← hc]
    simp [f, mul_assoc]
  have hh := hasLength_map f h
  rw [map_pow, hf] at hh
  exact cyclic_bound w hw hr n k hh

theorem main_proof (α : Type) (g : FreeGroup α)
    (hg : g ∈ commutator (FreeGroup α)) (hne : g ≠ 1) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => (cl (g ^ n) : ℝ) / n) atTop (𝓝 L) ∧ (1 / 2 : ℝ) ≤ L :=
  cl_limit_bound g hg (free_bound g hne)

end
end OMA.SCLHelpers

theorem OMA.solution : type_of% @OMA.S_mo_126195.main :=
  OMA.SCLHelpers.main_proof
