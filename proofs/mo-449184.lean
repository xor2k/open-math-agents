import OMAStatements.S_mo_449184

namespace OMA.P_mo_449184

open Matrix hiding J
open Module
open OMA.S_mo_449184

noncomputable section

variable {K : Type*} [Field K]

private abbrev Mat (K : Type*) := Matrix (Fin 4) (Fin 4) K
private abbrev Vec (K : Type*) := Fin 4 → K

private def coord (s : Finset (Fin 4)) : Submodule K (Vec K) :=
  Pi.spanSubset K (s : Set (Fin 4))

private abbrev e (i : Fin 4) : Vec K := Pi.single i 1

private theorem mem_coord {s : Finset (Fin 4)} {x : Vec K} :
    x ∈ coord s ↔ ∀ i ∉ s, x i = 0 :=
  Pi.mem_spanSubset_iff

private theorem coord_mono {s t : Finset (Fin 4)} (hst : s ⊆ t) :
    (coord s : Submodule K (Vec K)) ≤ coord t := by
  intro x hx
  exact mem_coord.mpr fun i hi => mem_coord.mp hx i fun his => hi (hst his)

private theorem coord_inf (s t : Finset (Fin 4)) :
    (coord s ⊓ coord t : Submodule K (Vec K)) = coord (s ∩ t) := by
  ext x
  change (x ∈ coord s ∧ x ∈ coord t) ↔ x ∈ coord (s ∩ t)
  simp only [mem_coord, Finset.mem_inter]
  constructor
  · intro ⟨hs, ht⟩ i hi
    by_cases h : i ∈ s
    · exact ht i fun h' => hi ⟨h, h'⟩
    · exact hs i h
  · intro h
    exact ⟨fun i hi => h i fun hh => hi hh.1, fun i hi => h i fun hh => hi hh.2⟩

private theorem coord_dim (s : Finset (Fin 4)) :
    finrank K (coord s : Submodule K (Vec K)) = s.card := by
  rw [coord, Pi.spanSubset]
  have hset : Pi.basisFun K (Fin 4) '' (s : Set (Fin 4)) =
      Set.range (Pi.basisFun K (Fin 4) ∘ (Subtype.val : s → Fin 4)) := by
    ext x
    exact ⟨fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩, fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩⟩
  rw [hset, finrank_span_eq_card
    ((Pi.basisFun K (Fin 4)).linearIndependent.comp _ Subtype.val_injective)]
  exact Fintype.card_coe s

private theorem toLin_col (g : Mat K) (j : Fin 4) :
    g.toLin' (e j) = g.col j := by
  simp

private theorem coord_map_le (s : Finset (Fin 4)) (g : Mat K) (U : Submodule K (Vec K))
    (h : ∀ j ∈ s, g.col j ∈ U) : (coord s).map g.toLin' ≤ U := by
  rw [coord, Pi.spanSubset, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  change g.toLin' (Pi.basisFun K (Fin 4) j) ∈ U
  simpa only [Pi.basisFun_apply, toLin_col] using h j hj

private def initial (n : ℕ) : Finset (Fin 4) := Finset.univ.filter fun k => k.val < n

private def permInitial (σ : Equiv.Perm (Fin 4)) (n : ℕ) : Finset (Fin 4) :=
  (initial n).image σ

private abbrev std (n : ℕ) : Submodule K (Vec K) := coord (initial n)

private abbrev flag (g : Mat K) (n : ℕ) : Submodule K (Vec K) :=
  (std n).map g.toLin'

private abbrev permFlag (σ : Equiv.Perm (Fin 4)) (n : ℕ) : Submodule K (Vec K) :=
  coord (permInitial σ n)

@[simp] private theorem mem_initial (k : Fin 4) (n : ℕ) :
    k ∈ initial n ↔ k.val < n := by simp [initial]

@[simp] private theorem mem_permInitial (σ : Equiv.Perm (Fin 4)) (k : Fin 4) (n : ℕ) :
    k ∈ permInitial σ n ↔ (σ.symm k).val < n := by
  rw [permInitial, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro hk
    exact ⟨σ.symm k, (mem_initial _ _).mpr hk, σ.apply_symm_apply k⟩

private theorem mem_std {x : Vec K} {n : ℕ} :
    x ∈ std n ↔ ∀ i : Fin 4, n ≤ i.val → x i = 0 := by
  simp only [std, mem_coord, mem_initial, not_lt]

private theorem std_mono {n m : ℕ} (hnm : n ≤ m) :
    (std n : Submodule K (Vec K)) ≤ std m :=
  coord_mono fun _ hj => (mem_initial _ _).2 (lt_of_lt_of_le ((mem_initial _ _).1 hj) hnm)

private theorem flag_mono (g : Mat K) {n m : ℕ} (hnm : n ≤ m) :
    flag g n ≤ flag g m :=
  Submodule.map_mono (std_mono hnm)

private theorem std_eq_Vplus (i : Fin 4) : (std i.val : Submodule K (Vec K)) = Vplus i := by
  change coord (initial i.val) = Vplus i
  rw [coord, Pi.spanSubset, Vplus]
  have he : ⇑(Pi.basisFun K (Fin 4)) = fun j => (Pi.single j 1 : Vec K) :=
    funext (Pi.basisFun_apply K (Fin 4))
  have hs : (initial i.val : Set (Fin 4)) = {j | j < i} := by
    ext j
    exact mem_initial j i.val
  rw [he, hs]

private theorem flag_eq_Vflag (g : Mat K) (i : Fin 4) :
    flag g i.val = Vflag g i := by
  rw [Vflag, ← std_eq_Vplus]

private theorem std_top : (std 4 : Submodule K (Vec K)) = ⊤ := by
  ext x
  simp [mem_std, show ∀ i : Fin 4, ¬ 4 ≤ i.val from fun i => Nat.not_le.mpr i.isLt]

private theorem permFlag_top (σ : Equiv.Perm (Fin 4)) :
    (permFlag σ 4 : Submodule K (Vec K)) = ⊤ := by
  ext x
  simp [permFlag, mem_coord, mem_permInitial]

private theorem J_sq : (J : Mat K) * J = -1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_449184.J, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem symp_inv_left {g : Mat K} (hg : IsSymp g) :
    (-J * g.transpose * J) * g = 1 := by
  unfold IsSymp at hg
  calc
    _ = -J * (g.transpose * J * g) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hg, neg_mul, J_sq, neg_neg]

private theorem symp_inv_right {g : Mat K} (hg : IsSymp g) :
    g * (-J * g.transpose * J) = 1 :=
  mul_eq_one_comm.mp (symp_inv_left hg)

private theorem gram_mul {g : Mat K} (hg : IsSymp g) (a : Mat K) :
    (g * a).transpose * J * (g * a) = a.transpose * J * a := by
  calc
    _ = a.transpose * (g.transpose * J * g) * a := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [show g.transpose * J * g = J from hg]

private theorem symp_mul {g h : Mat K} (hg : IsSymp g) (hh : IsSymp h) : IsSymp (g * h) :=
  (gram_mul hg h).trans hh

private theorem symp_inv {g : Mat K} (hg : IsSymp g) : IsSymp (-J * g.transpose * J) := by
  let a := -J * g.transpose * J
  have ha : g * a = 1 := symp_inv_right hg
  change a.transpose * J * a = J
  rw [← gram_mul hg, ha, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private theorem symp_injective {g : Mat K} (hg : IsSymp g) : Function.Injective g.toLin' := by
  have h := congrArg (fun m : Mat K => m.toLin') (symp_inv_left hg)
  rw [Matrix.toLin'_mul, Matrix.toLin'_one] at h
  intro x y hxy
  have hx := LinearMap.congr_fun h x
  have hy := LinearMap.congr_fun h y
  exact hx.symm.trans ((congrArg ((-J * g.transpose * J : Mat K).toLin') hxy).trans hy)

private theorem symp_surjective {g : Mat K} (hg : IsSymp g) : Function.Surjective g.toLin' := by
  have h := congrArg (fun m : Mat K => m.toLin') (symp_inv_right hg)
  rw [Matrix.toLin'_mul, Matrix.toLin'_one] at h
  exact fun x => ⟨(-J * g.transpose * J : Mat K).toLin' x, LinearMap.congr_fun h x⟩

private theorem symp_dim {g : Mat K} (hg : IsSymp g) (U : Submodule K (Vec K)) :
    finrank K (U.map g.toLin') = finrank K U :=
  (LinearEquiv.ofBijective g.toLin' ⟨symp_injective hg, symp_surjective hg⟩).finrank_map_eq U

private theorem flag_top {g : Mat K} (hg : IsSymp g) : flag g 4 = ⊤ := by
  rw [show flag g 4 = (std 4).map g.toLin' from rfl, std_top,
    Submodule.map_top, LinearMap.range_eq_top.mpr (symp_surjective hg)]

private theorem flag_mul (g h : Mat K) (n : ℕ) :
    flag (g * h) n = (flag h n).map g.toLin' := by
  simp only [flag, Matrix.toLin'_mul, Submodule.map_comp]

private theorem upper_flag {g : Mat K} (hg : InBplus g) (n : ℕ) : flag g n = std n := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply coord_map_le
    intro j hj
    exact mem_std.mpr fun i hi => hg.2 i j (show j.val < i.val from
      lt_of_lt_of_le ((mem_initial _ _).mp hj) hi)
  · exact symp_dim hg.1 _

private theorem col_weyl {σ : Equiv.Perm (Fin 4)} {w : Mat K} (hw : IsWeylLift σ w)
    (j : Fin 4) : w.col j = w (σ j) j • e (σ j) := by
  funext i
  by_cases hi : i = σ j
  · subst i
    simp
  · have hz : w i j = 0 := not_ne_iff.mp fun hn => hi ((hw.2 i j).mp hn)
    simp [Matrix.col_apply, hz, Pi.single_eq_of_ne hi]

private theorem weyl_flag {σ : Equiv.Perm (Fin 4)} {w : Mat K} (hw : IsWeylLift σ w)
    (n : ℕ) : flag w n = permFlag σ n := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply coord_map_le
    intro j hj
    rw [col_weyl hw]
    apply Submodule.smul_mem
    apply mem_coord.mpr
    intro i hi
    apply Pi.single_eq_of_ne
    rintro rfl
    exact hi (Finset.mem_image_of_mem σ hj)
  · rw [symp_dim hw.1 (std n), coord_dim, coord_dim,
      permInitial, Finset.card_image_of_injective _ σ.injective]

private theorem flagPos_iff {σ : Equiv.Perm (Fin 4)} {h : Mat K} :
    FlagPos σ h ↔ ∀ i j : Fin 4, finrank K ↥(std (K := K) i.val ⊓ flag h j.val) =
      finrank K ↥(std (K := K) i.val ⊓ permFlag σ j.val) := by
  have hd (i j : Fin 4) : finrank K ↥(std (K := K) i.val ⊓ permFlag σ j.val) =
      (initial i.val ∩ permInitial σ j.val).card := by
    rw [coord_inf, coord_dim]
  constructor <;> intro H i j
  · rw [hd, std_eq_Vplus, flag_eq_Vflag]
    exact H i j
  · change finrank K ↥(Vplus i ⊓ Vflag h j) = (initial i.val ∩ permInitial σ j.val).card
    rw [← hd, ← std_eq_Vplus, ← flag_eq_Vflag]
    exact H i j

private theorem flagPos_extended {σ : Equiv.Perm (Fin 4)} {w h : Mat K}
    (hw : IsWeylLift σ w) (hh : IsSymp h) (hp : FlagPos σ h)
    {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) :
    finrank K ↥(std (K := K) i ⊓ flag h j) = finrank K ↥(std (K := K) i ⊓ permFlag σ j) := by
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact flagPos_iff.mp hp ⟨i, hi⟩ ⟨j, hj⟩
    · rw [std_top, top_inf_eq, top_inf_eq, ← weyl_flag hw,
        symp_dim hh (std j), symp_dim hw.1 (std j)]
  · rw [flag_top hh, permFlag_top, inf_top_eq]

private theorem adapted_vec {σ : Equiv.Perm (Fin 4)} {w h : Mat K}
    (hw : IsWeylLift σ w) (hh : IsSymp h) (hp : FlagPos σ h) (i : Fin 4) :
    ∃ x : Vec K, x ∈ std (i.val + 1) ∧ x ∈ flag h ((σ.symm i).val + 1) ∧ x i ≠ 0 := by
  let j := (σ.symm i).val + 1
  let U := std i.val ⊓ flag h j
  let V := std (i.val + 1) ⊓ flag h j
  have hUV : U < V := by
    apply Submodule.lt_of_le_of_finrank_lt_finrank (inf_le_inf_right _ (std_mono (by omega)))
    change finrank K ↥(std (K := K) i.val ⊓ flag h j) <
      finrank K ↥(std (K := K) (i.val + 1) ⊓ flag h j)
    rw [flagPos_extended hw hh hp (Nat.le_of_lt i.isLt) (by dsimp [j]; omega),
      flagPos_extended hw hh hp i.isLt (by dsimp [j]; omega), coord_inf, coord_inf, coord_dim, coord_dim]
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_inter, mem_initial] at hk ⊢
      exact ⟨by omega, hk.2⟩
    · intro h
      have hi := h (show i ∈ initial (i.val + 1) ∩ permInitial σ j by simp [j])
      simp at hi
  obtain ⟨x, hxV, hxU⟩ := SetLike.exists_of_lt hUV
  refine ⟨x, hxV.1, hxV.2, fun hz => hxU ⟨mem_std.mpr ?_, hxV.2⟩⟩
  intro k hk
  by_cases he : k = i
  · simpa [he] using hz
  · have hne : k.val ≠ i.val := fun h => he (Fin.ext h)
    exact mem_std.mp hxV.1 k (by omega)


private def pairing (x y : Vec K) : K :=
  x 0 * y 3 + x 1 * y 2 - x 2 * y 1 - x 3 * y 0

private theorem pairing_dot (x y : Vec K) : pairing x y = x ⬝ᵥ (J *ᵥ y) := by
  simp [pairing, dotProduct, Matrix.mulVec, OMA.S_mo_449184.J, Fin.sum_univ_succ]
  ring

private theorem gram_entry (g : Mat K) (i j : Fin 4) :
    (g.transpose * J * g : Mat K) i j = pairing (g.col i) (g.col j) := by
  rw [Matrix.mul_mul_apply, pairing_dot]
  rfl

private theorem pairing_std_basis (i j : Fin 4) :
    pairing (e i : Vec K) (e j) = (J : Mat K) i j := by
  have he (k : Fin 4) : (1 : Mat K).col k = e k := by
    funext a
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  simpa only [he, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using
    (gram_entry (1 : Mat K) i j).symm

private theorem pairing_symp {g : Mat K} (hg : IsSymp g) (x y : Vec K) :
    pairing (g.toLin' x) (g.toLin' y) = pairing x y := by
  unfold IsSymp at hg
  rw [pairing_dot, pairing_dot, Matrix.toLin'_apply, Matrix.toLin'_apply,
    dotProduct_comm (g *ᵥ x), ← Matrix.dotProduct_transpose_mulVec g x, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg]

private theorem pairing_smul_left (a : K) (x y : Vec K) :
    pairing (a • x) y = a * pairing x y := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul]
  ring

private theorem pairing_smul_right (a : K) (x y : Vec K) :
    pairing x (a • y) = a * pairing x y := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul]
  ring

private theorem pairing_sub_left (x y z : Vec K) :
    pairing (x - y) z = pairing x z - pairing y z := by
  simp only [pairing, Pi.sub_apply]
  ring

private theorem pairing_sub_right (x y z : Vec K) :
    pairing x (y - z) = pairing x y - pairing x z := by
  simp only [pairing, Pi.sub_apply]
  ring

private theorem pairing_self (x : Vec K) : pairing x x = 0 := by
  unfold pairing
  ring

private theorem pairing_swap (x y : Vec K) : pairing x y = -pairing y x := by
  unfold pairing
  ring

private theorem pairing_small {x y : Vec K} {i j : Fin 4}
    (hx : x ∈ std (i.val + 1)) (hy : y ∈ std (j.val + 1)) (h : i.val + j.val < 3) :
    pairing x y = 0 := by
  have hz (a b : Fin 4) (hab : a.val + b.val = 3) : x a * y b = 0 := by
    by_cases ha : i.val < a.val
    · rw [mem_std.mp hx a ha, zero_mul]
    · rw [mem_std.mp hy b (by omega), mul_zero]
  unfold pairing
  rw [hz 0 3 (by decide), hz 1 2 (by decide), hz 2 1 (by decide), hz 3 0 (by decide)]
  ring

private theorem pairing_flag_small {g : Mat K} (hg : IsSymp g) {x y : Vec K} {i j : Fin 4}
    (hx : x ∈ flag g (i.val + 1)) (hy : y ∈ flag g (j.val + 1)) (h : i.val + j.val < 3) :
    pairing x y = 0 := by
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  rw [pairing_symp hg]
  exact pairing_small hx' hy' h

private theorem J_support (i j : Fin 4) : (J : Mat K) i j ≠ 0 ↔ j = i.rev := by
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_449184.J, Fin.rev]

private theorem weyl_rev {σ : Equiv.Perm (Fin 4)} {w : Mat K} (hw : IsWeylLift σ w)
    (j : Fin 4) : σ j.rev = (σ j).rev := by
  apply (J_support (K := K) (σ j) (σ j.rev)).mp
  intro hz
  have hp := gram_entry w j j.rev
  rw [show w.transpose * J * w = J from hw.1, col_weyl hw, col_weyl hw,
    pairing_smul_left, pairing_smul_right, pairing_std_basis, hz, mul_zero, mul_zero] at hp
  exact ((J_support (K := K) j j.rev).mpr rfl) hp

private theorem weyl_inv_rev {σ : Equiv.Perm (Fin 4)} {w : Mat K} (hw : IsWeylLift σ w)
    (j : Fin 4) : σ.symm j.rev = (σ.symm j).rev := by
  apply σ.injective
  rw [weyl_rev hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply]


private theorem symp_of_pairings (g : Mat K)
    (h01 : pairing (g.col 0) (g.col 1) = 0)
    (h02 : pairing (g.col 0) (g.col 2) = 0)
    (h03 : pairing (g.col 0) (g.col 3) = 1)
    (h12 : pairing (g.col 1) (g.col 2) = 1)
    (h13 : pairing (g.col 1) (g.col 3) = 0)
    (h23 : pairing (g.col 2) (g.col 3) = 0) : IsSymp g := by
  apply Matrix.ext
  intro i j
  rw [gram_entry]
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_449184.J, pairing_self, h01, h02, h03, h12, h13, h23] <;>
    rw [pairing_swap] <;> simp [h01, h02, h03, h12, h13, h23]

-- The two middle columns can be made orthogonal to the last by subtracting multiples
-- of the first column. Whenever a multiple is nonzero, the first column belongs to
-- the required step of both flags.
private theorem symplectic_adapted {σ : Equiv.Perm (Fin 4)} {w h : Mat K}
    (hw : IsWeylLift σ w) (hh : IsSymp h) (x : Fin 4 → Vec K)
    (hstd : ∀ i, x i ∈ std (i.val + 1))
    (hflag : ∀ i, x i ∈ flag h ((σ.symm i).val + 1))
    (hpiv : ∀ i, x i i ≠ 0) :
    ∃ g : Mat K, InBplus g ∧ ∀ i, g.col i ∈ flag h ((σ.symm i).val + 1) := by
  have xzero (i j : Fin 4) (hij : i < j) : x i j = 0 := mem_std.mp (hstd i) j hij
  let d := pairing (x 0) (x 3)
  let c := pairing (x 1) (x 2)
  have hd : d ≠ 0 := by
    have he : d = x 0 0 * x 3 3 := by
      simp [d, pairing, xzero 0 1 (by decide), xzero 0 2 (by decide), xzero 0 3 (by decide)]
    rw [he]
    exact mul_ne_zero (hpiv 0) (hpiv 3)
  have hc : c ≠ 0 := by
    have he : c = x 1 1 * x 2 2 := by
      simp [c, pairing, xzero 1 2 (by decide), xzero 1 3 (by decide), xzero 2 3 (by decide)]
    rw [he]
    exact mul_ne_zero (hpiv 1) (hpiv 2)
  let z (i : Fin 4) := x i - (pairing (x i) (x 3) / d) • x 0
  have zstd (i : Fin 4) : z i ∈ std (i.val + 1) := by
    exact Submodule.sub_mem _ (hstd i) (Submodule.smul_mem _
      _ (std_mono (Nat.succ_le_succ (Nat.zero_le i.val)) (hstd 0)))
  have zflag (i : Fin 4) : z i ∈ flag h ((σ.symm i).val + 1) := by
    by_cases hle : σ.symm 0 ≤ σ.symm i
    · exact Submodule.sub_mem _ (hflag i) (Submodule.smul_mem _
        _ (flag_mono h (Nat.succ_le_succ hle) (hflag 0)))
    · have hlt : (σ.symm i).val < (σ.symm 0).val := lt_of_not_ge hle
      have hsum : (σ.symm 0).val + (σ.symm 3).val = 3 := by
        have hr : σ.symm 0 = (σ.symm 3).rev := weyl_inv_rev hw 3
        rw [hr]
        exact Fin.rev_add_cast (σ.symm 3)
      have hz := pairing_flag_small hh (hflag i) (hflag 3) (by omega)
      simpa [z, hz] using hflag i
  have p01 : pairing (x 0) (x 1) = 0 := pairing_small (hstd 0) (hstd 1) (by decide)
  have p02 : pairing (x 0) (x 2) = 0 := pairing_small (hstd 0) (hstd 2) (by decide)
  have p10 : pairing (x 1) (x 0) = 0 := by rw [pairing_swap, p01, neg_zero]
  have pz3 (i : Fin 4) : pairing (z i) (x 3) = 0 := by
    change pairing (x i - (pairing (x i) (x 3) / d) • x 0) (x 3) = 0
    rw [pairing_sub_left, pairing_smul_left]
    change pairing (x i) (x 3) - pairing (x i) (x 3) / d * d = 0
    rw [div_mul_cancel₀ _ hd, sub_self]
  have pz12 : pairing (z 1) (z 2) = c := by
    simp [z, c, pairing_sub_left, pairing_smul_left, pairing_sub_right, pairing_smul_right,
      pairing_self, p02, p10]
  let y : Fin 4 → Vec K := ![x 0, z 1, c⁻¹ • z 2, d⁻¹ • x 3]
  let g : Mat K := Matrix.of fun i j => y j i
  have ygstd (i : Fin 4) : g.col i ∈ std (i.val + 1) := by
    change y i ∈ std (i.val + 1)
    fin_cases i
    · exact hstd 0
    · exact zstd 1
    · exact Submodule.smul_mem _ _ (zstd 2)
    · exact Submodule.smul_mem _ _ (hstd 3)
  have hsymp : IsSymp g := by
    apply symp_of_pairings
    · change pairing (x 0) (z 1) = 0
      simp [z, pairing_sub_right, pairing_smul_right, p01, pairing_self]
    · change pairing (x 0) (c⁻¹ • z 2) = 0
      simp [z, pairing_sub_right, pairing_smul_right, p02, pairing_self]
    · change pairing (x 0) (d⁻¹ • x 3) = 1
      rw [pairing_smul_right]
      exact inv_mul_cancel₀ hd
    · change pairing (z 1) (c⁻¹ • z 2) = 1
      rw [pairing_smul_right, pz12, inv_mul_cancel₀ hc]
    · change pairing (z 1) (d⁻¹ • x 3) = 0
      rw [pairing_smul_right, pz3, mul_zero]
    · change pairing (c⁻¹ • z 2) (d⁻¹ • x 3) = 0
      rw [pairing_smul_left, pairing_smul_right, pz3, mul_zero, mul_zero]
  refine ⟨g, ⟨hsymp, fun i j hij => mem_std.mp (ygstd j) i hij⟩, ?_⟩
  intro i
  change y i ∈ flag h ((σ.symm i).val + 1)
  fin_cases i
  · exact hflag 0
  · exact zflag 1
  · exact Submodule.smul_mem _ _ (zflag 2)
  · exact Submodule.smul_mem _ _ (hflag 3)

private theorem factor_of_adapted {σ : Equiv.Perm (Fin 4)} {w h : Mat K}
    (hw : IsWeylLift σ w) (hh : IsSymp h) {g : Mat K} (hg : InBplus g)
    (hadapt : ∀ i, g.col i ∈ flag h ((σ.symm i).val + 1)) : RelPos w h := by
  let a := g * w
  have ha : IsSymp a := symp_mul hg.1 hw.1
  let b := (-J * a.transpose * J) * h
  have heq : a * b = h := by
    change a * ((-J * a.transpose * J) * h) = h
    rw [← Matrix.mul_assoc, symp_inv_right ha, Matrix.one_mul]
  have hflag (n : ℕ) : flag a n = flag h n := by
    apply Submodule.eq_of_le_of_finrank_eq ?_ ((symp_dim ha (std n)).trans (symp_dim hh (std n)).symm)
    change flag (g * w) n ≤ flag h n
    rw [flag_mul, weyl_flag hw]
    apply coord_map_le
    exact fun j hj => flag_mono h (Nat.succ_le_of_lt ((mem_permInitial σ j n).mp hj)) (hadapt j)
  have hpres (n : ℕ) : flag b n = std n := by
    apply Submodule.map_injective_of_injective (symp_injective ha)
    change (flag b n).map a.toLin' = flag a n
    rw [← flag_mul, heq, hflag]
  refine ⟨g, b, hg, ⟨symp_mul (symp_inv ha) hh, ?_⟩, heq.symm⟩
  intro i j hij
  have hj : (e j : Vec K) ∈ std (j.val + 1) :=
    mem_std.mpr fun k hk => Pi.single_eq_of_ne (show k ≠ j from ne_of_gt hk) 1
  have hcol : b.col j ∈ flag b (j.val + 1) := ⟨e j, hj, toLin_col b j⟩
  rw [hpres] at hcol
  exact mem_std.mp hcol i hij

private theorem flags_of_factor {σ : Equiv.Perm (Fin 4)} {w h : Mat K}
    (hw : IsWeylLift σ w) (hr : RelPos w h) : FlagPos σ h := by
  rcases hr with ⟨g, b, hg, hb, rfl⟩
  apply flagPos_iff.mpr
  intro i j
  rw [Matrix.mul_assoc, flag_mul, flag_mul, upper_flag hb]
  change finrank K ↥(std (K := K) i.val ⊓ (flag w j.val).map g.toLin') =
    finrank K ↥(std (K := K) i.val ⊓ permFlag σ j.val)
  rw [weyl_flag hw]
  calc
    _ = finrank K ↥((std i.val : Submodule K (Vec K)).map g.toLin' ⊓
        (permFlag σ j.val).map g.toLin') := by
      conv_lhs => rw [← upper_flag hg i.val]
    _ = _ := by rw [← Submodule.map_inf _ (symp_injective hg.1), symp_dim hg.1]

theorem solution : type_of% @OMA.S_mo_449184.main := by
  intro K _ σ w h hw hh
  refine ⟨flags_of_factor hw, fun hp => ?_⟩
  classical
  choose x hstd hflag hpiv using adapted_vec hw hh hp
  obtain ⟨g, hg, hadapt⟩ := symplectic_adapted hw hh x hstd hflag hpiv
  exact factor_of_adapted hw hh hg hadapt

end

end OMA.P_mo_449184

theorem OMA.solution : type_of% @OMA.S_mo_449184.main := OMA.P_mo_449184.solution
