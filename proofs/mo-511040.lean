import OMAStatements.S_mo_511040
import Mathlib

open OMA.S_mo_511040 Finset
namespace LatticeProof
variable {d : ℕ} {B : Fin d → Fin d → ℤ}

lemma flip (A : Fin d → Fin d → ℤ) (x y : Fin d → ℤ) :
    bilin A y x = bilin (fun i j => A j i) x y := by
  unfold bilin
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma splitForm (s : IsSymmetric B) (h : ∀ i, 2 ∣ B i i) :
    ∃ A, ∀ x y, bilin B x y = bilin A x y + bilin A y x := by
  let A := fun i j => if i < j then B i j else if i = j then B i i / 2 else 0
  refine ⟨A, fun x y => ?_⟩
  rw [flip A x y]
  unfold bilin
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e : B i j = A i j + A j i := by
    rcases lt_trichotomy i j with l|rfl|l
    · simp [A, l, l.ne', l.not_gt]
    · simp [A]
      have := h i
      omega
    · simp [A, l, l.ne', l.not_gt, s i j]
  rw [← add_mul, ← mul_add, ← e]

lemma diag (h : IsEvenForm B) (i : Fin d) : 2 ∣ B i i := by
  simpa [quad, bilin, mul_ite, ite_mul] using h (fun j => if i = j then 1 else 0)

lemma plus (A : Fin d → Fin d → ℤ) (x y z : Fin d → ℤ) :
    bilin A (x+y) z = bilin A x z + bilin A y z := by
  simp [bilin, add_mul, sum_add_distrib]

lemma plusR (A : Fin d → Fin d → ℤ) (x y z : Fin d → ℤ) :
    bilin A x (y+z) = bilin A x y + bilin A x z := by
  simp [bilin, mul_add, sum_add_distrib]

lemma coc (s : IsSymmetric B) (h : IsEvenForm B) : Nonempty (CommutatorCocycle B) := by
  obtain ⟨A, ha⟩ := splitForm s (diag h)
  refine ⟨⟨fun x y => (-1 : ℤˣ) ^ bilin A x y, ?_, ?_⟩⟩
  · intro x y z
    rw [plus, plusR, ← zpow_add, ← zpow_add]
    congr 1
    ring
  · intro x y
    rw [ha, zpow_add, ← inv_zpow, inv_neg, inv_one]

lemma nn (p : IsPosDef B) (x) : 0 ≤ quad B x := by
  by_cases e : x = 0
  · simp [e, quad, bilin]
  exact (p x e).le

lemma cs (s : IsSymmetric B) (p : IsPosDef B) (u x) :
    bilin B u x ^ 2 ≤ quad B u * quad B x := by
  by_cases e : u = 0
  · simp [e, quad, bilin]
  have sym : bilin B x u = bilin B u x := by
    rw [flip B u x]
    exact congrArg (fun A => bilin A u x) (funext fun i => funext fun j => s j i)
  have scale (a : ℤ) (v w : Fin d → ℤ) : bilin B (a • v) w = a * bilin B v w := by
    simp [bilin, mul_assoc, mul_sum]
  have scaleR (a : ℤ) (v w : Fin d → ℤ) : bilin B v (a • w) = a * bilin B v w := by
    simp only [bilin, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have t := nn p (quad B u • x + (-bilin B u x) • u)
  unfold quad at *
  simp only [plus, plusR, scale, scaleR, sym] at t
  apply le_of_mul_le_mul_left _ (p u e)
  unfold quad
  linarith only [t]

lemma bound (s : IsSymmetric B) (p : IsPosDef B) :
    ∃ C : ℕ, ∀ x i, (x i)^2 ≤ (C : ℤ) * quad B x := by
  let M : Matrix (Fin d) (Fin d) ℤ := Matrix.of B
  have formula (u x) : bilin B u x = ∑ i, u i * M.mulVec x i := by
    simp [M, bilin, Matrix.mulVec, dotProduct, mul_sum, mul_assoc]
  have hd : M.det ≠ 0 := by
    intro h
    obtain ⟨x, hx, ex⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have := p x hx
    simp [quad, formula, ex] at this
  let f := fun i => (quad B (M.adjugate i)).natAbs
  refine ⟨univ.sup f, fun x i => ?_⟩
  have he : bilin B (M.adjugate i) x = M.det * x i := by
    rw [formula]
    change M.adjugate.mulVec (M.mulVec x) i = _
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  calc
    _ ≤ bilin B (M.adjugate i) x ^ 2 := by
      rw [he, mul_pow]
      have h : 1 ≤ M.det ^ 2 := by have := sq_pos_of_ne_zero hd; omega
      exact le_mul_of_one_le_left (sq_nonneg _) h
    _ ≤ _ := cs s p _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (nn p x)
      have := le_sup (f := f) (mem_univ i)
      unfold f at *
      omega

structure Ext (n : ℕ) where
  v : Fin n → ℤ
  a : ℤˣ

lemma uniqueC (a b : CommutatorCocycle B) : AreCohomologous a b := by
  let c := fun x y => a.toFun x y / b.toFun x y
  have hc (x y z) : c x y * c (x+y) z = c x (y+z) * c y z := by
    unfold c
    rw [div_mul_div_comm, div_mul_div_comm, a.cocycle, b.cocycle]
  have hs (x y) : c x y = c y x := by
    have e := (a.comm x y).trans (b.comm x y).symm
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul] at e
    unfold c
    rw [div_eq_div_iff_mul_eq_mul, e, mul_comm]
  have hz (x) : c 0 x = c 0 0 := by
    have t := hc 0 0 x
    simp only [zero_add, mul_right_cancel_iff] at t
    exact t.symm
  let : Mul (Ext d) := ⟨fun x y => ⟨x.v + y.v, x.a * y.a * c x.v y.v⟩⟩
  let : One (Ext d) := ⟨⟨0, (c 0 0)⁻¹⟩⟩
  let : Inv (Ext d) := ⟨fun x => ⟨-x.v, (c 0 0)⁻¹ / (x.a * c (-x.v) x.v)⟩⟩
  let : CommGroup (Ext d) := {
    mul_assoc := by
      rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩
      change Ext.mk ((x+y)+z) (i*j*c x y*k*c (x+y) z) =
        Ext.mk (x+(y+z)) (i*(j*k*c y z)*c x (y+z))
      rw [add_assoc, show i*j*c x y*k*c (x+y) z = i*j*k*(c x y*c (x+y) z) by ac_rfl, hc]
      congr 1
      ac_rfl
    mul_comm := by
      rintro ⟨x,i⟩ ⟨y,j⟩
      change Ext.mk (x+y) (i*j*c x y) = Ext.mk (y+x) (j*i*c y x)
      rw [hs x y, mul_comm i, add_comm]
    one_mul := by
      rintro ⟨x,i⟩
      change Ext.mk (0+x) ((c 0 0)⁻¹*i*c 0 x) = _
      rw [hz x, zero_add, mul_comm _ i, mul_assoc, inv_mul_cancel, mul_one]
    mul_one := by
      rintro ⟨x,i⟩
      change Ext.mk (x+0) (i*(c 0 0)⁻¹*c x 0) = _
      rw [hs x 0, hz x, add_zero, mul_assoc, inv_mul_cancel, mul_one]
    inv_mul_cancel := by
      rintro ⟨x,i⟩
      change Ext.mk (-x+x) ((c 0 0)⁻¹ / (i*c (-x) x)*i*c (-x) x) = _
      rw [neg_add_cancel, mul_assoc, div_mul_cancel]
      rfl }
  let π : Ext d →* Multiplicative (Fin d → ℤ) :=
    ⟨⟨fun t => Multiplicative.ofAdd t.v, rfl⟩, fun _ _ => rfl⟩
  let g := fun i : Fin d => Ext.mk (fun j => if i = j then (1 : ℤ) else 0) 1
  let f := fun x : Fin d → ℤ => ∏ i, g i ^ x i
  have proj (x) : (f x).v = x := by
    change (π (f x)).toAdd = x
    unfold f
    rw [map_prod]
    simp only [map_zpow, toAdd_prod, toAdd_zpow]
    funext j
    simp [π, g, Finset.sum_apply, mul_ite]
  refine ⟨fun x => (f x).a, fun x y => ?_⟩
  have e : f (x+y) = f x * f y := by simp [f, zpow_add, prod_mul_distrib]
  dsimp only
  rw [e]
  change _ = (f x).a * (f y).a * ((f x).a * (f y).a * c (f x).v (f y).v)⁻¹ * _
  rw [proj, proj]
  unfold c
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  simp [mul_comm, mul_left_comm, mul_assoc]
  rw [← mul_assoc, Int.units_mul_self, one_mul]

lemma norm8 (v : Fin d → ℤ) (hd : 8 ∣ (d : ℤ)) (p : ℤ)
    (hp : ∀ i, v i % 2 = p) (hs : (∑ i, v i) % 4 = 0) : 8 ∣ dotZ v v := by
  by_cases e : p = 0
  · have h : 8 ∣ ∑ i, (v i * v i - 2 * v i) := by
      apply dvd_sum
      intro i _
      have := hp i
      obtain ⟨k, hk⟩ : 2 ∣ v i := by omega
      obtain ⟨l, hl⟩ : 2 ∣ k * (k-1) := by
        rcases Int.even_or_odd k with ⟨l, hl⟩|⟨l, hl⟩
        · exact ⟨l*(k-1), by rw [hl]; ring⟩
        · exact ⟨k*l, by rw [hl]; ring⟩
      exact ⟨l, by rw [hk]; linear_combination 4 * hl⟩
    rw [sum_sub_distrib, ← mul_sum] at h
    unfold dotZ
    omega
  · have h : 8 ∣ ∑ i, (v i * v i - 1) := by
      apply dvd_sum
      intro i _
      have := hp i
      obtain ⟨k, hk⟩ : 2 ∣ v i - 1 := by omega
      have hv : v i = 2*k+1 := by omega
      rcases Int.even_or_odd k with ⟨l, hl⟩|⟨l, hl⟩
      · exact ⟨l*(k+1), by rw [hv, hl]; ring⟩
      · exact ⟨k*(l+1), by rw [hv, hl]; ring⟩
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    unfold dotZ
    omega

lemma integral (u v : Fin d → ℤ) (hd : 8 ∣ (d : ℤ)) (p q : ℤ)
    (hu : ∀ i, u i % 2 = p) (su : (∑ i, u i) % 4 = 0)
    (hv : ∀ i, v i % 2 = q) (sv : (∑ i, v i) % 4 = 0) : 4 ∣ dotZ u v := by
  have ht := norm8 (u+v) hd ((p+q)%2)
    (fun i => by rw [Pi.add_apply, Int.add_emod, hu, hv])
    (by simp only [Pi.add_apply, sum_add_distrib]; omega)
  have he : dotZ (u+v) (u+v) = dotZ u u + dotZ v v + 2 * dotZ u v := by
    simp only [dotZ, ← sum_add_distrib, mul_sum, Pi.add_apply]
    exact sum_congr rfl fun i _ => by ring
  rw [he] at ht
  have := norm8 u hd p hu su
  have := norm8 v hd q hv sv
  omega

lemma d8 (v) (h : IsInD16Plus v) : 8 ∣ dotZ v v :=
  norm8 v (by decide) _ h.1 h.2

lemma e8 (v) (h : IsInE8 v) : 8 ∣ dotZ v v :=
  norm8 v (by decide) _ h.1 h.2

abbrev V := Fin 16 → ℤ

def starV (i : Fin 16) : V :=
  fun j => (if j = 0 then 2 else 0) - (if j = i then 2 else 0)

lemma dotStar (v : V) (i) : dotZ v (starV i) = v 0 * 2 - v i * 2 := by
  simp [dotZ, starV, mul_sub, mul_ite, sum_sub_distrib]

lemma starRoot (i : Fin 16) (hi : i ≠ 0) : IsRootD16Plus (starV i) := by
  refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
  · unfold starV
    split_ifs <;> decide
  · simp [starV, sum_sub_distrib]
  · rw [dotStar]
    simp [starV, hi, Ne.symm hi]

lemma neighbor (v : V) (h : IsRootD16Plus v) :
    ∃ i, i ≠ 0 ∧ ipD16Plus v (starV i) ≠ 0 := by
  have hn : ∃ i, v i ≠ v 0 := by
    by_contra! e
    have t := h.2
    unfold dotZ at t
    simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    norm_num at t
    omega
  obtain ⟨i, hi⟩ := hn
  refine ⟨i, fun he => hi (by rw [he]), ?_⟩
  unfold ipD16Plus
  rw [dotStar]
  have := h.1.1 i
  omega

lemma connected (u v) (hu : IsRootD16Plus u) (hv : IsRootD16Plus v) :
    RootPath IsRootD16Plus ipD16Plus u v := by
  obtain ⟨i, hi, ui⟩ := neighbor u hu
  obtain ⟨j, hj, vj⟩ := neighbor v hv
  refine .step (.step (.step (.refl hu) (starRoot i hi) ui) (starRoot j hj) ?_) hv ?_
  · unfold ipD16Plus
    rw [dotStar]
    by_cases h : j = i <;> simp [starV, hj, Ne.symm hi, h, hi]
  · simpa [ipD16Plus, dotZ, mul_comm] using vj

abbrev W := (Fin 8 → ℤ) × (Fin 8 → ℤ)

lemma dz (v : Fin d → ℤ) : 0 ≤ dotZ v v :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma eqZ (v : Fin d → ℤ) (h : dotZ v v = 0) : v = 0 := by
  funext i
  have t : v i * v i ≤ dotZ v v :=
    single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  change v i = 0
  nlinarith

lemma disconnected : ∃ u v, IsRootE8Sum u ∧ IsRootE8Sum v ∧
    ¬ RootPath IsRootE8Sum ipE8Sum u v := by
  let a : Fin 8 → ℤ := fun _ => 1
  have ha : IsInE8 a := by simp [IsInE8, a]
  have ho : IsInE8 0 := by simp [IsInE8]
  have inv (x y : W) (h : RootPath IsRootE8Sum ipE8Sum x y) :
      x.2 = 0 → y.2 = 0 := by
    induction h with
    | refl => exact id
    | @step y z _ hz hn ih =>
      intro hx
      by_contra he
      have ht := hz.2
      have h1 := e8 _ hz.1.1
      have h2 := e8 _ hz.1.2
      have hp := dz z.1
      have hq := dz z.2
      have ne : dotZ z.2 z.2 ≠ 0 := fun t => he (eqZ _ t)
      have ez := eqZ z.1 (by omega)
      exact hn (by simp [ipE8Sum, ih hx, ez, dotZ])
  refine ⟨(a,0), (0,a), ⟨⟨ha,ho⟩, ?_⟩, ⟨⟨ho,ha⟩, ?_⟩, fun h => ?_⟩
  · simp [dotZ, a]
  · simp [dotZ, a]
  · have t : a = 0 := inv _ _ h rfl
    have := congrFun t 0
    simp [a] at this

lemma sum8 (v) (h : IsInE8Sum v) : 8 ∣ dotZ v.1 v.1 + dotZ v.2 v.2 :=
  dvd_add (e8 _ h.1) (e8 _ h.2)

lemma noIso : IsEmpty IsIsometryE8SumD16Plus := by
  constructor
  intro f
  have back (u v) (hu : IsInD16Plus u) (hv : IsInD16Plus v) :
      ipD16Plus u v = ipE8Sum (f.invFun u) (f.invFun v) := by
    simpa only [f.right_inv u hu, f.right_inv v hv] using
      f.map_ip _ _ (f.inv_mem u hu) (f.inv_mem v hv)
  have forward (x) (hx : IsRootE8Sum x) : IsRootD16Plus (f.toFun x) := by
    have hm := f.map_mem x hx.1
    refine ⟨hm, ?_⟩
    have he := f.map_ip x x hx.1 hx.1
    unfold ipD16Plus ipE8Sum at he
    rw [hx.2] at he
    have := d8 _ hm
    omega
  have rev (x) (hx : IsRootD16Plus x) : IsRootE8Sum (f.invFun x) := by
    have hm := f.inv_mem x hx.1
    refine ⟨hm, ?_⟩
    have he := back x x hx.1 hx.1
    unfold ipD16Plus ipE8Sum at he
    rw [hx.2] at he
    have := sum8 _ hm
    omega
  have liftPath (x y) (h : RootPath IsRootD16Plus ipD16Plus x y) :
      IsRootD16Plus y ∧ RootPath IsRootE8Sum ipE8Sum (f.invFun x) (f.invFun y) := by
    induction h with
    | refl hx => exact ⟨hx, .refl (rev _ hx)⟩
    | step _ hz hn ih =>
      rw [back _ _ ih.1.1 hz.1] at hn
      exact ⟨hz, .step ih.2 (rev _ hz) hn⟩
  obtain ⟨x,y,hx,hy,hn⟩ := disconnected
  apply hn
  simpa only [f.left_inv x hx.1, f.left_inv y hy.1] using
    (liftPath _ _ (connected _ _ (forward x hx) (forward y hy))).2

end LatticeProof

open LatticeProof

theorem OMA.solution : type_of% @OMA.S_mo_511040.main := by
  refine ⟨?_, ⟨fun _ _ => rfl, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_,
    ?_, d8, ?_, sum8, connected, disconnected, noIso⟩
  · intro d B s
    refine ⟨diag, fun h x => ?_⟩
    obtain ⟨A, ha⟩ := splitForm s h
    exact ⟨bilin A x x, by rw [quad, ha, two_mul]⟩
  · intro x hx
    have ne : x 0 ≠ 0 := fun h => hx (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    simpa [quad, bilin, oddZ1, sq] using sq_pos_of_ne_zero ne
  · intro h
    have := diag h 0
    norm_num [oddZ1] at this
  · intro d B s p
    obtain ⟨C,h⟩ := bound s p
    refine ⟨⟨C,h⟩, fun N => ⟨C * (2*N), fun x hx i => ?_⟩⟩
    have t := (h x i).trans (mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg C))
    have l : |x i| ≤ (x i)^2 := by
      by_cases e : x i = 0
      · simp [e]
      rcases le_total (x i) 0 with a|a
      · rw [abs_of_nonpos a]
        nlinarith [show x i ≤ -1 by omega]
      · rw [abs_of_nonneg a]
        nlinarith [show 1 ≤ x i by omega]
    have w := l.trans t
    rw [← Int.natCast_natAbs] at w
    exact_mod_cast w
  · intro i j
    simp [hyperbolicII11, eq_comm]
  · intro x
    simp [quad, bilin, Fin.sum_univ_two, hyperbolicII11]
    exact ⟨x 0 * x 1, by ring⟩
  · intro n
    simp [quad, bilin, Fin.sum_univ_two, hyperbolicII11]
  · intro d B s h
    exact ⟨coc s h, uniqueC⟩
  · intro u v hu hv
    exact integral u v (by decide) _ _ hu.1 hu.2 hv.1 hv.2
  · intro u v hu hv
    exact dvd_add (integral _ _ (by decide) _ _ hu.1.1 hu.1.2 hv.1.1 hv.1.2)
      (integral _ _ (by decide) _ _ hu.2.1 hu.2.2 hv.2.1 hv.2.2)
