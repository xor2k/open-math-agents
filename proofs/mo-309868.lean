import OMAStatements.S_mo_309868

open OMA.S_mo_309868

namespace OMA.P309868

/-- two surjections with the same kernel have isomorphic targets -/
theorem same_ker {A B C : Type} [AddCommGroup A] [AddGroup B] [AddGroup C] (f : A →+ B)
    (g : A →+ C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a, f a = 0 ↔ g a = 0) : Nonempty (B ≃+ C) := by
  have e : f.ker = g.ker := by
    ext a
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, h]
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq e).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg))⟩

theorem quot {R : Type} [CommRing R] (P : Type) [AddCommGroup P] (v : Fin 3 → R) (i : Fin 3)
    (hi : IsUnit (v i)) (g : (Fin 3 → R) →+ P) (hg : Function.Surjective g)
    (h : ∀ w, g w = 0 ↔ ∃ r : R, r • v = w) : Nonempty (P ≃+ (Fin 2 → R)) := by
  obtain ⟨u, hu⟩ := hi.exists_right_inv
  let t : (Fin 3 → R) →+ (Fin 2 → R) :=
    { toFun := fun w k => w (i.succAbove k) - u * w i * v (i.succAbove k)
      map_zero' := by ext k; simp
      map_add' := fun a b => by ext k; simp; ring }
  have ht : ∀ w k, t w k = w (i.succAbove k) - u * w i * v (i.succAbove k) := fun _ _ => rfl
  refine same_ker g t hg ?_ ?_
  · intro y
    refine ⟨i.insertNth 0 y, ?_⟩
    ext k
    rw [ht]
    simp
  · intro w
    rw [h]
    constructor
    · rintro ⟨r, rfl⟩
      ext k
      rw [ht]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination (-r * v (i.succAbove k)) * hu
    · intro hw
      refine ⟨u * w i, ?_⟩
      ext k
      rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination w k * hu
      · have := congrFun hw k
        rw [ht] at this
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (sub_eq_zero.1 this).symm

theorem int_lin (f : ℤ →+ (Fin 3 → ℤ)) (r : ℤ) : f r = r • f 1 := by
  rw [← map_zsmul]; simp

theorem zmod_lin (f : ZMod 6 →+ (Fin 3 → ZMod 6)) (r : ZMod 6) : f r = r • f 1 := by
  have := (f.toZModLinearMap 6).map_smul r 1
  simpa using this

theorem p3 (P : Type) [AddCommGroup P] (f : ℤ →+ (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) →+ P)
    (h : Ex f g) (hg : Function.Surjective g) (hi : ∃ i, IsUnit (f 1 i)) :
    Nonempty (P ≃+ (Fin 2 → ℤ)) := by
  obtain ⟨i, hi⟩ := hi
  refine quot P (f 1) i hi g hg fun w => ?_
  rw [h w]
  exact exists_congr fun r => by rw [int_lin f r]

theorem p6 (P6 : Type) [AddCommGroup P6]
    (f6 : ZMod 6 →+ (Fin 3 → ZMod 6)) (g6 : (Fin 3 → ZMod 6) →+ P6) (del : P6 →+ ℤ)
    (f5 : ℤ →+ (Fin 3 → ℤ)) (h1 : Ex f6 g6) (h2 : Ex g6 del) (h3 : Ex del f5)
    (hi : ∃ i, IsUnit (f6 1 i)) (h5 : ∃ i, IsUnit (f5 1 i)) :
    Nonempty (P6 ≃+ (Fin 2 → ZMod 6)) := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨k, hk⟩ := h5
  have hd : ∀ x, del x = 0 := by
    intro x
    have h0 : f5 (del x) = 0 := (h3 _).2 ⟨x, rfl⟩
    rw [int_lin] at h0
    have := congrFun h0 k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_right hk.ne_zero
  refine quot P6 (f6 1) i hi g6 (fun x => (h2 x).1 (hd x)) fun w => ?_
  rw [h1 w]
  exact exists_congr fun r => by rw [zmod_lin f6 r]

theorem tors (n : ℕ) (hn : 1 < n) : (∃ (f : ℤ →+ (Fin 3 → ℤ))
      (g : (Fin 3 → ℤ) →+ (Fin 2 → ℤ) × ZMod n),
        Function.Injective f ∧ Ex f g ∧ Function.Surjective g) ∧
      IsEmpty ((Fin 2 → ℤ) × ZMod n ≃+ (Fin 2 → ℤ)) := by
  constructor
  · let f : ℤ →+ (Fin 3 → ℤ) :=
      { toFun := fun a => ![a * n, 0, 0]
        map_zero' := by ext k; fin_cases k <;> simp
        map_add' := fun a b => by ext k; fin_cases k <;> simp [add_mul] }
    let g : (Fin 3 → ℤ) →+ (Fin 2 → ℤ) × ZMod n :=
      { toFun := fun w => (![w 1, w 2], (w 0 : ZMod n))
        map_zero' := by
          refine Prod.ext ?_ (by simp)
          ext k; fin_cases k <;> simp
        map_add' := fun a b => by
          refine Prod.ext ?_ (by simp)
          ext k; fin_cases k <;> simp }
    have hf : ∀ a, f a = ![a * n, 0, 0] := fun _ => rfl
    have hg : ∀ w, g w = (![w 1, w 2], (w 0 : ZMod n)) := fun _ => rfl
    refine ⟨f, g, ?_, ?_, ?_⟩
    · intro a b hab
      rw [hf, hf] at hab
      have := congrFun hab 0
      simp only [Matrix.cons_val_zero] at this
      exact mul_right_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)) this
    · intro w
      rw [hg]
      constructor
      · intro h
        have h1 := congrFun (congrArg Prod.fst h) 0
        have h2 := congrFun (congrArg Prod.fst h) 1
        have h3 := congrArg Prod.snd h
        simp at h1 h2 h3
        obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3
        refine ⟨c, ?_⟩
        rw [hf]
        ext k
        fin_cases k
        · simp [hc, mul_comm]
        · simp [h1]
        · simp [h2]
      · rintro ⟨a, rfl⟩
        rw [hf]
        refine Prod.ext ?_ (by simp)
        ext k; fin_cases k <;> simp
    · rintro ⟨y, z⟩
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
      refine ⟨![a, y 0, y 1], ?_⟩
      rw [hg]
      refine Prod.ext ?_ (by simp)
      ext k; fin_cases k <;> simp
  · refine ⟨fun e => ?_⟩
    have h1 : n • (e (0, 1)) = 0 := by
      rw [← map_nsmul]
      have : n • ((0, 1) : (Fin 2 → ℤ) × ZMod n) = 0 := by
        refine Prod.ext (by simp) (by simp)
      rw [this, map_zero]
    have h2 : e (0, 1) = 0 := (smul_eq_zero.1 h1).resolve_left (by omega)
    rw [AddEquiv.map_eq_zero_iff] at h2
    have h3 : (1 : ZMod n) = 0 := congrArg Prod.snd h2
    have : Fact (1 < n) := ⟨hn⟩
    exact one_ne_zero h3

theorem p1 (N : ℕ) [NeZero N] (P : Type) [AddGroup P] (i : ZMod N →+ ℤ × ZMod N)
      (j : ℤ × ZMod N →+ P) (del : P →+ ZMod 2)
      (hi : Function.Injective i) (h1 : Ex i j) (h2 : Ex j del) (h3 : Function.Surjective del)
      (hc : ∀ a x, j a + x = x + j a) :
        (∀ x y : P, x + y = y + x) ∧
        ∀ x, del x ≠ 0 → ∃ a : ℤ × ZMod N, j a = x + x ∧
          (Odd a.1 → Nonempty (ℤ ≃+ P)) ∧ (Even a.1 → Nonempty (ℤ × ZMod 2 ≃+ P)) := by
  have two : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
  -- the kernel of j is the torsion subgroup
  have k1 : ∀ k, (i k).1 = 0 := by
    intro k
    have h : N • i k = 0 := by rw [← map_nsmul]; simp
    have h' := congrArg Prod.fst h
    simp only [Prod.smul_fst, Prod.fst_zero] at h'
    exact (smul_eq_zero.1 h').resolve_left (NeZero.ne N)
  have k2 : ∀ c, ∃ k, i k = (0, c) := by
    have inj : Function.Injective fun k => (i k).2 := fun a b hab =>
      hi (Prod.ext ((k1 a).trans (k1 b).symm) hab)
    intro c
    obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.1 inj) c
    exact ⟨k, Prod.ext (k1 k) hk⟩
  have kj : ∀ a, j a = 0 ↔ a.1 = 0 := by
    intro a
    rw [h1 a]
    constructor
    · rintro ⟨k, rfl⟩; exact k1 k
    · intro h
      obtain ⟨k, hk⟩ := k2 a.2
      exact ⟨k, hk.trans (Prod.ext h.symm rfl)⟩
  have jz : ∀ a, j a = a.1 • j (1, 0) := by
    intro a
    rw [← map_zsmul, ← sub_eq_zero, ← map_sub, kj]
    simp
  have cover : ∀ x, del x ≠ 0 → ∀ y, (∃ a, y = j a) ∨ ∃ a, y = x + j a := by
    intro x hx y
    by_cases hy : del y = 0
    · obtain ⟨a, rfl⟩ := (h2 y).1 hy
      exact Or.inl ⟨a, rfl⟩
    · right
      have : del (-x + y) = 0 := by
        rw [map_add, map_neg]
        exact two _ _ (neg_ne_zero.2 hx) hy
      obtain ⟨a, ha⟩ := (h2 _).1 this
      exact ⟨a, by rw [ha, add_neg_cancel_left]⟩
  obtain ⟨x0, hx0⟩ := h3 1
  have hx0' : del x0 ≠ 0 := by rw [hx0]; exact one_ne_zero
  have comm : ∀ x y : P, x + y = y + x := by
    intro x y
    rcases cover x0 hx0' x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact hc a y
    · rcases cover x0 hx0' y with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact (hc b _).symm
      · have e1 := hc a x0
        have e2 := hc b x0
        have e3 := hc a (j b)
        rw [add_assoc, ← add_assoc (j a), e1, add_assoc x0 (j a), e3, add_assoc x0 (j b) (x0 + j a),
          ← add_assoc (j b) x0, e2, add_assoc x0 (j b)]
  refine ⟨comm, fun x hx => ?_⟩
  letI : AddCommGroup P := { (inferInstance : AddGroup P) with add_comm := comm }
  obtain ⟨a, ha⟩ := (h2 (x + x)).1 (by rw [map_add]; exact two _ _ hx hx)
  refine ⟨a, ha, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    have hz : ∀ m : ℤ, m • j (1, 0) = 0 → m = 0 := by
      intro m hm
      have := jz (m, 0)
      rw [hm, kj] at this
      exact this
    set z := j (1, 0) with hzdef
    set w := x - s • z with hw
    have hw2 : (2 : ℤ) • w = z := by
      have e : x + x = (2 * s + 1) • z := by rw [← ha, jz, hs]
      rw [hw, two_zsmul]
      have : x - s • z + (x - s • z) = (x + x) - (2 * s) • z := by
        rw [mul_smul, two_zsmul]; abel
      rw [this, e, add_smul, one_smul]; abel
    refine ⟨AddEquiv.ofBijective (zmultiplesHom P w) ⟨?_, ?_⟩⟩
    · rw [injective_iff_map_eq_zero]
      intro m hm
      rw [zmultiplesHom_apply] at hm
      apply hz
      rw [← hw2, smul_comm, hm, smul_zero]
    · intro y
      rcases cover x hx y with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · refine ⟨b.1 * 2, ?_⟩
        rw [zmultiplesHom_apply, mul_smul, hw2, ← jz]
      · refine ⟨1 + (s + b.1) * 2, ?_⟩
        rw [zmultiplesHom_apply, add_smul, mul_smul, hw2, one_smul, jz b, add_smul, hw]
        abel
  · rintro ⟨s, hs⟩
    have hz : ∀ m : ℤ, m • j (1, 0) = 0 → m = 0 := by
      intro m hm
      have := jz (m, 0)
      rw [hm, kj] at this
      exact this
    have hdz : ∀ m : ℤ, del (m • j (1, 0)) = 0 := by
      intro m
      exact (h2 _).2 ⟨(m, 0), jz (m, 0)⟩
    set z := j (1, 0) with hzdef
    set w := x - s • z with hw
    have hw2 : (2 : ℤ) • w = 0 := by
      have e : x + x = (s + s) • z := by rw [← ha, jz, hs]
      rw [hw, two_zsmul]
      have : x - s • z + (x - s • z) = (x + x) - (s + s) • z := by
        rw [add_smul]; abel
      rw [this, e, sub_self]
    let l : ZMod 2 →+ P := ZMod.lift 2 ⟨zmultiplesHom P w, by
      rw [zmultiplesHom_apply]; exact_mod_cast hw2⟩
    have l0 : l 0 = 0 := map_zero l
    have l1 : l 1 = w := by
      have := ZMod.lift_coe 2 ⟨zmultiplesHom P w, by
        rw [zmultiplesHom_apply]; exact_mod_cast hw2⟩ 1
      simpa using this
    have hdw : del w ≠ 0 := by rw [hw, map_sub, hdz, sub_zero]; exact hx
    have c2 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
    refine ⟨AddEquiv.ofBijective ((zmultiplesHom P z).coprod l) ⟨?_, ?_⟩⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨m, e⟩ hm
      rw [AddMonoidHom.coprod_apply, zmultiplesHom_apply] at hm
      rcases c2 e with rfl | rfl
      · rw [l0, add_zero] at hm
        rw [hz m hm]; rfl
      · rw [l1] at hm
        exfalso
        apply hdw
        have := congrArg del hm
        rwa [map_add, hdz, zero_add, map_zero] at this
    · intro y
      rcases cover x hx y with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · refine ⟨(b.1, 0), ?_⟩
        rw [AddMonoidHom.coprod_apply, zmultiplesHom_apply, l0, add_zero, ← jz]
      · refine ⟨(s + b.1, 1), ?_⟩
        rw [AddMonoidHom.coprod_apply, zmultiplesHom_apply, l1, jz b, add_smul, hw]
        abel

theorem central (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [ConnectedSpace E]
      (D : Subgroup E) [hD : D.Normal] [DiscreteTopology D] : D ≤ Subgroup.center E := by
  intro d hd
  rw [Subgroup.mem_center_iff]
  intro g
  let f : E → D := fun g => ⟨g * d * g⁻¹, hD.conj_mem d hd g⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace E) hf (x := g) (y := 1)
  have h' : g * d * g⁻¹ = 1 * d * 1⁻¹ := congrArg Subtype.val h
  rw [one_mul, inv_one, mul_one] at h'
  exact mul_inv_eq_iff_eq_mul.1 h'

end OMA.P309868

open OMA.P309868 in
theorem OMA.solution : type_of% @OMA.S_mo_309868.main :=
  ⟨p3, fun P5 P6 _ _ f6 g6 del f5 g5 h1 h2 h3 h4 h5 hi hk =>
    ⟨p6 P6 f6 g6 del f5 h1 h2 h3 hi hk, p3 P5 f5 g5 h4 h5 hk⟩, tors, p1, central⟩
