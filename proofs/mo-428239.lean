import OMAStatements.S_mo_428239
import Mathlib

open CategoryTheory OMA.S_mo_428239

private lemma full_colim_part :
    ∀ {J : Type u} [Category.{v} J] {A M : Type u} [Category.{v} A] [Category.{v} M]
      (ι : A ⥤ M), ι.FullyFaithful →
      ∀ (D : J ⥤ A) (c : RawCocone (D ⋙ ι)) (a : A) (e : c.pt ≅ ι.obj a),
      IsColim c →
      ∃ (ca : RawCocone D) (hpt : ca.pt = a), IsColim ca ∧
        ∀ j, ι.map (ca.leg j) = c.leg j ≫ e.hom ≫ eqToHom (congrArg ι.obj hpt.symm) := by
  intro J _ A M _ _ ι hff D c a e hc
  let ca : RawCocone D :=
    { pt := a
      leg := fun j => hff.preimage (c.leg j ≫ e.hom)
      w := fun {j k} u => by
        apply hff.map_injective
        rw [ι.map_comp, hff.map_preimage, hff.map_preimage, ← Category.assoc]
        exact congrArg (· ≫ e.hom) (c.w u) }
  refine ⟨ca, rfl, ?_, fun j => by
    simp only [eqToHom_refl, Category.comp_id]
    exact hff.map_preimage (c.leg j ≫ e.hom)⟩
  intro c'
  let cm : RawCocone (D ⋙ ι) :=
    { pt := ι.obj c'.pt
      leg := fun j => ι.map (c'.leg j)
      w := fun u => by dsimp only [Functor.comp_map]; rw [← ι.map_comp, c'.w u] }
  rcases hc cm with ⟨h, hh, huniq⟩
  refine ⟨hff.preimage (e.inv ≫ h), ?_, ?_⟩
  · intro j
    apply hff.map_injective
    rw [ι.map_comp, hff.map_preimage, hff.map_preimage, Category.assoc, e.hom_inv_id_assoc, hh j]
  · intro g hg
    apply hff.map_injective
    rw [hff.map_preimage]
    have hcomp : e.hom ≫ ι.map g = h := by
      apply huniq (e.hom ≫ ι.map g)
      intro j
      rw [← Category.assoc, ← hff.map_preimage (c.leg j ≫ e.hom), ← ι.map_comp, hg j]
    rw [← hcomp, e.inv_hom_id_assoc]

private lemma refl_colim_part :
    ∀ {J : Type u} [Category.{v} J] {A M : Type u} [Category.{v} A] [Category.{v} M]
      (L : M ⥤ A) (ι : A ⥤ M) (adj : L ⊣ ι) (_ : ι.FullyFaithful)
      (D : J ⥤ A) (c : RawCocone (D ⋙ ι)),
      IsColim c →
      ∃ cA : RawCocone D, cA.pt = L.obj c.pt ∧ IsColim cA ∧
        (IsIso (adj.unit.app c.pt) →
          IsColim (⟨ι.obj cA.pt, fun j => ι.map (cA.leg j),
            fun u => by change ι.map (D.map u) ≫ ι.map (cA.leg _) = ι.map (cA.leg _); rw [← ι.map_comp, cA.w]⟩ : RawCocone (D ⋙ ι))) := by
  intro J _ A M _ _ L ι adj hff D c hc
  -- Counit is an isomorphism because ι is fully faithful
  have hcounit_iso : ∀ a : A, IsIso (adj.counit.app a) := fun a => by
    let s : a ⟶ L.obj (ι.obj a) := hff.preimage (adj.unit.app (ι.obj a))
    have h1 : s ≫ adj.counit.app a = 𝟙 a := by
      apply hff.map_injective
      dsimp only [s]
      rw [ι.map_comp, hff.map_preimage, ι.map_id]
      exact adj.right_triangle_components a
    have h2 : adj.counit.app a ≫ s = 𝟙 (L.obj (ι.obj a)) := by
      apply (adj.homEquiv (ι.obj a) (L.obj (ι.obj a))).injective
      rw [adj.homEquiv_unit, adj.homEquiv_unit]
      dsimp only [s]
      simp only [ι.map_comp, hff.map_preimage, ← Category.assoc, adj.right_triangle_components,
        Category.id_comp, ι.map_id]
      exact (Category.comp_id _).symm
    exact ⟨⟨s, h2, h1⟩⟩
  have hinv_eq : ∀ a : A, ι.map (@inv _ _ _ _ (adj.counit.app a) (hcounit_iso a)) =
      adj.unit.app (ι.obj a) := by
    intro a
    letI : IsIso (adj.counit.app a) := hcounit_iso a
    calc ι.map (inv (adj.counit.app a))
        = 𝟙 (ι.obj a) ≫ ι.map (inv (adj.counit.app a)) := (Category.id_comp _).symm
      _ = (adj.unit.app (ι.obj a) ≫ ι.map (adj.counit.app a)) ≫ ι.map (inv (adj.counit.app a)) := by
          rw [adj.right_triangle_components a]
      _ = adj.unit.app (ι.obj a) ≫ ι.map (adj.counit.app a ≫ inv (adj.counit.app a)) := by
          rw [Category.assoc, ← ι.map_comp]
      _ = adj.unit.app (ι.obj a) := by simp
  let legA : ∀ j : J, D.obj j ⟶ L.obj c.pt := fun j =>
    @inv _ _ _ _ (adj.counit.app (D.obj j)) (hcounit_iso (D.obj j)) ≫ L.map (c.leg j)
  let cA : RawCocone D :=
    { pt := L.obj c.pt
      leg := legA
      w := fun {j k} u => by
        letI : IsIso (adj.counit.app (D.obj j)) := hcounit_iso (D.obj j)
        letI : IsIso (adj.counit.app (D.obj k)) := hcounit_iso (D.obj k)
        have hnat : L.map (ι.map (D.map u)) ≫ adj.counit.app (D.obj k) =
            adj.counit.app (D.obj j) ≫ D.map u := adj.counit.naturality (D.map u)
        have hnat' : D.map u ≫ inv (adj.counit.app (D.obj k)) =
            inv (adj.counit.app (D.obj j)) ≫ L.map (ι.map (D.map u)) := by
          rw [IsIso.comp_inv_eq, Category.assoc, hnat, IsIso.inv_hom_id_assoc]
        dsimp only [legA]
        rw [← Category.assoc, hnat', Category.assoc, ← L.map_comp]
        have := c.w u
        dsimp only [Functor.comp_map] at this
        rw [this] }
  have hleg_eq : ∀ j : J, ι.map (cA.leg j) = c.leg j ≫ adj.unit.app c.pt := by
    intro j
    dsimp only [cA, legA]
    rw [ι.map_comp, hinv_eq]
    exact (adj.unit.naturality (c.leg j)).symm
  have hcA_colim : IsColim cA := by
    intro c'
    let cm : RawCocone (D ⋙ ι) :=
      { pt := ι.obj c'.pt
        leg := fun j => ι.map (c'.leg j)
        w := fun u => by dsimp only [Functor.comp_map]; rw [← ι.map_comp, c'.w u] }
    rcases hc cm with ⟨k, hk, hk_uniq⟩
    refine ⟨(adj.homEquiv c.pt c'.pt).symm k, ?_, ?_⟩
    · intro j
      apply hff.map_injective
      rw [ι.map_comp, hleg_eq, Category.assoc]
      have hunit : adj.unit.app c.pt ≫ ι.map ((adj.homEquiv c.pt c'.pt).symm k) = k :=
        (adj.homEquiv_unit c.pt c'.pt _).symm.trans (Equiv.apply_symm_apply _ k)
      rw [hunit, hk j]
    · intro g hg
      apply (adj.homEquiv c.pt c'.pt).injective
      simp only [Equiv.apply_symm_apply]
      apply hk_uniq
      intro j
      rw [adj.homEquiv_unit, ← Category.assoc, ← hleg_eq, ← ι.map_comp, hg j]
  refine ⟨cA, rfl, hcA_colim, fun hη => ?_⟩
  letI : IsIso (adj.unit.app c.pt) := hη
  intro c'
  rcases hc c' with ⟨k, hk, hk_uniq⟩
  refine ⟨inv (adj.unit.app c.pt) ≫ k, ?_, ?_⟩
  · intro j
    dsimp only
    rw [hleg_eq, Category.assoc, IsIso.hom_inv_id_assoc, hk j]
  · intro g hg
    have : adj.unit.app c.pt ≫ g = k := by
      apply hk_uniq
      intro j
      rw [← Category.assoc, ← hleg_eq, hg j]
    rw [← this, IsIso.inv_hom_id_assoc]

private lemma factToQ_apply (n : ℕ) (k : ℤ) :
    factToQ n (k : ZMod (n + 1).factorial) =
      QuotientAddGroup.mk ((k : ℚ) / ((n + 1).factorial : ℚ)) :=
  ZMod.lift_coe _ _ k

private lemma factStep_apply (n : ℕ) (k : ℤ) :
    factStep n (k : ZMod (n + 1).factorial) = (((n + 2 : ℤ) * k : ℤ) : ZMod (n + 2).factorial) :=
  (ZMod.lift_coe _ _ k).trans (by push_cast; rfl)

private lemma counterexample_part :
    (∀ n : ℕ, OMA.S_mo_428239.IsReduced (ZMod (n + 1).factorial)) ∧
    IsDivisible QModZ ∧
    Nontrivial QModZ ∧
    (∀ n : ℕ, (factToQ (n + 1)).comp (factStep n) = factToQ n) ∧
    (∀ (A : Type 0) [AddCommGroup A] (f : ∀ n : ℕ, ZMod (n + 1).factorial →+ A),
      (∀ n, (f (n + 1)).comp (factStep n) = f n) →
      ∃! h : QModZ →+ A, ∀ n, h.comp (factToQ n) = f n) ∧
    (∀ (A : Type 0) [AddCommGroup A], OMA.S_mo_428239.IsReduced A →
      ∀ (f : ∀ n : ℕ, ZMod (n + 1).factorial →+ A),
      (∀ n, (f (n + 1)).comp (factStep n) = f n) → ∀ n, f n = 0) := by
  have hred : ∀ n : ℕ, OMA.S_mo_428239.IsReduced (ZMod (n + 1).factorial) := by
    intro n H hdiv
    rw [eq_bot_iff]
    intro x hx
    rcases hdiv (n + 1).factorial (Nat.factorial_pos (n + 1)) x hx with ⟨y, _, hy⟩
    rw [← hy, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
  have hdiv : IsDivisible QModZ := by
    intro m hm x
    induction x using QuotientAddGroup.induction_on with | H q =>
    refine ⟨QuotientAddGroup.mk (q / (m : ℚ)), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm']
  have hnontriv : Nontrivial QModZ := by
    refine ⟨⟨QuotientAddGroup.mk (1 / 2 : ℚ), 0, ?_⟩⟩
    intro h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h
    rcases h with ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    have h2 : (2 * k : ℤ) = (1 : ℤ) := by
      have : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hcompat : ∀ n : ℕ, (factToQ (n + 1)).comp (factStep n) = factToQ n := by
    intro n
    apply AddMonoidHom.ext
    intro x
    rcases ZMod.intCast_surjective x with ⟨k, rfl⟩
    change factToQ (n + 1) (factStep n (k : ZMod (n + 1).factorial)) =
      factToQ n (k : ZMod (n + 1).factorial)
    rw [factStep_apply, factToQ_apply, factToQ_apply]
    congr 1
    have hd : ((n + 2).factorial : ℚ) = ((n + 2 : ℕ) : ℚ) * ((n + 1).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ (n + 1)
    have h1 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + 1)).ne'
    rw [hd]; push_cast; field_simp [h1, h2]
  have hstep_iter : ∀ (A : Type 0) [AddCommGroup A] (f : ∀ n : ℕ, ZMod (n + 1).factorial →+ A),
      (∀ n, (f (n + 1)).comp (factStep n) = f n) →
      ∀ (a b : ℕ), a ≤ b → ∀ k : ℤ,
        f b ((k * ((b + 1).factorial / (a + 1).factorial : ℕ) : ℤ) : ZMod (b + 1).factorial) =
        f a (k : ZMod (a + 1).factorial) := by
    intro A _ f hf a b hab
    induction hab with
    | refl =>
      intro k
      have : (a + 1).factorial / (a + 1).factorial = 1 :=
        Nat.div_self (Nat.factorial_pos (a + 1))
      simp [this]
    | @step m hm ih =>
      intro k
      have hdvd : (a + 1).factorial ∣ (m + 1).factorial :=
        Nat.factorial_dvd_factorial (Nat.succ_le_succ hm)
      have hdiv_eq : (m + 2).factorial / (a + 1).factorial =
          (m + 2) * ((m + 1).factorial / (a + 1).factorial) := by
        rw [Nat.factorial_succ (m + 1), Nat.mul_div_assoc (m + 2) hdvd]
      have h1 := congrArg (fun g : ZMod (m + 1).factorial →+ A =>
        g ((k * ((m + 1).factorial / (a + 1).factorial : ℕ) : ℤ) : ZMod (m + 1).factorial)) (hf m)
      change f (m + 1) (factStep m _) = f m _ at h1
      rw [factStep_apply] at h1
      have h2 : ((m + 2 : ℤ) * (k * ((m + 1).factorial / (a + 1).factorial : ℕ) : ℤ)) =
          k * ((m + 2).factorial / (a + 1).factorial : ℕ) := by
        rw [hdiv_eq]; push_cast; ring
      rw [h2] at h1
      exact h1.trans (ih k)
  have huniv : ∀ (A : Type 0) [AddCommGroup A] (f : ∀ n : ℕ, ZMod (n + 1).factorial →+ A),
      (∀ n, (f (n + 1)).comp (factStep n) = f n) →
      ∃! h : QModZ →+ A, ∀ n, h.comp (factToQ n) = f n := by
    intro A _ f hf
    let raw : ℚ → A := fun q =>
      f (q.den - 1) ((q.num * ((q.den).factorial / q.den : ℕ) : ℤ) : ZMod (q.den - 1 + 1).factorial)
    have hraw_eq : ∀ (q : ℚ) (n : ℕ) (k : ℤ), q = (k : ℚ) / ((n + 1).factorial : ℚ) →
        raw q = f n (k : ZMod (n + 1).factorial) := by
      intro q n k hq
      have hden_pos : 0 < q.den := q.pos
      have hden_eq : q.den - 1 + 1 = q.den := Nat.sub_add_cancel hden_pos
      have hq' : (q.num : ℚ) * ((n + 1).factorial : ℚ) = (k : ℚ) * (q.den : ℚ) := by
        have h1 : (q.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
        have h2 : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + 1)).ne'
        rw [← Rat.num_div_den q] at hq
        field_simp [h1, h2] at hq
        linarith
      have hq_int : q.num * ((n + 1).factorial : ℤ) = k * (q.den : ℤ) := by exact_mod_cast hq'
      let m := max (q.den - 1) n
      have h1 := hstep_iter A f hf (q.den - 1) m (le_max_left _ _)
        (q.num * ((q.den).factorial / q.den : ℕ))
      have h2 := hstep_iter A f hf n m (le_max_right _ _) k
      change f (q.den - 1) _ = f n _
      rw [← h1, ← h2]
      congr 1; congr 1
      have hd1 : q.den ∣ (q.den).factorial := Nat.dvd_factorial hden_pos le_rfl
      have hd2 : (q.den).factorial ∣ (m + 1).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hd3 : (n + 1).factorial ∣ (m + 1).factorial :=
        Nat.factorial_dvd_factorial (Nat.succ_le_succ (le_max_right _ _))
      have hcast : ((q.num * ((q.den).factorial / q.den : ℕ) *
            ((m + 1).factorial / (q.den - 1 + 1).factorial : ℕ) : ℤ) : ℚ) =
          ((k * ((m + 1).factorial / (n + 1).factorial : ℕ) : ℤ) : ℚ) := by
        rw [hden_eq]
        have he1 : (((q.den).factorial / q.den : ℕ) : ℚ) = ((q.den).factorial : ℚ) / (q.den : ℚ) :=
          Nat.cast_div hd1 (by exact_mod_cast hden_pos.ne')
        have he2 : (((m + 1).factorial / (q.den).factorial : ℕ) : ℚ) =
            ((m + 1).factorial : ℚ) / ((q.den).factorial : ℚ) :=
          Nat.cast_div hd2 (by exact_mod_cast (Nat.factorial_pos q.den).ne')
        have he3 : (((m + 1).factorial / (n + 1).factorial : ℕ) : ℚ) =
            ((m + 1).factorial : ℚ) / ((n + 1).factorial : ℚ) :=
          Nat.cast_div hd3 (by exact_mod_cast (Nat.factorial_pos (n + 1)).ne')
        simp only [Int.cast_mul, Int.cast_natCast, he1, he2, he3]
        have hn1 : (q.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
        have hn2 : ((q.den).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q.den).ne'
        have hn3 : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + 1)).ne'
        field_simp [hn1, hn2, hn3]
        linarith
      exact_mod_cast hcast
    let hQ : ℚ →+ A :=
      { toFun := raw
        map_zero' := by
          have := hraw_eq 0 0 0 (by simp)
          exact this.trans (by rw [Int.cast_zero, map_zero])
        map_add' := fun q₁ q₂ => by
          let m := max q₁.den q₂.den
          have hd1 : q₁.den ∣ (m + 1).factorial :=
            Nat.dvd_factorial q₁.pos (by omega)
          have hd2 : q₂.den ∣ (m + 1).factorial :=
            Nat.dvd_factorial q₂.pos (by omega)
          let k₁ : ℤ := q₁.num * ((m + 1).factorial / q₁.den : ℕ)
          let k₂ : ℤ := q₂.num * ((m + 1).factorial / q₂.den : ℕ)
          have hq₁ : q₁ = (k₁ : ℚ) / ((m + 1).factorial : ℚ) := by
            have he : (((m + 1).factorial / q₁.den : ℕ) : ℚ) =
                ((m + 1).factorial : ℚ) / (q₁.den : ℚ) :=
              Nat.cast_div hd1 (by exact_mod_cast q₁.pos.ne')
            have hn : ((m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m + 1)).ne'
            have hdn : (q₁.den : ℚ) ≠ 0 := by exact_mod_cast q₁.pos.ne'
            dsimp only [k₁]; rw [Int.cast_mul, Int.cast_natCast, he]
            conv_lhs => rw [← Rat.num_div_den q₁]
            field_simp [hn, hdn]
          have hq₂ : q₂ = (k₂ : ℚ) / ((m + 1).factorial : ℚ) := by
            have he : (((m + 1).factorial / q₂.den : ℕ) : ℚ) =
                ((m + 1).factorial : ℚ) / (q₂.den : ℚ) :=
              Nat.cast_div hd2 (by exact_mod_cast q₂.pos.ne')
            have hn : ((m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m + 1)).ne'
            have hdn : (q₂.den : ℚ) ≠ 0 := by exact_mod_cast q₂.pos.ne'
            dsimp only [k₂]; rw [Int.cast_mul, Int.cast_natCast, he]
            conv_lhs => rw [← Rat.num_div_den q₂]
            field_simp [hn, hdn]
          have hsum : q₁ + q₂ = ((k₁ + k₂ : ℤ) : ℚ) / ((m + 1).factorial : ℚ) := by
            rw [hq₁, hq₂]; push_cast; ring
          rw [hraw_eq (q₁ + q₂) m (k₁ + k₂) hsum, hraw_eq q₁ m k₁ hq₁, hraw_eq q₂ m k₂ hq₂,
            Int.cast_add, map_add] }
    have hker : AddSubgroup.zmultiples (1 : ℚ) ≤ hQ.ker := by
      rw [AddSubgroup.zmultiples_le]
      change raw 1 = 0
      have := hraw_eq 1 0 1 (by norm_num)
      rw [this]
      have : (1 : ZMod (0 + 1).factorial) = 0 := by decide
      rw [Int.cast_one, this, map_zero]
    let h : QModZ →+ A := QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) hQ hker
    refine ⟨h, ?_, ?_⟩
    · intro n; apply AddMonoidHom.ext; intro x
      rcases ZMod.intCast_surjective x with ⟨k, rfl⟩
      change h (factToQ n (k : ZMod (n + 1).factorial)) = f n (k : ZMod (n + 1).factorial)
      rw [factToQ_apply]
      exact hraw_eq _ n k rfl
    · intro h' hh'
      apply AddMonoidHom.ext; intro z
      induction z using QuotientAddGroup.induction_on with | H q =>
      have hden_pos : 0 < q.den := q.pos
      have hd : q.den ∣ (q.den).factorial := Nat.dvd_factorial hden_pos le_rfl
      let k : ℤ := q.num * ((q.den).factorial / q.den : ℕ)
      have hq : q = (k : ℚ) / ((q.den - 1 + 1).factorial : ℚ) := by
        rw [Nat.sub_add_cancel hden_pos]
        have he : (((q.den).factorial / q.den : ℕ) : ℚ) = ((q.den).factorial : ℚ) / (q.den : ℚ) :=
          Nat.cast_div hd (by exact_mod_cast hden_pos.ne')
        have hn : ((q.den).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q.den).ne'
        have hdn : (q.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
        dsimp only [k]; rw [Int.cast_mul, Int.cast_natCast, he]
        conv_lhs => rw [← Rat.num_div_den q]
        field_simp [hn, hdn]
      have h1 := congrArg (fun g : ZMod (q.den - 1 + 1).factorial →+ A =>
        g (k : ZMod (q.den - 1 + 1).factorial)) (hh' (q.den - 1))
      change h' (factToQ (q.den - 1) _) = f (q.den - 1) _ at h1
      rw [factToQ_apply, ← hq] at h1
      exact h1
  have hvanish : ∀ (A : Type 0) [AddCommGroup A], OMA.S_mo_428239.IsReduced A →
      ∀ (f : ∀ n : ℕ, ZMod (n + 1).factorial →+ A),
      (∀ n, (f (n + 1)).comp (factStep n) = f n) → ∀ n, f n = 0 := by
    intro A _ hA f hf n
    rcases huniv A f hf with ⟨h, hh, _⟩
    have hrange_div : ∀ (m : ℕ), 0 < m → ∀ x ∈ h.range, ∃ y ∈ h.range, m • y = x := by
      rintro m hm _ ⟨q, rfl⟩
      rcases hdiv m hm q with ⟨q', hq'⟩
      exact ⟨h q', ⟨q', rfl⟩, by rw [← map_nsmul, hq']⟩
    have hbot : h.range = ⊥ := hA h.range hrange_div
    have hzero : h = 0 := by
      apply AddMonoidHom.ext; intro q
      have : h q ∈ (⊥ : AddSubgroup A) := hbot ▸ ⟨q, rfl⟩
      exact this
    rw [← hh n, hzero]; rfl
  exact ⟨hred, hdiv, hnontriv, hcompat, huniv, hvanish⟩

theorem OMA.solution : type_of% @OMA.S_mo_428239.main :=
  ⟨full_colim_part, refl_colim_part, counterexample_part⟩
