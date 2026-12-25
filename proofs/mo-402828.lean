import OMAStatements.S_mo_402828

/-!
# Logification universal property and pointed vs unpointed pre-log structures

Source: https://mathoverflow.net/questions/402828
Credit: @Kay0k1

Proof of the universal property of the associated log structure (pushout M +_{alpha^(-1)(R^x)} R^x)
and the unit-preimage bijection when adjoining an absorbing zero on any nontrivial commutative ring.
-/

private def logRel {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R)
    (p q : M × Rˣ) : Prop :=
  ∃ (v₁ v₂ : M), IsUnit (α v₁) ∧ IsUnit (α v₂) ∧
    p.1 * v₁ = q.1 * v₂ ∧
    (p.2 : R) * α v₂ = (q.2 : R) * α v₁

private def logSetoid {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) :
    Setoid (M × Rˣ) where
  r := logRel α
  iseqv :=
    { refl := fun p => ⟨1, 1, by simp, by simp, by simp, by simp⟩
      symm := by
        rintro p q ⟨v₁, v₂, hv₁, hv₂, hm, hr⟩
        exact ⟨v₂, v₁, hv₂, hv₁, hm.symm, hr.symm⟩
      trans := by
        rintro p q s ⟨v₁, v₂, hv₁, hv₂, hm1, hr1⟩ ⟨w₁, w₂, hw₁, hw₂, hm2, hr2⟩
        refine ⟨v₁ * w₁, v₂ * w₂, ?_, ?_, ?_, ?_⟩
        · rw [map_mul]; exact hv₁.mul hw₁
        · rw [map_mul]; exact hv₂.mul hw₂
        · calc
            p.1 * (v₁ * w₁) = (p.1 * v₁) * w₁ := by rw [mul_assoc]
            _ = (q.1 * v₂) * w₁ := by rw [hm1]
            _ = (q.1 * w₁) * v₂ := by rw [mul_assoc, mul_assoc, mul_comm v₂ w₁]
            _ = (s.1 * w₂) * v₂ := by rw [hm2]
            _ = s.1 * (v₂ * w₂) := by rw [mul_assoc, mul_comm w₂ v₂]
        · rw [map_mul, map_mul]
          calc
            (p.2 : R) * (α v₂ * α w₂) = ((p.2 : R) * α v₂) * α w₂ := by ring
            _ = ((q.2 : R) * α v₁) * α w₂ := by rw [hr1]
            _ = ((q.2 : R) * α w₂) * α v₁ := by ring
            _ = ((s.2 : R) * α w₁) * α v₁ := by rw [hr2]
            _ = (s.2 : R) * (α v₁ * α w₁) := by ring }

private def logMul {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) :
    Quotient (logSetoid α) → Quotient (logSetoid α) → Quotient (logSetoid α) :=
  Quotient.lift₂ (fun p q => Quotient.mk (logSetoid α) (p.1 * q.1, p.2 * q.2)) <| by
    rintro p₁ q₁ p₂ q₂ ⟨v₁, v₂, hv₁, hv₂, hm1, hr1⟩ ⟨w₁, w₂, hw₁, hw₂, hm2, hr2⟩
    apply Quotient.sound
    refine ⟨v₁ * w₁, v₂ * w₂, ?_, ?_, ?_, ?_⟩
    · rw [map_mul]; exact hv₁.mul hw₁
    · rw [map_mul]; exact hv₂.mul hw₂
    · calc
        p₁.1 * q₁.1 * (v₁ * w₁) = (p₁.1 * v₁) * (q₁.1 * w₁) := by ac_rfl
        _ = (p₂.1 * v₂) * (q₂.1 * w₂) := by rw [hm1, hm2]
        _ = p₂.1 * q₂.1 * (v₂ * w₂) := by ac_rfl
    · rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
      calc
        (p₁.2 : R) * (q₁.2 : R) * (α v₂ * α w₂)
            = ((p₁.2 : R) * α v₂) * ((q₁.2 : R) * α w₂) := by ring
        _ = ((p₂.2 : R) * α v₁) * ((q₂.2 : R) * α w₁) := by rw [hr1, hr2]
        _ = (p₂.2 : R) * (q₂.2 : R) * (α v₁ * α w₁) := by ring

private def logCommMonoid {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) :
    CommMonoid (Quotient (logSetoid α)) where
  mul := logMul α
  one := Quotient.mk (logSetoid α) (1, 1)
  mul_assoc a b c := by
    induction a using Quotient.ind with
    | _ p =>
      induction b using Quotient.ind with
      | _ q =>
        induction c using Quotient.ind with
        | _ s =>
          show Quotient.mk (logSetoid α) (p.1 * q.1 * s.1, p.2 * q.2 * s.2) =
               Quotient.mk (logSetoid α) (p.1 * (q.1 * s.1), p.2 * (q.2 * s.2))
          congr 1; ext <;> simp [mul_assoc]
  one_mul a := by
    induction a using Quotient.ind with
    | _ p =>
      show Quotient.mk (logSetoid α) (1 * p.1, 1 * p.2) = Quotient.mk (logSetoid α) p
      congr 1; ext <;> simp
  mul_one a := by
    induction a using Quotient.ind with
    | _ p =>
      show Quotient.mk (logSetoid α) (p.1 * 1, p.2 * 1) = Quotient.mk (logSetoid α) p
      congr 1; ext <;> simp
  mul_comm a b := by
    induction a using Quotient.ind with
    | _ p =>
      induction b using Quotient.ind with
      | _ q =>
        show Quotient.mk (logSetoid α) (p.1 * q.1, p.2 * q.2) =
             Quotient.mk (logSetoid α) (q.1 * p.1, q.2 * p.2)
        congr 1; ext <;> simp [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_402828.main := by
  constructor
  · intro R M _ _ α
    letI : CommMonoid (Quotient (logSetoid α)) := logCommMonoid α
    let αa : Quotient (logSetoid α) →* R :=
      { toFun := Quotient.lift (fun p => α p.1 * (p.2 : R)) <| by
          rintro p q ⟨v₁, v₂, hv₁, hv₂, hm, hr⟩
          have h1 : α p.1 * α v₁ = α q.1 * α v₂ := by
            rw [← map_mul, ← map_mul, hm]
          have hmul : (α p.1 * (p.2 : R)) * (α v₁ * α v₂) =
              (α q.1 * (q.2 : R)) * (α v₁ * α v₂) := by
            calc
              (α p.1 * (p.2 : R)) * (α v₁ * α v₂)
                  = (α p.1 * α v₁) * ((p.2 : R) * α v₂) := by ring
              _ = (α q.1 * α v₂) * ((q.2 : R) * α v₁) := by rw [h1, hr]
              _ = (α q.1 * (q.2 : R)) * (α v₁ * α v₂) := by ring
          exact (hv₁.mul hv₂).mul_right_cancel hmul
        map_one' := by
          show α 1 * ((1 : Rˣ) : R) = 1
          simp
        map_mul' := by
          intro a b
          induction a using Quotient.ind with
          | _ p =>
            induction b using Quotient.ind with
            | _ q =>
              show α (p.1 * q.1) * ((p.2 * q.2 : Rˣ) : R) =
                   (α p.1 * (p.2 : R)) * (α q.1 * (q.2 : R))
              rw [map_mul, Units.val_mul]
              ring }
    let ι : M →* Quotient (logSetoid α) :=
      { toFun := fun m => Quotient.mk (logSetoid α) (m, 1)
        map_one' := rfl
        map_mul' := fun m₁ m₂ => by
          show Quotient.mk (logSetoid α) (m₁ * m₂, 1) =
               Quotient.mk (logSetoid α) (m₁ * m₂, 1 * 1)
          simp }
    refine ⟨Quotient (logSetoid α), inferInstance, αa, ι, ?_, ?_, ?_⟩
    · intro r
      refine ⟨Quotient.mk (logSetoid α) (1, r), ?_, ?_⟩
      · show α 1 * (r : R) = (r : R); simp
      · intro x hx
        induction x using Quotient.ind with
        | _ p =>
          have hval : α p.1 * (p.2 : R) = (r : R) := hx
          have hunit : IsUnit (α p.1) := by
            have h1 : α p.1 = (r : R) * ((p.2⁻¹ : Rˣ) : R) := by
              calc
                α p.1 = α p.1 * (p.2 : R) * ((p.2⁻¹ : Rˣ) : R) := by
                  rw [mul_assoc, Units.mul_inv, mul_one]
                _ = (r : R) * ((p.2⁻¹ : Rˣ) : R) := by rw [hval]
            rw [h1]
            exact r.isUnit.mul p.2⁻¹.isUnit
          apply Quotient.sound
          refine ⟨1, p.1, by simp, hunit, by simp, ?_⟩
          rw [mul_comm, hval, map_one, mul_one]
    · ext m
      show α m * ((1 : Rˣ) : R) = α m
      simp
    · intro N _ β hβ f hf
      have liftUnit : ∀ r : Rˣ, ∃ n : N, β n = (r : R) := fun r => (hβ r).exists
      let uN : Rˣ → N := fun r => (liftUnit r).choose
      have huN : ∀ r : Rˣ, β (uN r) = (r : R) := fun r => (liftUnit r).choose_spec
      have huN_uniq : ∀ (r : Rˣ) (n : N), β n = (r : R) → n = uN r := fun r n hn =>
        (hβ r).unique hn (huN r)
      have huN_one : uN 1 = 1 := (huN_uniq 1 1 (by simp)).symm
      have huN_mul : ∀ r₁ r₂ : Rˣ, uN (r₁ * r₂) = uN r₁ * uN r₂ := fun r₁ r₂ =>
        (huN_uniq (r₁ * r₂) (uN r₁ * uN r₂) (by rw [map_mul, huN, huN, Units.val_mul])).symm
      have f_unit_eq : ∀ v : M, (hv : IsUnit (α v)) → f v = uN hv.unit := fun v hv =>
        huN_uniq hv.unit (f v) (by
          have hbf : β (f v) = α v := DFunLike.congr_fun hf v
          rw [hbf]; exact hv.unit_spec.symm)
      let g : Quotient (logSetoid α) →* N :=
        { toFun := Quotient.lift (fun p => f p.1 * uN p.2) <| by
            rintro p q ⟨v₁, v₂, hv₁, hv₂, hm, hr⟩
            have hrel_u : p.2 * hv₂.unit = q.2 * hv₁.unit := by
              ext
              simpa [hv₁.unit_spec, hv₂.unit_spec] using hr
            have h1 : f p.1 * f v₁ = f q.1 * f v₂ := by
              rw [← map_mul, ← map_mul, hm]
            have h2 : uN p.2 * uN hv₂.unit = uN q.2 * uN hv₁.unit := by
              rw [← huN_mul, ← huN_mul, hrel_u]
            have hmul : (f p.1 * uN p.2) * (uN hv₁.unit * uN hv₂.unit) =
                (f q.1 * uN q.2) * (uN hv₁.unit * uN hv₂.unit) := by
              calc
                (f p.1 * uN p.2) * (uN hv₁.unit * uN hv₂.unit)
                    = (f p.1 * uN hv₁.unit) * (uN p.2 * uN hv₂.unit) := by ac_rfl
                _ = (f p.1 * f v₁) * (uN p.2 * uN hv₂.unit) := by rw [← f_unit_eq v₁ hv₁]
                _ = (f q.1 * f v₂) * (uN q.2 * uN hv₁.unit) := by rw [h1, h2]
                _ = (f q.1 * uN hv₂.unit) * (uN q.2 * uN hv₁.unit) := by rw [f_unit_eq v₂ hv₂]
                _ = (f q.1 * uN q.2) * (uN hv₁.unit * uN hv₂.unit) := by ac_rfl
            have hcancel : ∀ a b : N, a * (uN hv₁.unit * uN hv₂.unit) =
                b * (uN hv₁.unit * uN hv₂.unit) → a = b := by
              intro a b hab
              have hinv : (uN hv₁.unit * uN hv₂.unit) * uN ((hv₁.unit * hv₂.unit)⁻¹) = 1 := by
                rw [← huN_mul, ← huN_mul, mul_inv_cancel, huN_one]
              calc
                a = a * 1 := (mul_one a).symm
                _ = a * ((uN hv₁.unit * uN hv₂.unit) * uN ((hv₁.unit * hv₂.unit)⁻¹)) := by rw [hinv]
                _ = a * (uN hv₁.unit * uN hv₂.unit) * uN ((hv₁.unit * hv₂.unit)⁻¹) := by ac_rfl
                _ = b * (uN hv₁.unit * uN hv₂.unit) * uN ((hv₁.unit * hv₂.unit)⁻¹) := by rw [hab]
                _ = b * ((uN hv₁.unit * uN hv₂.unit) * uN ((hv₁.unit * hv₂.unit)⁻¹)) := by ac_rfl
                _ = b * 1 := by rw [hinv]
                _ = b := mul_one b
            exact hcancel _ _ hmul
          map_one' := by
            show f 1 * uN 1 = 1
            rw [map_one, huN_one, mul_one]
          map_mul' := by
            intro a b
            induction a using Quotient.ind with
            | _ p =>
              induction b using Quotient.ind with
              | _ q =>
                show f (p.1 * q.1) * uN (p.2 * q.2) = (f p.1 * uN p.2) * (f q.1 * uN q.2)
                rw [map_mul, huN_mul]
                ac_rfl }
      refine ⟨g, ⟨?_, ?_⟩, ?_⟩
      · ext x
        induction x using Quotient.ind with
        | _ p =>
          show β (f p.1 * uN p.2) = α p.1 * (p.2 : R)
          rw [map_mul, show β (f p.1) = α p.1 from DFunLike.congr_fun hf p.1, huN]
      · ext m
        show f m * uN 1 = f m
        rw [huN_one, mul_one]
      · intro g' ⟨hg'β, hg'ι⟩
        ext x
        induction x using Quotient.ind with
        | _ p =>
          have hsplit : Quotient.mk (logSetoid α) p = ι p.1 * Quotient.mk (logSetoid α) (1, p.2) := by
            show Quotient.mk (logSetoid α) p = Quotient.mk (logSetoid α) (p.1 * 1, 1 * p.2)
            congr 1; ext <;> simp
          rw [hsplit, map_mul, map_mul]
          have h1 : g' (ι p.1) = f p.1 := DFunLike.congr_fun hg'ι p.1
          have h2 : g' (Quotient.mk (logSetoid α) (1, p.2)) = uN p.2 :=
            huN_uniq p.2 _ (by
              have hb := DFunLike.congr_fun hg'β (Quotient.mk (logSetoid α) (1, p.2))
              simpa [αa] using hb)
          rw [h1, h2]
          show f p.1 * uN p.2 = (f p.1 * uN 1) * (f 1 * uN p.2)
          rw [huN_one, map_one, mul_one, one_mul]
  · intro R M _ _ _ α
    dsimp only
    have hzero : ¬ IsUnit ((WithZero.lift' α) 0) := by
      rw [map_zero]
      exact not_isUnit_zero
    refine ⟨hzero, ?_, ?_⟩
    · rintro ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ heq
      apply Subtype.ext
      have hc : (m₁ : WithZero M) = (m₂ : WithZero M) := congrArg Subtype.val heq
      exact WithZero.coe_injective hc
    · rintro ⟨x, hx⟩
      cases x with
      | zero => exact (hzero hx).elim
      | coe m =>
        refine ⟨⟨m, by simpa using hx⟩, ?_⟩
        rfl
