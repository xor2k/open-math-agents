import OMAStatements.S_mo_338131

open OMA.S_mo_338131

private lemma completed_ext {p : ℕ} {x y : CompletedCohomology p}
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

private lemma naive_ext {p : ℕ} {x y : NaiveColimit p}
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

private def diagonalClass (p : ℕ) : CompletedCohomology p where
  val := fun s k => ((p ^ k : ℕ) : ZMod (p ^ s))
  compat := fun s k => by
    simp only [projMod, map_natCast]
  finiteLevel := fun s =>
    ⟨s, fun k hk => (ZMod.natCast_eq_zero_iff (p ^ k) (p ^ s)).mpr (pow_dvd_pow p hk)⟩

private lemma part1 (p : ℕ) : Function.Injective (naiveToCompleted p) := by
  intro x y h
  apply naive_ext
  exact congrArg CompletedCohomology.val h

private lemma part2 (p : ℕ) (hp : Nat.Prime p) :
    ∃ x : CompletedCohomology p, ∀ r : ℕ, ∀ y : NaiveColimit p,
      naiveToCompleted p y ≠ smulCompleted p (p ^ r) x := by
  refine ⟨diagonalClass p, ?_⟩
  intro r y hEq
  rcases y.uniformLevel with ⟨m, hm⟩
  have hval := congrFun (congrFun (congrArg CompletedCohomology.val hEq) (m + r + 1)) m
  have hzero : y.val (m + r + 1) m = 0 := hm (m + r + 1) m (le_refl m)
  change y.val (m + r + 1) m =
      ((p ^ r : ℕ) : ZMod (p ^ (m + r + 1))) * ((p ^ m : ℕ) : ZMod (p ^ (m + r + 1))) at hval
  rw [hzero] at hval
  have hmul :
      ((p ^ r : ℕ) : ZMod (p ^ (m + r + 1))) * ((p ^ m : ℕ) : ZMod (p ^ (m + r + 1))) =
        ((p ^ (r + m) : ℕ) : ZMod (p ^ (m + r + 1))) := by
    rw [← Nat.cast_mul, ← pow_add]
  rw [hmul] at hval
  have hdvd : p ^ (m + r + 1) ∣ p ^ (r + m) :=
    (ZMod.natCast_eq_zero_iff (p ^ (r + m)) (p ^ (m + r + 1))).mp hval.symm
  have hle : p ^ (m + r + 1) ≤ p ^ (r + m) :=
    Nat.le_of_dvd (pow_pos hp.pos (r + m)) hdvd
  have hlt : p ^ (r + m) < p ^ (m + r + 1) :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

private lemma part3 (p : ℕ) (hp : Nat.Prime p) (x : CompletedCohomology p)
    (hx : smulCompleted p p x = zeroCompleted p) : x = zeroCompleted p := by
  apply completed_ext
  funext s k
  have h1 := congrFun (congrFun (congrArg CompletedCohomology.val hx) (s + 1)) k
  change ((p : ℕ) : ZMod (p ^ (s + 1))) * x.val (s + 1) k = 0 at h1
  haveI : NeZero (p ^ (s + 1)) := ⟨Nat.pos_iff_ne_zero.mp (pow_pos hp.pos (s + 1))⟩
  have hcast : ((x.val (s + 1) k).val : ZMod (p ^ (s + 1))) = x.val (s + 1) k :=
    ZMod.natCast_zmod_val (x.val (s + 1) k)
  rw [← hcast, ← Nat.cast_mul] at h1
  have hdvd1 : p ^ (s + 1) ∣ p * (x.val (s + 1) k).val :=
    (ZMod.natCast_eq_zero_iff (p * (x.val (s + 1) k).val) (p ^ (s + 1))).mp h1
  have hdvd2 : p * p ^ s ∣ p * (x.val (s + 1) k).val := by
    simpa [pow_succ'] using hdvd1
  have hdvd : p ^ s ∣ (x.val (s + 1) k).val :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd2
  have hcompat := x.compat s k
  rw [← hcompat, ← hcast]
  simp only [projMod, map_natCast]
  exact (ZMod.natCast_eq_zero_iff (x.val (s + 1) k).val (p ^ s)).mpr hdvd

private lemma part4 (H K : Type) [Group H] [Fintype H] [Field K] :
    HasEquivariantNormRetraction H K ↔ (Fintype.card H : K) ≠ 0 := by
  classical
  constructor
  · rintro ⟨φ, hinv, hnorm⟩ hcard0
    let δ : H → K := fun x => if x = 1 then 1 else 0
    have hsum : normVec H K = ∑ h : H, regAct h δ := by
      funext x
      simp only [normVec, Finset.sum_apply, regAct, δ]
      have hiff : ∀ h : H, (h⁻¹ * x = 1) ↔ h = x := fun h => by
        constructor
        · intro hx
          have := congrArg (h * ·) hx
          simpa [mul_assoc] using this.symm
        · rintro rfl
          simp
      simp only [hiff]
      simp
    have h1 : (1 : K) = 0 := by
      calc
        (1 : K) = φ (normVec H K) := hnorm.symm
        _ = φ (∑ h : H, regAct h δ) := by rw [hsum]
        _ = ∑ h : H, φ (regAct h δ) := map_sum φ _ _
        _ = ∑ _h : H, φ δ := by
          refine Finset.sum_congr rfl ?_
          intro h _
          exact hinv h δ
        _ = (Fintype.card H : K) * φ δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 0 := by rw [hcard0, zero_mul]
    exact one_ne_zero h1
  · intro hcard
    let φ : (H → K) →ₗ[K] K :=
      { toFun := fun f => (Fintype.card H : K)⁻¹ * ∑ x : H, f x
        map_add' := fun f g => by
          simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
        map_smul' := fun c f => by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
          ring }
    refine ⟨φ, ?_, ?_⟩
    · intro h f
      change (Fintype.card H : K)⁻¹ * ∑ x : H, f (h⁻¹ * x) =
        (Fintype.card H : K)⁻¹ * ∑ x : H, f x
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) (fun x => f (h⁻¹ * x)) (fun x => f x)
        (fun _ => rfl)
    · change (Fintype.card H : K)⁻¹ * ∑ _x : H, (1 : K) = 1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard]

theorem OMA.solution : type_of% @OMA.S_mo_338131.main :=
  ⟨part1, part2, part3, part4⟩
