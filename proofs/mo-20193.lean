import OMAStatements.S_mo_20193

open OMA.S_mo_20193

private theorem ends {E S : Type} [Fintype E] [Fintype S]
    [DecidableEq E] [DecidableEq S] (p : E → Equiv.Perm S) (u : Word E)
    (s : S) (w : S → ℤ) :
    boundary p (lifted p u s) w = w s - w (dest p u s) := by
  induction u generalizing s with
  | nil => simp [boundary, lifted, dest]
  | cons a u ih =>
    rw [dest]
    have h := ih (step p a s)
    unfold boundary at *
    simp only [lifted, add_mul, Finset.sum_add_distrib]
    rw [h]
    obtain ⟨a, d⟩ := a
    cases d
    · simp [ite_mul, ← Equiv.eq_symm_apply, step]
    · simp [ite_mul, step]

private theorem allSheets {E S : Type} [Fintype S]
    [DecidableEq E] [DecidableEq S] (p : E → Equiv.Perm S) (u : Word E)
    (i : E) (j : S) :
    ∑ s, lifted p u s i j = downstairs u i := by
  induction u with
  | nil => simp [lifted, downstairs]
  | cons a u ih =>
    simp only [lifted, downstairs, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (step p a) (fun s => lifted p u s i j), ih]
    by_cases hi : i = a.1 <;> cases a.2 <;> simp [hi]

private theorem torus (z : TChain) (w : Bool → ℤ) :
    boundary mono z w =
    z none true * (w true - w false) + z none false * (w false - w true) := by
  simp [boundary, Fintype.sum_option, mono]

theorem OMA.solution : type_of% @OMA.S_mo_20193.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E S _ _ _ _ p o t ht
    let c : S → Chain E S := fun s => lifted p (t s) o
    have hc (s : S) (w : S → ℤ) : boundary p (c s) w = w o - w s := by
      rw [show c s = lifted p (t s) o from rfl, ends, ht]
    constructor
    · intro e s w
      change boundary p (loop p c e s) w = 0
      unfold boundary loop
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h := hc s w
      have k := hc (p e s) w
      unfold boundary at h k
      rw [h,k]
      simp [ite_mul]
    · intro z hz i j
      change z i j = ∑ e, ∑ s, z e s * loop p c e s i j
      unfold loop
      simp only [mul_add, Finset.sum_add_distrib]
      have h := hz (fun s => c s i j)
      unfold boundary at h
      rw [h]
      simp [mul_ite]
  · intros
    exact ends _ _ _ _
  · intro u i j
    simpa only [Fintype.sum_bool, add_comm] using allSheets mono u i j
  · intro σ
    have h : σ true ≠ σ false := σ.injective.ne (by decide)
    cases hu : σ true <;> cases hv : σ false <;> simp [hu,hv] at h
    · right
      intro s
      cases s <;> simp [hu,hv,mono]
    · left
      intro s
      cases s <;> simp [hu,hv]
  · intro v w
    rw [torus]
    simp [handles]
  · intro z hz
    have h := hz (fun b => if b then 1 else 0)
    rw [torus] at h
    simp at h
    refine ⟨fun i j => z (some i) j, ⟨z none false, 0, ?_⟩, ?_⟩
    · intro i j
      cases i with
      | none =>
        cases j <;> simp [handles, cap]
        omega
      | some i => simp [handles, cap]
    · rintro v ⟨a,b,hab⟩
      funext i j
      simpa [handles, cap] using (hab (some i) j).symm
  · let v : Bool → Bool → ℤ := fun _ j => if j then 1 else 0
    refine ⟨handles v, ?_, ?_⟩
    · intro w
      rw [torus]
      simp [handles]
    · rintro ⟨a,b,hab⟩
      have h := hab (some false) true
      simp [handles, cap, v] at h
