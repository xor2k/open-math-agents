import OMAStatements.S_mo_87155

open OMA.S_mo_87155 Polynomial Filter

namespace OMA_Helpers

noncomputable def generic : PrimeSpectrum R :=
  ⟨RingHom.ker axis, RingHom.ker_isPrime _⟩

lemma vy : v ∈ y.asIdeal := by
  change eval 0 (X : ℚ[X]) = 0
  simp

lemma vg : v ∉ generic.asIdeal := by
  exact X_ne_zero

lemma below : generic < y := by
  refine lt_of_le_not_ge ?_ (fun h => vg (h vy))
  intro r hr
  change axis r = 0 at hr
  change eval 0 (axis r) = 0
  rw [hr, eval_zero]

lemma classify (p : PrimeSpectrum R) (hp : p < y) : p = generic := by
  have hk : RingHom.ker axis ≤ p.asIdeal := by
    intro r hr
    change r.val.1 = 0 at hr
    have he : ∀ᶠ n in atTop, r.val.2 n = r.val.1.eval 0 := r.property
    rw [hr, eval_zero] at he
    let s : R := ⟨(1, fun n => if r.val.2 n = 0 then 1 else 0), by
      change ∀ᶠ n in atTop, (if r.val.2 n = 0 then 1 else 0) = (1 : ℚ[X]).eval 0
      filter_upwards [he] with n hn
      simp [hn]⟩
    have hz : r * s = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · change r.val.1 * 1 = 0
        rw [hr, zero_mul]
      · funext n
        change r.val.2 n * (if r.val.2 n = 0 then 1 else 0) = 0
        split <;> simp [*]
    refine (p.isPrime.mem_or_mem (hz ▸ p.asIdeal.zero_mem : r * s ∈ p.asIdeal)).resolve_right ?_
    intro hs
    have h : eval 0 (1 : ℚ[X]) = 0 := hp.le hs
    simp at h
  have sur : Function.Surjective axis := by
    intro f
    exact ⟨⟨(f, fun _ => f.eval 0), Eventually.of_forall fun _ => rfl⟩, rfl⟩
  have hm := Ideal.map_isPrime_of_surjective sur hk
  have hy : RingHom.ker axis ≤ y.asIdeal := hk.trans hp.le
  have hn := Ideal.map_isPrime_of_surjective sur hy
  have hb : p.asIdeal.map axis = ⊥ := by
    by_contra h
    have e := (hm.isMaximal h).eq_of_le hn.ne_top (Ideal.map_mono (f := axis) hp.le)
    apply hp.ne
    apply PrimeSpectrum.ext
    have ee := congrArg (Ideal.comap axis) e
    rwa [Ideal.comap_map_of_surjective' axis sur, sup_eq_left.mpr hk,
      Ideal.comap_map_of_surjective' axis sur, sup_eq_left.mpr hy] at ee
  apply PrimeSpectrum.ext
  apply le_antisymm _ hk
  intro r hr
  have h : axis r ∈ p.asIdeal.map axis := Ideal.mem_map_of_mem axis hr
  rw [hb] at h
  exact h

def coord (n : ℕ) : R →+* ℚ where
  toFun r := r.val.2 n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def point (n : ℕ) : ClosedPart :=
  ⟨⟨RingHom.ker (coord n), RingHom.ker_isPrime _⟩, rfl⟩

lemma distinct (n : ℕ) : (point n).val ≠ y := by
  let r : R := ⟨(0, fun i => if i = n then 1 else 0), by
    change ∀ᶠ i in atTop, (if i = n then 1 else 0) = (0 : ℚ[X]).eval 0
    filter_upwards [eventually_gt_atTop n] with i hi
    simp [hi.ne']⟩
  intro h
  have hr : r ∈ y.asIdeal := eval_zero
  rw [← h] at hr
  change (if n = n then (1 : ℚ) else 0) = 0 at hr
  simp at hr

lemma vanish (f : Sections ClosedPart (fun p => p.val)) (p : ClosedPart) :
    f.val p = 0 := by
  by_cases h : p.val = y
  · obtain ⟨r, hr, hc⟩ := f.property.1 p
    change r ∉ p.val.asIdeal at hr
    rw [h] at hr
    have he : ∀ᶠ n in atTop, r.val.2 n = r.val.1.eval 0 := r.property
    obtain ⟨n, hn⟩ := he.exists
    have hn' : r ∉ (point n).val.asIdeal := by
      change r.val.2 n ≠ 0
      rw [hn]
      exact hr
    exact (hc (point n) hn').symm.trans (f.property.2 _ (distinct n))
  exact f.property.2 p h

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_87155.main := by
  refine ⟨RingHom.ker_isMaximal_of_surjective origin ?_, ⟨generic, below, classify⟩, ?_⟩
  · intro a
    refine ⟨⟨(C a, fun _ => a), by simp [ringOfPairs]⟩, ?_⟩
    exact eval_C
  have single : ∀ p : ClosedPart, p.val ≤ y → p.val = y := by
    intro p hp
    by_contra h
    have e := classify p.val (lt_of_le_of_ne hp h)
    exact vg (e ▸ p.property)
  refine ⟨single, ⟨?_⟩, ?_⟩
  · intro f g
    apply Subtype.ext
    funext p
    exact (vanish f p).trans (vanish g p).symm
  · let c : ZMod 2 → Sections LocalPart (fun p => p.val.val) := fun a =>
      ⟨fun _ => a, fun p => ⟨1, p.val.val.isPrime.one_notMem, fun _ _ => rfl⟩,
        fun p h => (h (single p.val p.property)).elim⟩
    let o : LocalPart := ⟨⟨y, vy⟩, le_rfl⟩
    refine ⟨c 0, c 1, fun h => ?_⟩
    exact zero_ne_one (α := ZMod 2) (congrArg (fun f => f.val o) h)
