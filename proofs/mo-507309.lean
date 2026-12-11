import OMAStatements.S_mo_507309

open OMA.S_mo_507309

namespace NormCokernelProof

private theorem class_subsingleton {E : NormData} (P : E.Principal)
    (approx : P.WeakApproximation) (op : E.OpenNormCosets)
    (fin : E.nonsplit.Finite) : Subsingleton P.ClassCokernel := by
  classical
  have split (v : E.Place) (hv : v ∉ E.nonsplit) :
      v ∉ E.ramified ∧ E.residueDegree v = 1 := by
    simpa [NormData.nonsplit] using hv
  have vanish (a : E.LowerIdele) :
      (a : P.ClassCokernel) = 0 := by
    let O (v : E.Place) : Set (E.Lower v) :=
      {b | a.1 v - b ∈ (E.norm v).range}
    obtain ⟨p, hp⟩ := approx fin.toFinset O
      (fun v _ => op v (a.1 v))
      (fun v _ => ⟨a.1 v, by change a.1 v - a.1 v ∈ (E.norm v).range; simp⟩)
    let d : E.LowerIdele := a - p.1
    have local_lift (v : E.Place) :
        ∃ y : E.Upper v, E.norm v y = d.1 v ∧
          (v ∉ E.nonsplit → d.1 v ∈ E.lowerUnit v → y ∈ E.upperUnit v) := by
      by_cases hv : v ∈ E.nonsplit
      · obtain ⟨y, hy⟩ := hp v (fin.mem_toFinset.mpr hv)
        exact ⟨y, hy, fun h => (h hv).elim⟩
      · obtain ⟨hr, hf⟩ := split v hv
        by_cases hu : d.1 v ∈ E.lowerUnit v
        · obtain ⟨y, hyu, hy⟩ := E.unitNorm_split v hr hf _ hu
          exact ⟨y, hy, fun _ _ => hyu⟩
        · obtain ⟨y, hy⟩ := E.localNorm_split v hr hf (d.1 v)
          exact ⟨y, hy, fun _ h => (hu h).elim⟩
    choose y hy hyu using local_lift
    have yfin : {v | y v ∉ E.upperUnit v}.Finite :=
      (fin.union d.2).subset (by
        intro v hv
        by_contra hn
        exact hv (hyu v (fun h => hn (Or.inl h))
          (by by_contra h; exact hn (Or.inr h))))
    have hd : d ∈ E.ideleNorm.range :=
      ⟨⟨y, yfin⟩, Subtype.ext (funext hy)⟩
    apply (QuotientAddGroup.eq_zero_iff a).2
    exact AddSubgroup.mem_sup.mpr ⟨p.1, p.2, d, hd, by dsimp [d]; abel⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (P.lower ⊔ E.ideleNorm.range) x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (P.lower ⊔ E.ideleNorm.range) y
  exact (vanish a).trans (vanish b).symm

private theorem divisor_infinite (E : NormData) (h : E.nonsplit.Infinite) :
    Infinite E.DivisorCokernel := by
  classical
  have hs : (E.nonsplit \ E.ramified).Infinite := h.sdiff E.ramified_finite
  let : Infinite ↥(E.nonsplit \ E.ramified) := hs.to_subtype
  let single (v : E.Place) : Divisor E.Place :=
    ⟨fun w => if w = v then 1 else 0, (Set.finite_singleton v).subset (by
        intro w hw
        by_contra hn
        have hne : w ≠ v := hn
        exact hw (by simp [hne]))⟩
  let q := QuotientAddGroup.mk' (divisorNorm E.residueDegree).range
  apply Infinite.of_injective (fun v : ↥(E.nonsplit \ E.ramified) => q (single v.1))
  intro v w he
  by_contra hne
  have hvw : v.1 ≠ w.1 := fun hh => hne (Subtype.ext hh)
  change q (single v.1) = q (single w.1) at he
  have hz : q (single v.1 - single w.1) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).1 hz
  have hv := congrArg (fun x : Divisor E.Place => x.1 v.1) ha
  change (E.residueDegree v.1 : ℤ) * a.1 v.1 =
    (if v.1 = v.1 then 1 else 0) - (if v.1 = w.1 then 1 else 0) at hv
  simp only [if_neg hvw, sub_zero] at hv
  have habs := congrArg Int.natAbs hv
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hf : E.residueDegree v.1 = 1 :=
    Nat.dvd_one.mp ⟨_, habs.symm⟩
  exact v.2.1.elim v.2.2 (fun hn => hn hf)

private theorem idele_infinite (E : NormData) (h : Infinite E.DivisorCokernel) :
    Infinite E.IdeleCokernel := by
  classical
  have hs : Function.Surjective E.lowerDivisor := by
    intro a
    have hv (v : E.Place) :
        ∃ x : E.Lower v, E.lowerVal v x = a.1 v ∧ (a.1 v = 0 → x = 0) := by
      by_cases hz : a.1 v = 0
      · exact ⟨0, by simp [hz], fun _ => rfl⟩
      · obtain ⟨x, hx⟩ := E.lowerVal_surjective v (a.1 v)
        exact ⟨x, hx, fun hh => (hz hh).elim⟩
    choose x hx hxz using hv
    have hf : {v | x v ∉ E.lowerUnit v}.Finite := a.2.subset (by
      intro v hv hz
      exact hv (hxz v hz ▸ (E.lowerUnit v).zero_mem))
    exact ⟨⟨x, hf⟩, Subtype.ext (funext hx)⟩
  have hc : E.ideleNorm.range ≤ (divisorNorm E.residueDegree).range.comap E.lowerDivisor := by
    rintro _ ⟨a, rfl⟩
    exact ⟨E.upperDivisor a, Subtype.ext (funext fun v => (E.norm_valuation v (a.1 v)).symm)⟩
  let N := (divisorNorm E.residueDegree).range
  let f := QuotientAddGroup.map E.ideleNorm.range N E.lowerDivisor hc
  apply Infinite.of_surjective f
  intro b
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective N b
  obtain ⟨x, hx⟩ := hs a
  exact ⟨QuotientAddGroup.mk' E.ideleNorm.range x, congrArg (QuotientAddGroup.mk' N) hx⟩

private theorem principal_infinite {E : NormData} (P : E.Principal)
    (hc : Finite P.ClassCokernel) (hi : Infinite E.IdeleCokernel) :
    Infinite P.PrincipalCokernel := by
  classical
  apply not_finite_iff_infinite.mp
  intro hp
  let N := E.ideleNorm.range
  let S := P.lower ⊔ N
  let f : P.PrincipalCokernel →+ E.IdeleCokernel :=
    QuotientAddGroup.map P.principalNorm.range N P.lower.subtype (by
      rintro _ ⟨a, rfl⟩
      exact ⟨a.1, rfl⟩)
  let g : E.IdeleCokernel →+ P.ClassCokernel :=
    QuotientAddGroup.map N S (AddMonoidHom.id _) le_sup_right
  have hker : g.ker ≤ f.range := by
    intro x hx
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective N x
    have ha : a ∈ S := (QuotientAddGroup.eq_zero_iff a).mp hx
    obtain ⟨p, hp', n, hn, rfl⟩ := AddSubgroup.mem_sup.mp ha
    refine ⟨QuotientAddGroup.mk' P.principalNorm.range ⟨p, hp'⟩, ?_⟩
    change QuotientAddGroup.mk' N p = QuotientAddGroup.mk' N (p + n)
    rw [map_add, show QuotientAddGroup.mk' N n = 0 from
      (QuotientAddGroup.eq_zero_iff n).mpr hn, add_zero]
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective S x
    exact ⟨QuotientAddGroup.mk' N a, rfl⟩
  choose r hr using hg
  have hsurj : Function.Surjective (fun z : P.PrincipalCokernel × P.ClassCokernel =>
      f z.1 + r z.2) := by
    intro x
    have hx : x - r (g x) ∈ g.ker := by
      change g (x - r (g x)) = 0
      rw [map_sub, hr, sub_self]
    obtain ⟨p, hp'⟩ := hker hx
    exact ⟨(p, g x), by dsimp; rw [hp', sub_add_cancel]⟩
  exact (not_finite_iff_infinite.mpr hi) (Finite.of_surjective _ hsurj)

end NormCokernelProof

theorem OMA.solution : type_of% @OMA.S_mo_507309.main := by
  classical
  intro G _ _ _ E P M hc hcyc
  have h : E.nonsplit.Infinite := by
    intro hf
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    let I := M g
    have hfin : I.extension.nonsplit.Finite :=
      (hf.preimage' (fun v _ => I.finite_fiber v)).subset I.nonsplit_below
    have hs := NormCokernelProof.class_subsingleton I.principal I.approximation I.open_norm hfin
    obtain ⟨e⟩ := hcyc g
    have he : (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) = 1 :=
      e.symm.injective (hs.elim _ _)
    exact hg (congrArg Subtype.val he)
  have hd := NormCokernelProof.divisor_infinite E h
  have hi := NormCokernelProof.idele_infinite E hd
  exact ⟨h, hd, hi, NormCokernelProof.principal_infinite P hc hi⟩
