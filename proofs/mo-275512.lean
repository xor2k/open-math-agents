import OMAStatements.S_mo_275512

namespace OMA.H275512
open OMA.S_mo_275512 Module

private lemma fr (d : Fin 3 → ℕ) (i : Fin 3) :
    finrank ℂ (VertexSpace d i) = d i := finrank_fin_fun ℂ

private def maps {fork : Bool} {X Y : Rep fork}
    (p : VertexSpace X.dim 0 →ₗ[ℂ] VertexSpace Y.dim 0)
    (q : VertexSpace X.dim 1 →ₗ[ℂ] VertexSpace Y.dim 1)
    (r : VertexSpace X.dim 2 →ₗ[ℂ] VertexSpace Y.dim 2) : VertexHom X Y
  | 0 => p
  | 1 => q
  | 2 => r

private lemma projection_data {V : Type*} [AddCommGroup V] [Module ℂ V]
    {L Q : Submodule ℂ V} (h : IsCompl L Q) (hL : L ≠ ⊥) (hT : L ≠ ⊤) :
    (L.projection Q h).comp (L.projection Q h) = L.projection Q h ∧
      L.projection Q h ≠ 0 ∧ L.projection Q h ≠ LinearMap.id := by
  refine ⟨LinearMap.ext fun v => Submodule.projection_apply_of_mem_left h
    (Submodule.projection_apply_mem h v), ?_, ?_⟩
  · intro hn
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    have e := LinearMap.congr_fun hn v
    rw [Submodule.projection_apply_of_mem_left h hv, LinearMap.zero_apply] at e
    exact hv0 e
  · intro hn
    apply hT
    rw [eq_top_iff]
    intro v _
    have e := LinearMap.congr_fun hn v
    change L.projection Q h v = v at e
    rw [← e]
    exact Submodule.projection_apply_mem h v

private lemma preserves {V : Type*} [AddCommGroup V] [Module ℂ V]
    {L Q S : Submodule ℂ V} (h : IsCompl L Q)
    (hs : L ≤ S ∨ S ≤ Q) (v : V) (hv : v ∈ S) : L.projection Q h v ∈ S := by
  rcases hs with hs | hs
  · exact hs (Submodule.projection_apply_mem h v)
  · rw [show L.projection Q h v = 0 from
      Submodule.projection_apply_right h ⟨v, hs hv⟩]
    exact S.zero_mem

private lemma two_subspaces {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hd : 1 < finrank ℂ V) (S K : Submodule ℂ V) :
    ∃ p : V →ₗ[ℂ] V, p.comp p = p ∧ p ≠ 0 ∧ p ≠ LinearMap.id ∧
      (∀ v ∈ S, p v ∈ S) ∧ (∀ v ∈ K, p v ∈ K) := by
  have line (v : V) (hv : v ≠ 0) : ℂ ∙ v ≠ ⊥ ∧ ℂ ∙ v ≠ ⊤ := by
    refine ⟨fun h => hv (by
      have hm : v ∈ (⊥ : Submodule ℂ V) := h ▸ Submodule.subset_span (Set.mem_singleton v)
      simpa only [Submodule.mem_bot] using hm), fun ht => ?_⟩
    have e : finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton hv
    rw [ht, finrank_top] at e
    omega
  suffices ∃ L Q : Submodule ℂ V, IsCompl L Q ∧ L ≠ ⊥ ∧ L ≠ ⊤ ∧
      (L ≤ S ∨ S ≤ Q) ∧ (L ≤ K ∨ K ≤ Q) by
    obtain ⟨L, Q, h, hL, hT, hs, hk⟩ := this
    obtain ⟨hi, h0, h1⟩ := projection_data h hL hT
    exact ⟨L.projection Q h, hi, h0, h1, preserves h hs, preserves h hk⟩
  by_cases h : Disjoint S K
  · by_cases hs : S ≠ ⊥ ∧ S ≠ ⊤
    · obtain ⟨Q, hKQ, hQS⟩ := h.symm.exists_isCompl
      exact ⟨S, Q, hQS.symm, hs.1, hs.2, Or.inl le_rfl, Or.inr hKQ⟩
    by_cases hk : K ≠ ⊥ ∧ K ≠ ⊤
    · obtain ⟨Q, hSQ, hQK⟩ := h.exists_isCompl
      exact ⟨K, Q, hQK.symm, hk.1, hk.2, Or.inr hSQ, Or.inl le_rfl⟩
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (M := V) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (ℂ ∙ v)
    have bounds (P : Submodule ℂ V) (hp : ¬ (P ≠ ⊥ ∧ P ≠ ⊤)) :
        ℂ ∙ v ≤ P ∨ P ≤ Q := by
      by_cases hP : P = ⊥
      · exact Or.inr (hP ▸ bot_le)
      · have : P = ⊤ := Classical.not_not.mp (fun hT => hp ⟨hP, hT⟩)
        exact Or.inl (this ▸ le_top)
    exact ⟨ℂ ∙ v, Q, hQ, (line v hv).1, (line v hv).2, bounds S hs, bounds K hk⟩
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun he => h (disjoint_iff.mpr he))
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (ℂ ∙ v)
    exact ⟨ℂ ∙ v, Q, hQ, (line v hv0).1, (line v hv0).2,
      Or.inl (Submodule.span_le.mpr (by simpa using hv.1)),
      Or.inl (Submodule.span_le.mpr (by simpa using hv.2))⟩

private abbrev A (X : Rep false) :
    VertexSpace X.dim 0 →ₗ[ℂ] VertexSpace X.dim 1 := X.arrow 0

private abbrev B (X : Rep false) :
    VertexSpace X.dim 1 →ₗ[ℂ] VertexSpace X.dim 2 := X.arrow 1

private lemma split_chain {X : Rep false} (hX : IsIndecomposable X)
    (p : VertexSpace X.dim 0 →ₗ[ℂ] VertexSpace X.dim 0)
    (q : VertexSpace X.dim 1 →ₗ[ℂ] VertexSpace X.dim 1)
    (r : VertexSpace X.dim 2 →ₗ[ℂ] VertexSpace X.dim 2)
    (ha : ∀ v, A X (p v) = q (A X v)) (hb : ∀ v, B X (q v) = r (B X v))
    (hp : p.comp p = p) (hq : q.comp q = q) (hr : r.comp r = r) :
    (p = 0 ∧ q = 0 ∧ r = 0) ∨ (p = LinearMap.id ∧ q = LinearMap.id ∧ r = LinearMap.id) := by
  have hd : difference X X (maps p q r) = 0 := by
    funext e
    apply LinearMap.ext
    intro v
    fin_cases e
    · exact sub_eq_zero.mpr (ha v)
    · exact sub_eq_zero.mpr (hb v)
  have hi : ∀ i, (maps (X := X) (Y := X) p q r i).comp (maps p q r i) = maps p q r i := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  rcases hX.2 _ hd hi with h | h
  · exact Or.inl ⟨h 0, h 1, h 2⟩
  · exact Or.inr ⟨h 0, h 1, h 2⟩

private lemma endpoints {X : Rep false} (hX : IsIndecomposable X) (hmid : X.dim 1 ≠ 0) :
    Function.Injective (A X) ∧ Function.Surjective (B X) := by
  have : Nontrivial (VertexSpace X.dim 1) :=
    Module.nontrivial_of_finrank_pos (by rw [fr]; omega)
  have mid : (0 : VertexSpace X.dim 1 →ₗ[ℂ] VertexSpace X.dim 1) ≠ LinearMap.id := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : VertexSpace X.dim 1)
    exact hv (LinearMap.congr_fun h v).symm
  constructor
  · rw [← LinearMap.ker_eq_bot]
    by_contra hk
    let L := LinearMap.ker (A X)
    obtain ⟨Q, h⟩ := Submodule.exists_isCompl L
    let p := L.projection Q h
    have hp : p.comp p = p := LinearMap.ext fun v =>
      Submodule.projection_apply_of_mem_left h (Submodule.projection_apply_mem h v)
    rcases split_chain hX p 0 0
      (fun v => LinearMap.mem_ker.mp (Submodule.projection_apply_mem h v))
      (by simp) hp (by simp) (by simp) with hz | hi
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
      have e := LinearMap.congr_fun hz.1 v
      change L.projection Q h v = 0 at e
      rw [Submodule.projection_apply_of_mem_left h hv] at e
      exact hv0 e
    · exact mid hi.2.1
  · rw [← LinearMap.range_eq_top]
    by_contra hk
    let Q := LinearMap.range (B X)
    obtain ⟨L, h⟩ := Submodule.exists_isCompl Q
    have hL : L ≠ ⊥ := fun h0 => hk (by
      have ht := h.sup_eq_top
      rwa [h0, sup_bot_eq] at ht)
    let r := L.projection Q h.symm
    have hr : r.comp r = r := LinearMap.ext fun v =>
      Submodule.projection_apply_of_mem_left h.symm (Submodule.projection_apply_mem h.symm v)
    rcases split_chain hX 0 0 r (by simp)
      (fun v => by
        rw [LinearMap.zero_apply, map_zero]
        exact (Submodule.projection_apply_right h.symm ⟨B X v, ⟨v, rfl⟩⟩).symm)
      (by simp) (by simp) hr with hz | hi
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
      have e := LinearMap.congr_fun hz.2.2 v
      change L.projection Q h.symm v = 0 at e
      rw [Submodule.projection_apply_of_mem_left h.symm hv] at e
      exact hv0 e
    · exact mid hi.2.1

private lemma dim_bound {X : Rep false} (hX : IsIndecomposable X) :
    ∀ i, X.dim i ≤ 1 := by
  by_cases hmid : X.dim 1 = 0
  · have : Subsingleton (VertexSpace X.dim 1) := Module.finrank_zero_iff.mp (by rw [fr, hmid])
    have ha : A X = 0 := Subsingleton.elim _ _
    have hb : B X = 0 := LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
    have aux (i : Fin 3) (hd : 1 < X.dim i) :
        ∃ p : VertexSpace X.dim i →ₗ[ℂ] VertexSpace X.dim i,
          p.comp p = p ∧ p ≠ 0 ∧ p ≠ LinearMap.id := by
      obtain ⟨p, hp, hn, hi, _, _⟩ := two_subspaces
        (V := VertexSpace X.dim i) (by rwa [fr]) ⊥ ⊥
      exact ⟨p, hp, hn, hi⟩
    intro i
    fin_cases i
    · by_contra! h
      obtain ⟨p, hp, hn, hi⟩ := aux 0 h
      rcases split_chain hX p 0 0 (by simp [ha]) (by simp) hp (by simp) (by simp) with hz | H
      · exact hn hz.1
      · exact hi H.1
    · exact hmid.le.trans (by decide)
    · by_contra! h
      obtain ⟨r, hr, hn, hi⟩ := aux 2 h
      rcases split_chain hX 0 0 r (by simp) (by simp [hb]) (by simp) (by simp) hr with hz | H
      · exact hn hz.2.2
      · exact hi H.2.2
  · obtain ⟨ha, hb⟩ := endpoints hX hmid
    have h1 : X.dim 1 ≤ 1 := by
      by_contra! hd
      obtain ⟨q, hq, hn, hi, hS, hK⟩ := two_subspaces (V := VertexSpace X.dim 1)
        (by rwa [fr]) (LinearMap.range (A X)) (LinearMap.ker (B X))
      obtain ⟨l, hl⟩ := (A X).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
      obtain ⟨s, hs⟩ := (B X).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)
      let p := l.comp (q.comp (A X))
      let r := (B X).comp (q.comp s)
      have hA (v) : A X (p v) = q (A X v) := by
        obtain ⟨w, hw⟩ := hS (A X v) (LinearMap.mem_range_self _ v)
        change A X w = q (A X v) at hw
        change A X (l (q (A X v))) = q (A X v)
        rw [← hw]
        exact congrArg (A X) (LinearMap.congr_fun hl w)
      have hB (v) : B X (q v) = r (B X v) := by
        have hks : v - s (B X v) ∈ LinearMap.ker (B X) := by
          rw [LinearMap.mem_ker, map_sub]
          exact sub_eq_zero.mpr (LinearMap.congr_fun hs (B X v)).symm
        have e := LinearMap.mem_ker.mp (hK _ hks)
        rw [map_sub, map_sub] at e
        exact sub_eq_zero.mp e
      have hp : p.comp p = p := by
        apply LinearMap.ext
        intro v
        apply ha
        change A X (p (p v)) = A X (p v)
        rw [hA, hA]
        exact LinearMap.congr_fun hq (A X v)
      have hr : r.comp r = r := by
        apply LinearMap.ext
        intro w
        obtain ⟨v, rfl⟩ := hb w
        change r (r (B X v)) = r (B X v)
        rw [← hB, ← hB]
        exact congrArg (B X) (LinearMap.congr_fun hq v)
      rcases split_chain hX p q r hA hB hp hq hr with hz | H
      · exact hn hz.2.1
      · exact hi H.2.1
    have h0 := LinearMap.finrank_le_finrank_of_injective ha
    have h2 := LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot_of_inverse
        ((B X).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)).choose_spec))
    rw [fr, fr] at h0 h2
    intro i
    fin_cases i
    · exact h0.trans h1
    · exact h1
    · exact h2.trans h1

private lemma same_arrow {V V' W W' : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
    (a : V →ₗ[ℂ] W) (b : V' →ₗ[ℂ] W') (f : V ≃ₗ[ℂ] V')
    (hd : finrank ℂ W = finrank ℂ W')
    (h : finrank ℂ V = 0 ∨ finrank ℂ W = 0 ∨ (Function.Bijective a ∧ Function.Bijective b)) :
    ∃ g : W ≃ₗ[ℂ] W', ∀ v, b (f v) = g (a v) := by
  rcases h with h | h | ⟨ha, hb⟩
  · refine ⟨LinearEquiv.ofFinrankEq _ _ hd, fun v => ?_⟩
    rw [finrank_zero_iff_forall_zero.mp h v]
    simp
  · have h' : finrank ℂ W' = 0 := hd.symm.trans h
    refine ⟨LinearEquiv.ofFinrankEq _ _ hd, fun v => ?_⟩
    exact (finrank_zero_iff_forall_zero.mp h' _).trans (finrank_zero_iff_forall_zero.mp h' _).symm
  · refine ⟨(LinearEquiv.ofBijective a ha).symm.trans
      (f.trans (LinearEquiv.ofBijective b hb)), fun v => ?_⟩
    simp

private lemma iso_chain (X Y : Rep false) (hx : IsIndecomposable X) (hy : IsIndecomposable Y)
    (h0 : X.dim 0 = Y.dim 0) (h1 : X.dim 1 = Y.dim 1) (h2 : X.dim 2 = Y.dim 2) :
    IsIso X Y := by
  have bx := dim_bound hx
  have by' := dim_bound hy
  let f : VertexSpace X.dim 0 ≃ₗ[ℂ] VertexSpace Y.dim 0 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [fr, fr, h0])
  obtain ⟨g, hg⟩ := same_arrow (A X) (A Y) f (by rw [fr, fr, h1]) (by
    rw [fr, fr]
    by_cases h : X.dim 0 = 0
    · exact Or.inl h
    by_cases k : X.dim 1 = 0
    · exact Or.inr (Or.inl k)
    right; right
    have e : X.dim 0 = X.dim 1 := by have := bx 0; have := bx 1; omega
    have ax := (endpoints hx k).1
    have ay := (endpoints hy (h1 ▸ k)).1
    exact ⟨⟨ax, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [fr, fr, e])).mp ax⟩, ⟨ay, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [fr, fr, ← h0, ← h1, e])).mp ay⟩⟩)
  obtain ⟨p, hp⟩ := same_arrow (B X) (B Y) g (by rw [fr, fr, h2]) (by
    rw [fr, fr]
    by_cases k : X.dim 1 = 0
    · exact Or.inl k
    by_cases h : X.dim 2 = 0
    · exact Or.inr (Or.inl h)
    right; right
    have e : X.dim 1 = X.dim 2 := by have := bx 1; have := bx 2; omega
    have ax := (endpoints hx k).2
    have ay := (endpoints hy (h1 ▸ k)).2
    exact ⟨⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [fr, fr, e])).mpr ax, ax⟩, ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [fr, fr, ← h1, ← h2, e])).mpr ay, ay⟩⟩)
  let equiv : ∀ i, VertexSpace X.dim i ≃ₗ[ℂ] VertexSpace Y.dim i
    | 0 => f
    | 1 => g
    | 2 => p
  refine ⟨equiv, fun e v => ?_⟩
  fin_cases e
  · exact hg v
  · exact hp v

private abbrev Extreme (a : ℕ) : Prop := a = 0 ∨ a = 3

private abbrev Good (a b c : ℕ) : Prop :=
  ¬ (Extreme a ∧ Extreme b) ∧ ¬ (Extreme a ∧ Extreme c) ∧ ¬ (Extreme b ∧ Extreme c)

private def total {fork : Bool} (T : BasicTilting fork) (i : Fin 3) : ℕ :=
  (T.part 0).dim i + (T.part 1).dim i + (T.part 2).dim i

private lemma total_le (T : BasicTilting false) (i : Fin 3) : total T i ≤ 3 := by
  have a := dim_bound (T.indecomposable 0) i
  have b := dim_bound (T.indecomposable 1) i
  have c := dim_bound (T.indecomposable 2) i
  unfold total
  omega

private lemma good_total (T : BasicTilting false) : Good (total T 0) (total T 1) (total T 2) := by
  have bd (j i : Fin 3) := dim_bound (T.indecomposable j) i
  have ne (i j : Fin 3) (h : i ≠ j) :
      ¬ ((T.part i).dim 0 = (T.part j).dim 0 ∧
        (T.part i).dim 1 = (T.part j).dim 1 ∧ (T.part i).dim 2 = (T.part j).dim 2) :=
    fun e => T.distinct i j h (iso_chain _ _ (T.indecomposable i) (T.indecomposable j) e.1 e.2.1 e.2.2)
  have col (i : Fin 3) (h : Extreme (total T i)) :
      (T.part 0).dim i = (T.part 1).dim i ∧ (T.part 1).dim i = (T.part 2).dim i := by
    have a := bd 0 i
    have b := bd 1 i
    have c := bd 2 i
    unfold total at h
    rcases h with h | h <;> omega
  have n01 := ne 0 1 (by decide)
  have n02 := ne 0 2 (by decide)
  have n12 := ne 1 2 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h, k⟩
    obtain ⟨h₀, h₁⟩ := col 0 h
    obtain ⟨k₀, k₁⟩ := col 1 k
    have a := bd 0 2
    have b := bd 1 2
    have c := bd 2 2
    omega
  · rintro ⟨h, k⟩
    obtain ⟨h₀, h₁⟩ := col 0 h
    obtain ⟨k₀, k₁⟩ := col 2 k
    have a := bd 0 1
    have b := bd 1 1
    have c := bd 2 1
    omega
  · rintro ⟨h, k⟩
    obtain ⟨h₀, h₁⟩ := col 1 h
    obtain ⟨k₀, k₁⟩ := col 2 k
    have a := bd 0 0
    have b := bd 1 0
    have c := bd 2 0
    omega

private lemma finite_bound : ∀ a b c d e f : Fin 4,
    Good a.val b.val c.val → Good d.val e.val f.val →
    (a.val : ℤ) * e.val + (b.val : ℤ) * f.val -
      ((a.val : ℤ) * d.val + (b.val : ℤ) * e.val + (c.val : ℤ) * f.val) ≠ 5 := by
  decide +kernel

private lemma chain_bound (T U : BasicTilting false) : euler T U ≠ 5 := by
  have he : euler T U =
      (total T 0 : ℤ) * total U 1 + (total T 1 : ℤ) * total U 2 -
      ((total T 0 : ℤ) * total U 0 + (total T 1 : ℤ) * total U 1 +
        (total T 2 : ℤ) * total U 2) := by
    simp only [euler, total, Fin.sum_univ_two, Fin.sum_univ_three, Nat.cast_add]
    rfl
  rw [he]
  exact finite_bound
    ⟨total T 0, Nat.lt_succ_of_le (total_le T 0)⟩
    ⟨total T 1, Nat.lt_succ_of_le (total_le T 1)⟩
    ⟨total T 2, Nat.lt_succ_of_le (total_le T 2)⟩
    ⟨total U 0, Nat.lt_succ_of_le (total_le U 0)⟩
    ⟨total U 1, Nat.lt_succ_of_le (total_le U 1)⟩
    ⟨total U 2, Nat.lt_succ_of_le (total_le U 2)⟩
    (good_total T) (good_total U)

private def forkRep (a b c : ℕ) (l : (Fin a → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    (r : (Fin c → ℂ) →ₗ[ℂ] (Fin b → ℂ)) : Rep true where
  dim := ![a, b, c]
  arrow
    | 0 => l
    | 1 => r

private abbrev S0 : Rep true := forkRep 1 0 0 0 0
private abbrev S1 : Rep true := forkRep 0 1 0 0 0
private abbrev S2 : Rep true := forkRep 0 0 1 0 0
private abbrev P0 : Rep true := forkRep 1 1 0 LinearMap.id 0
private abbrev P2 : Rep true := forkRep 0 1 1 0 LinearMap.id
private abbrev I1 : Rep true := forkRep 1 1 1 LinearMap.id LinearMap.id

private abbrev leftArrow (X : Rep true) :
    VertexSpace X.dim 0 →ₗ[ℂ] VertexSpace X.dim 1 := X.arrow 0

private abbrev rightArrow (X : Rep true) :
    VertexSpace X.dim 2 →ₗ[ℂ] VertexSpace X.dim 1 := X.arrow 1

private lemma zero_vertex {d : Fin 3 → ℕ} {i : Fin 3} (h : d i = 0)
    (v : VertexSpace d i) : v = 0 :=
  finrank_zero_iff_forall_zero.mp ((fr d i).trans h) v

private lemma rank_one_idem {d : Fin 3 → ℕ} {i : Fin 3} (h : d i = 1)
    (f : VertexSpace d i →ₗ[ℂ] VertexSpace d i) (hf : f.comp f = f) :
    f = 0 ∨ f = LinearMap.id := by
  obtain ⟨c, hc, hu⟩ := f.existsUnique_eq_smul_id_of_finrank_eq_one ((fr d i).trans h)
  have he : c * c = c := hu _ (by
    calc
      f = f.comp f := hf.symm
      _ = (c * c) • LinearMap.id := by
        rw [hc]
        simp [LinearMap.comp_smul, smul_smul])
  have hz : c * (c - 1) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl (by simp [hc, h0])
  · exact Or.inr (by simp [hc, sub_eq_zero.mp h1])

private lemma simple (X : Rep true) (i : Fin 3) (h : X.dim i = 1)
    (hz : ∀ j, j ≠ i → X.dim j = 0) : IsIndecomposable X := by
  refine ⟨⟨i, by omega⟩, fun f _ hf => ?_⟩
  have aux (j : Fin 3) (hj : j ≠ i) : Subsingleton (VertexSpace X.dim j) :=
    Module.finrank_zero_iff.mp ((fr X.dim j).trans (hz j hj))
  rcases rank_one_idem h (f i) (hf i) with h0 | h1
  · left
    intro j
    by_cases hj : j = i
    · subst j
      exact h0
    · have := aux j hj
      exact Subsingleton.elim _ _
  · right
    intro j
    by_cases hj : j = i
    · subst j
      exact h1
    · have := aux j hj
      exact Subsingleton.elim _ _

private lemma central (X : Rep true) (h : X.dim 1 = 1)
    (hl : Function.Injective (leftArrow X)) (hr : Function.Injective (rightArrow X)) :
    IsIndecomposable X := by
  refine ⟨⟨1, by omega⟩, fun f hd hi => ?_⟩
  have a (v : VertexSpace X.dim 0) : leftArrow X (f 0 v) = f 1 (leftArrow X v) :=
    sub_eq_zero.mp (LinearMap.congr_fun (congr_fun hd 0) v)
  have b (v : VertexSpace X.dim 2) : rightArrow X (f 2 v) = f 1 (rightArrow X v) :=
    sub_eq_zero.mp (LinearMap.congr_fun (congr_fun hd 1) v)
  rcases rank_one_idem h (f 1) (hi 1) with e | e
  · left
    intro i
    fin_cases i
    · change f 0 = 0
      exact LinearMap.ext fun v => hl (by simpa only [e, LinearMap.zero_apply, map_zero] using a v)
    · exact e
    · change f 2 = 0
      exact LinearMap.ext fun v => hr (by simpa only [e, LinearMap.zero_apply, map_zero] using b v)
  · right
    intro i
    fin_cases i
    · change f 0 = LinearMap.id
      exact LinearMap.ext fun v => hl (by simpa only [e, LinearMap.id_apply] using a v)
    · exact e
    · change f 2 = LinearMap.id
      exact LinearMap.ext fun v => hr (by simpa only [e, LinearMap.id_apply] using b v)

private lemma empty_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d : Fin 3 → ℕ} {i : Fin 3} (h : d i = 0) (g : VertexSpace d i →ₗ[ℂ] V) :
    Function.Injective g := fun x y _ => (zero_vertex h x).trans (zero_vertex h y).symm

private lemma empty_surjective {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d : Fin 3 → ℕ} {i : Fin 3} (h : d i = 0) (g : V →ₗ[ℂ] VertexSpace d i) :
    Function.Surjective g := fun v => ⟨0, (map_zero g).trans (zero_vertex h v).symm⟩


private abbrev leftHom {X Y : Rep true} (g : ArrowHom X Y) :
    VertexSpace X.dim 0 →ₗ[ℂ] VertexSpace Y.dim 1 := g 0

private abbrev rightHom {X Y : Rep true} (g : ArrowHom X Y) :
    VertexSpace X.dim 2 →ₗ[ℂ] VertexSpace Y.dim 1 := g 1

private lemma fork_eq {X Y : Rep true} (g : ArrowHom X Y)
    (p : VertexSpace X.dim 0 →ₗ[ℂ] VertexSpace Y.dim 0)
    (q : VertexSpace X.dim 1 →ₗ[ℂ] VertexSpace Y.dim 1)
    (r : VertexSpace X.dim 2 →ₗ[ℂ] VertexSpace Y.dim 2)
    (a : ∀ v, leftArrow Y (p v) - q (leftArrow X v) = leftHom g v)
    (b : ∀ v, rightArrow Y (r v) - q (rightArrow X v) = rightHom g v) :
    difference X Y (maps p q r) = g := by
  funext e
  apply LinearMap.ext
  intro v
  fin_cases e
  · exact a v
  · exact b v

private lemma rigid_target (X Y : Rep true)
    (ha : Function.Surjective (leftArrow Y)) (hb : Function.Surjective (rightArrow Y)) :
    Function.Surjective (difference X Y) := by
  obtain ⟨l, hl⟩ := (leftArrow Y).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  obtain ⟨r, hr⟩ := (rightArrow Y).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)
  intro g
  refine ⟨maps (l.comp (leftHom g)) 0 (r.comp (rightHom g)), fork_eq g _ _ _ ?_ ?_⟩
  · intro v
    have e : leftArrow Y (l (leftHom g v)) = leftHom g v :=
      LinearMap.congr_fun hl (leftHom g v)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, sub_zero] using e
  · intro v
    have e : rightArrow Y (r (rightHom g v)) = rightHom g v :=
      LinearMap.congr_fun hr (rightHom g v)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, sub_zero] using e

private lemma rigid_S1 (Y : Rep true) : Function.Surjective (difference S1 Y) := by
  intro g
  refine ⟨maps 0 0 0, fork_eq g _ _ _ ?_ ?_⟩
  · intro v
    rw [zero_vertex (d := S1.dim) (i := 0) rfl v]
    simp
  · intro v
    rw [zero_vertex (d := S1.dim) (i := 2) rfl v]
    simp

private lemma rigid_P0 (Y : Rep true) : Function.Surjective (difference P0 Y) := by
  intro g
  let q : VertexSpace P0.dim 1 →ₗ[ℂ] VertexSpace Y.dim 1 := -(leftHom g)
  refine ⟨maps 0 q 0, fork_eq g _ _ _ ?_ ?_⟩
  · intro v
    change leftArrow Y 0 - (-(leftHom g)) v = leftHom g v
    simp
  · intro v
    rw [zero_vertex (d := P0.dim) (i := 2) rfl v]
    simp

private lemma rigid_P2 (Y : Rep true) : Function.Surjective (difference P2 Y) := by
  intro g
  let q : VertexSpace P2.dim 1 →ₗ[ℂ] VertexSpace Y.dim 1 := -(rightHom g)
  refine ⟨maps 0 q 0, fork_eq g _ _ _ ?_ ?_⟩
  · intro v
    rw [zero_vertex (d := P2.dim) (i := 0) rfl v]
    simp
  · intro v
    change rightArrow Y 0 - (-(rightHom g)) v = rightHom g v
    simp

private def code (X : Rep true) : ℕ := X.dim 0 + 2 * X.dim 1 + 4 * X.dim 2

private lemma distinct_parts (p : Fin 3 → Rep true)
    (hp : Function.Injective (fun i => code (p i))) :
    ∀ i j, i ≠ j → ¬ IsIso (p i) (p j) := by
  rintro i j hij ⟨f, _⟩
  have h (k : Fin 3) : (p i).dim k = (p j).dim k := by
    simpa only [fr] using (f k).finrank_eq
  exact hij (hp (by change code (p i) = code (p j); unfold code; rw [h 0, h 1, h 2]))

private def forkT : BasicTilting true where
  part := ![S0, S2, I1]
  indecomposable i := by
    fin_cases i
    · exact simple S0 0 rfl (by intro j; fin_cases j <;> decide)
    · exact simple S2 2 rfl (by intro j; fin_cases j <;> decide)
    · exact central I1 rfl (fun _ _ h => h) (fun _ _ h => h)
  distinct := distinct_parts ![S0, S2, I1] (by
    intro i j
    fin_cases i <;> fin_cases j <;> decide)
  rigid i j := by
    apply rigid_target
    · fin_cases j
      · exact empty_surjective (d := S0.dim) (i := 1) rfl (leftArrow S0)
      · exact empty_surjective (d := S2.dim) (i := 1) rfl (leftArrow S2)
      · exact fun v => ⟨v, rfl⟩
    · fin_cases j
      · exact empty_surjective (d := S0.dim) (i := 1) rfl (rightArrow S0)
      · exact empty_surjective (d := S2.dim) (i := 1) rfl (rightArrow S2)
      · exact fun v => ⟨v, rfl⟩

private def forkU : BasicTilting true where
  part := ![S1, P0, P2]
  indecomposable i := by
    fin_cases i
    · exact simple S1 1 rfl (by intro j; fin_cases j <;> decide)
    · exact central P0 rfl (fun _ _ h => h)
        (empty_injective (d := P0.dim) (i := 2) rfl (rightArrow P0))
    · exact central P2 rfl
        (empty_injective (d := P2.dim) (i := 0) rfl (leftArrow P2)) (fun _ _ h => h)
  distinct := distinct_parts ![S1, P0, P2] (by
    intro i j
    fin_cases i <;> fin_cases j <;> decide)
  rigid i j := by
    fin_cases i
    · exact rigid_S1 _
    · exact rigid_P0 _
    · exact rigid_P2 _

private lemma fork_value : euler forkT forkU = 5 := by
  change (2 : ℤ) * 3 + 2 * 3 - (2 * 1 + 1 * 3 + 2 * 1) = 5
  norm_num

end OMA.H275512

theorem OMA.solution : type_of% @OMA.S_mo_275512.main := by
  open OMA.H275512 in
  refine ⟨⟨forkT, forkU, fork_value⟩, chain_bound, ?_⟩
  rintro ⟨φ, _, hφ⟩
  exact chain_bound (φ forkT) (φ forkU) ((hφ forkT forkU).trans fork_value)
