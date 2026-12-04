import OMAStatements.S_mo_158546

open OMA.S_mo_158546

lemma mo158546_cocycle_one {G M : Type*} [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] {a : G →* MulAut M} {c : G → M}
    (hc : IsCocycle a c) : c 1 = 1 := by
  have h : c 1 = c 1 * c 1 := by simpa using hc.2 1 1
  calc
    c 1 = (c 1)⁻¹ * (c 1 * c 1) := by group
    _ = 1 := by rw [← h, inv_mul_cancel]

lemma mo158546_twist {G M : Type*} [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    {a : G →* MulAut M} {c : G → M} (hc : IsCocycle a c)
    (ha : ∀ t : M, Continuous (fun x : G => a x t)) (t : M) :
    IsCocycle a (fun x => t⁻¹ * c x * a x t) := by
  refine ⟨?_, ?_⟩
  · exact (continuous_of_discreteTopology :
      Continuous (fun p : M × M => t⁻¹ * p.1 * p.2)).comp (hc.1.prodMk (ha t))
  · have hact (x y : G) (z : M) : a (x * y) z = a x (a y z) := by
      rw [map_mul]
      rfl
    intro x y
    dsimp
    rw [hc.2, hact]
    simp only [map_mul, map_inv]
    group

lemma mo158546_descend {G Q M B : Type*}
    [Group G] [Group Q] [Group M] [Group B]
    [TopologicalSpace G] [TopologicalSpace Q] [TopologicalSpace M]
    [TopologicalSpace B] [DiscreteTopology M]
    (q : G →* Q) (hq : Topology.IsQuotientMap q)
    (a : G →* MulAut M) (b : Q →* MulAut B)
    (ι : B →* M) (hi : Function.Injective ι)
    (fixed : ∀ t : M, (∃ u : B, ι u = t) ↔ ∀ n ∈ q.ker, a n t = t)
    (equiv : ∀ (x : G) (u : B), a x (ι u) = ι (b (q x) u))
    (f : G → M) (hf : IsCocycle a f) (hk : ∀ n ∈ q.ker, f n = 1) :
    ∃ d : Q → B, IsCocycle b d ∧ ∀ x, ι (d (q x)) = f x := by
  classical
  have fib (x y : G) (hxy : q x = q y) : f x = f y := by
    have hker : x⁻¹ * y ∈ q.ker := by
      change q (x⁻¹ * y) = 1
      rw [map_mul, map_inv, hxy, inv_mul_cancel]
    calc
      f x = f x * a x (f (x⁻¹ * y)) := by rw [hk _ hker, map_one, mul_one]
      _ = f (x * (x⁻¹ * y)) := (hf.2 _ _).symm
      _ = f y := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hInv (x : G) : ι (Function.invFun ι (f x)) = f x := by
    obtain ⟨u, hu⟩ := (fixed (f x)).mpr (by
      intro n hn
      have hnx : q (n * x) = q x := by
        rw [map_mul, show q n = 1 from hn, one_mul]
      calc
        a n (f x) = f (n * x) := by rw [hf.2, hk n hn, one_mul]
        _ = f x := fib _ _ hnx)
    rw [← hu, Function.leftInverse_invFun hi u]
  have hsurj : Function.Surjective q := hq.surjective
  choose s hs using hsurj
  let d : Q → B := fun y => Function.invFun ι (f (s y))
  have hLift (x : G) : ι (d (q x)) = f x := by
    dsimp [d]
    rw [hInv, fib _ _ (hs (q x))]
  refine ⟨d, ⟨?_, ?_⟩, hLift⟩
  · apply hq.continuous_iff.mpr
    have heq : d ∘ q = Function.invFun ι ∘ f := by
      funext x
      exact hi ((hLift x).trans (hInv x).symm)
    rw [heq]
    exact continuous_of_discreteTopology.comp hf.1
  · intro y z
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨w, rfl⟩ := hq.surjective z
    apply hi
    calc
      ι (d (q x * q w)) = f (x * w) := by rw [← map_mul q, hLift]
      _ = f x * a x (f w) := hf.2 _ _
      _ = ι (d (q x) * b (q x) (d (q w))) := by
        rw [map_mul, ← equiv, hLift, hLift]

theorem OMA.solution : type_of% @OMA.S_mo_158546.main := by
  intro Γ Q A B _ _ _ _ _ _ _ _ _ _ q hq a b ha ι hi fixed equiv V I hI
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact continuous_of_discreteTopology.comp (hd.1.comp hq.continuous)
    · intro x y
      simp only [map_mul, hd.2, ← equiv]
    · intro v
      refine ⟨1, ?_⟩
      intro n hn
      have hqn : q n = 1 := hI v hn
      simp [hqn, mo158546_cocycle_one hd]
  · intro d e hd he
    constructor
    · rintro ⟨t, ht⟩
      have htfix : ∀ n ∈ q.ker, a n t = t := by
        intro n hn
        have hqn : q n = 1 := hn
        have h : 1 = t⁻¹ * a n t := by
          simpa [hqn, mo158546_cocycle_one hd, mo158546_cocycle_one he] using ht n
        calc
          a n t = t * (t⁻¹ * a n t) := by group
          _ = t := by rw [← h, mul_one]
      obtain ⟨u, rfl⟩ := (fixed t).mpr htfix
      refine ⟨u, ?_⟩
      intro y
      obtain ⟨x, rfl⟩ := hq.surjective y
      apply hi
      simpa only [map_mul, map_inv, ← equiv] using ht x
    · rintro ⟨u, hu⟩
      refine ⟨ι u, ?_⟩
      intro x
      simpa only [map_mul, map_inv, equiv] using congrArg ι (hu (q x))
  · intro c hc
    constructor
    · rintro ⟨d, hd, t, ht⟩
      refine ⟨t, ?_⟩
      intro n hn
      have hqn : q n = 1 := hn
      have h : 1 = t⁻¹ * c n * a n t := by
        simpa [hqn, mo158546_cocycle_one hd] using ht n
      calc
        c n = t * (t⁻¹ * c n * a n t) * (a n t)⁻¹ := by group
        _ = t * (a n t)⁻¹ := by rw [← h, mul_one]
    · rintro ⟨t, ht⟩
      let f : Γ → A := fun x => t⁻¹ * c x * a x t
      have hf : IsCocycle a f := mo158546_twist hc ha t
      have hk : ∀ n ∈ q.ker, f n = 1 := by
        intro n hn
        dsimp [f]
        rw [ht n hn]
        group
      obtain ⟨d, hd, hLift⟩ := mo158546_descend q hq a b ι hi fixed equiv f hf hk
      exact ⟨d, hd, t, hLift⟩
