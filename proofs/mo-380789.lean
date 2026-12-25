import OMAStatements.S_mo_380789

open OMA.S_mo_380789 FirstOrder

universe u

theorem silver (L : FirstOrder.Language.{0, 0}) (P Q N N' M M' : Type u) [L.Structure M] [L.Structure M']
    (F : P → ∀ n : ℕ, L.Formula (Fin n) → (Fin n → N) → Prop)
    (F' : Q → ∀ n : ℕ, L.Formula (Fin n) → (Fin n → N') → Prop)
    (G : Set P) (H : Set Q) (val : N → M) (val' : N' → M') (j : P → Q) (jN : N → N')
    (h1 : IsExt L F G val) (h2 : IsExt L F' H val') (h3 : ∀ p n f t, F p n f t → F' (j p) n f (jN ∘ t))
    (h4 : ∀ p ∈ G, j p ∈ H) : ∃! e : M ↪ₑ[L] M', ∀ t, e (val t) = val' (jN t) := by
  have key : ∀ (n : ℕ) (f : L.Formula (Fin n)) (t : Fin n → N),
      f.Realize (val ∘ t) → f.Realize (val' ∘ (jN ∘ t)) := by
    intro n f t hf
    obtain ⟨p, hp, hF⟩ := (h1.2 n f t).1 hf
    exact (h2.2 n f _).2 ⟨j p, h4 p hp, h3 p n f t hF⟩
  have key' : ∀ (n : ℕ) (f : L.Formula (Fin n)) (t : Fin n → N),
      f.Realize (val' ∘ (jN ∘ t)) ↔ f.Realize (val ∘ t) := by
    intro n f t
    refine ⟨fun h => ?_, key n f t⟩
    by_contra hcon
    have h5 := key n f.not t (Language.Formula.realize_not.2 hcon)
    exact Language.Formula.realize_not.1 h5 h
  choose s hs using h1.1
  have hwd : ∀ t, val' (jN (s (val t))) = val' (jN t) := by
    intro t
    let f : L.Formula (Fin 2) := (Language.Term.var 0).equal (Language.Term.var 1)
    have h5 := key 2 f ![s (val t), t] (by
      rw [Language.Formula.realize_equal]
      exact hs (val t))
    rw [Language.Formula.realize_equal] at h5
    exact h5
  have hfun : ∀ {n : ℕ} (x : Fin n → M), val ∘ (s ∘ x) = x := fun x => funext fun i => hs (x i)
  refine ⟨⟨fun a => val' (jN (s a)), fun n f x => ?_⟩, hwd, fun e he => ?_⟩
  · have h5 := key' n f (s ∘ x)
    rw [hfun] at h5
    exact h5
  · apply Language.ElementaryEmbedding.ext
    intro a
    obtain ⟨t, rfl⟩ := h1.1 a
    rw [he t]
    exact (hwd t).symm

theorem OMA.solution : type_of% @OMA.S_mo_380789.main := by
  refine ⟨fun L P Q N N' M M' _ _ F F' G H val val' j jN h1 h2 h3 =>
    ⟨silver L P Q N N' M M' F F' G H val val' j jN h1 h2 h3, fun g c c' hc hg hg' => ⟨fun h =>
      (silver L P Q N N' M M' F F' G H val val' j jN h1 h2 h3 h).exists, ?_⟩⟩, ?_, ?_⟩
  · rintro ⟨e, he⟩ p hp
    rw [← hg', ← hc, ← he]
    exact (e.map_formula g fun _ => val (c p)).2 ((hg p).2 hp)
  · intro P Q _ _ j h1 h2 h3
    refine ⟨?_, ?_⟩
    · rintro ⟨p, q⟩
      obtain ⟨a, b, ha, hb, hab⟩ := h1 p
      by_cases hq : q ≤ j a
      · have hq' : ¬ q ≤ j b := fun h => h3 a b hab ⟨q, hq, h⟩
        obtain ⟨c, hc, hcb⟩ := h2 q (j b) hq'
        exact ⟨(b, c), ⟨hb, hc⟩, hcb⟩
      · obtain ⟨c, hc, hca⟩ := h2 q (j a) hq
        exact ⟨(a, c), ⟨ha, hc⟩, hca⟩
    · rintro K hK ⟨⟨p, q⟩, hd, hpq⟩
      refine ⟨p, ⟨q, hd⟩, ?_⟩
      rintro ⟨r, hr⟩
      obtain ⟨c, -, hc1, hc2⟩ := hK.2 _ hd _ hr
      exact hpq ⟨c.2, hc1.2, hc2.2⟩
  · intro P I X _ Small j hj hS hU
    refine ⟨fun p => ⟨⟨{a | j p a.2.1 = some a.2.2}, fun _ _ _ _ h _ => h, ?_, ?_⟩, fun _ _ _ => Iff.rfl⟩, ?_⟩
    · intro _ i x y (hx : j p i = some x) (hy : j p i = some y)
      exact Option.some_injective _ (hx.symm.trans hy)
    · exact ⟨_, hU, fun _ i x h => ⟨p, x, h⟩⟩
    · refine ⟨⟨{a | j a.1 a.2.1 = some a.2.2}, ?_, ?_, ?_⟩, ?_⟩
      · exact fun p q i x h hq => hj q p hq i x h
      · intro p i x y (hx : j p i = some x) (hy : j p i = some y)
        exact Option.some_injective _ (hx.symm.trans hy)
      · exact ⟨_, hU, fun p i x h => ⟨p, x, h⟩⟩
      · rintro K hK ⟨p0, h0⟩ p ⟨q0, hq0⟩ q hq
        obtain ⟨c, hc, hc1, hc2⟩ := hK.2 _ hq0 _ h0
        refine hK.1 c hc _ ⟨hc1.1, fun r hr i x hx => ?_⟩
        refine hc2.2 r hr i x ?_
        exact hj r p (hr.trans hc1.1) i x ((hq r i x).1 hx)
