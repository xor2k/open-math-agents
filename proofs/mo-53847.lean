import OMAStatements.S_mo_53847

open OMA.S_mo_53847
open scoped BigOperators

/-- Extend a map of edge labels by keeping the radial coordinate on each edge. -/
private noncomputable def pushStar {A : Type*} [Fintype A] [DecidableEq A]
    (g : A → A) (v : A → ℝ) : A → ℝ :=
  ∑ a, Pi.single (g a) (v a)

private theorem pushStar_single {A : Type*} [Fintype A] [DecidableEq A]
    (g : A → A) (a : A) (t : ℝ) :
    pushStar g (Pi.single a t) = Pi.single (g a) t := by
  rw [pushStar, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

private noncomputable def mapStar {A : Type*} [Fintype A] [DecidableEq A]
    (g : A → A) : C(UnitStar A, UnitStar A) := by
  have hmem (v : UnitStar A) : pushStar g v.val ∈ UnitStar A := by
    obtain ⟨a, t, ht, hv⟩ := v.property
    exact ⟨g a, t, ht, hv ▸ pushStar_single g a t⟩
  refine ⟨fun v => ⟨pushStar g v.val, hmem v⟩, ?_⟩
  apply Continuous.subtype_mk
  exact continuous_finsetSum _ fun a _ =>
    (continuous_single (g a)).comp ((continuous_apply a).comp continuous_subtype_val)

private theorem mapStar_apply_single {A : Type*} [Fintype A] [DecidableEq A]
    (g : A → A) (v : UnitStar A) (a : A) (t : ℝ) (hv : v.val = Pi.single a t) :
    (mapStar g v).val = Pi.single (g a) t := by
  change pushStar g v.val = _
  rw [hv, pushStar_single]

theorem OMA.solution : type_of% @OMA.S_mo_53847.main := by
  constructor
  · intro T _ _ r V
    rintro ⟨F, hF, _, _⟩
    let _ : Nonempty T := ⟨r⟩
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (α := T)
    -- Distances to a dense sequence distinguish points.
    have distance_eq {x y : T} (h : ∀ j, dist x (d j) = dist y (d j)) : x = y := by
      have heq : (fun z => dist x z) = fun z => dist y z :=
        hd.equalizer (continuous_const.dist continuous_id)
          (continuous_const.dist continuous_id) (funext h)
      exact eq_of_dist_eq_zero (by simpa using congrFun heq y)
    let encode (f : C(T, T)) (n : ℕ) : ℝ := dist (f (d n.unpair.1)) (d n.unpair.2)
    have hencode : Function.Injective encode := by
      intro f g h
      apply ContinuousMap.coe_injective
      apply hd.equalizer f.continuous g.continuous
      funext i
      apply distance_eq
      intro j
      simpa [encode, Nat.unpair_pair] using congrFun h (Nat.pair i j)
    -- adapted from `OMA.mo188323_unc` in mo-188323.lean
    exact Function.cantor_injective (encode ∘ F) (hencode.comp hF)
  · intro S _ _ _
    let g (s : S) (a : WithOne S) : WithOne S := (s : WithOne S) * a
    let F (s : S) := mapStar (g s)
    let r : UnitStar (WithOne S) :=
      ⟨0, ⟨1, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
    have hroot (s : S) : F s r = r := by
      apply Subtype.ext
      simpa [r, F] using mapStar_apply_single (g s) r 1 0 (by simp [r])
    refine ⟨r, rfl, F, ?_, ?_, ?_⟩
    · -- The endpoint on the edge of the adjoined identity distinguishes the maps.
      intro s t h
      let p : UnitStar (WithOne S) :=
        ⟨Pi.single 1 1, ⟨1, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
      have hs : (F s p).val = Pi.single (s : WithOne S) 1 := by
        simpa [F, g] using mapStar_apply_single (g s) p 1 1 rfl
      have ht : (F t p).val = Pi.single (t : WithOne S) 1 := by
        simpa [F, g] using mapStar_apply_single (g t) p 1 1 rfl
      have hp : (F s p).val = (F t p).val := congrArg (fun f => (f p).val) h
      have he := hs.symm.trans (hp.trans ht)
      apply WithOne.coe_injective
      by_contra hne
      simpa [Pi.single_eq_of_ne hne] using congrFun he (s : WithOne S)
    · intro s t
      apply ContinuousMap.ext
      intro v
      apply Subtype.ext
      obtain ⟨a, u, _, hv⟩ := v.property
      change (F (s * t) v).val = (F s (F t v)).val
      have ht : (F t v).val = Pi.single (g t a) u := mapStar_apply_single (g t) v a u hv
      calc
        _ = Pi.single (g (s * t) a) u := mapStar_apply_single (g (s * t)) v a u hv
        _ = Pi.single (g s (g t a)) u := by simp [g, mul_assoc]
        _ = _ := (mapStar_apply_single (g s) (F t v) (g t a) u ht).symm
    · intro s
      refine ⟨hroot s, ?_⟩
      intro v hv
      change StarVertex v.val at hv
      change StarVertex (F s v).val
      rcases hv with hv | ⟨a, ha⟩
      · have hvr : v = r := Subtype.ext hv
        rw [hvr, hroot]
        exact Or.inl rfl
      · exact Or.inr ⟨g s a, mapStar_apply_single (g s) v a 1 ha⟩
