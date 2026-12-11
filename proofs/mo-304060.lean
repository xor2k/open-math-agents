import OMAStatements.S_mo_304060

open OMA.S_mo_304060 in
theorem OMA.solution : type_of% @OMA.S_mo_304060.main := by
  refine ⟨?_, ?_⟩
  · intro K _ E _ _ d edgeStep H _ _ edgeInc G hvan hpage hedge hinj hG1 hGtop hGmono hGq hkun n
    have pstep : ∀ r p q, 2 ≤ r → Subsingleton (E r p q) → Subsingleton (E (r+1) p q) := by
      intro r p q hr hs
      obtain ⟨e⟩ := hpage r p q hr
      refine ⟨fun a b => e.injective ?_⟩
      induction e a using Submodule.Quotient.induction_on with
      | H x =>
        induction e b using Submodule.Quotient.induction_on with
        | H y => congr 1; exact Subsingleton.elim _ _
    have pages : ∀ p q, Subsingleton (E 2 p q) → ∀ r, 2 ≤ r → Subsingleton (E r p q) := by
      intro p q hs r hr
      induction r, hr using Nat.le_induction with
      | base => exact hs
      | succ r hr ih => exact pstep r p q hr ih
    have back : ∀ r p q, 2 ≤ r → Subsingleton (E (r+1) p q) →
        (∀ x, d r p q (p + r) (q - r + 1) rfl rfl x = 0) →
        Subsingleton (E r (p - r) (q + r - 1)) → Subsingleton (E r p q) := by
      intro r p q hr hs hout hin
      obtain ⟨e⟩ := hpage r p q hr
      refine ⟨fun x y => ?_⟩
      suffices h : ∀ z : E r p q, z = 0 by rw [h x, h y]
      intro z
      have hz : z ∈ LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl) := hout z
      have hq := e.symm.injective
        (show e.symm (Submodule.Quotient.mk ⟨z, hz⟩) = e.symm 0 from Subsingleton.elim _ _)
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨y, hy⟩ := hq
      rw [Subsingleton.elim y 0, map_zero] at hy
      exact hy.symm
    have dtrans : ∀ (r : ℕ) (p q p' q' : ℤ) (h1 : p' = p + r) (h2 : q' = q - r + 1)
        (p2 q2 p2' q2' : ℤ) (h1' : p2' = p2 + r) (h2' : q2' = q2 - r + 1),
        p = p2 → q = q2 → p' = p2' → q' = q2' →
        (∀ x, d r p q p' q' h1 h2 x = 0) → ∀ x, d r p2 q2 p2' q2' h1' h2' x = 0 := by
      intro r p q p' q' h1 h2 p2 q2 p2' q2' h1' h2' e1 e2 e3 e4 h x
      subst e1 e2 e3 e4
      exact h x
    have strans : ∀ r p q p' q', p = p' → q = q' → Subsingleton (E r p q) →
        Subsingleton (E r p' q') := by
      rintro r p q p' q' rfl rfl h; exact h
    have compSurj : ∀ k M, Function.Surjective (edgeComp K E edgeStep k M) := by
      intro k M
      induction M with
      | zero => intro y; exact ⟨y, rfl⟩
      | succ M ih =>
        intro y
        obtain ⟨z, hz⟩ := (hedge (M+2) k (by omega)).1 y
        obtain ⟨w, rfl⟩ := ih z
        exact ⟨w, hz⟩
    have Gle : ∀ k j, j ≤ k → Subsingleton (E (k+2) ((k:ℤ) - j) j) → G k (j+1) ≤ G k j := by
      intro k j hj hs
      obtain ⟨e⟩ := hGq k j hj
      have := e.toEquiv.subsingleton
      rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top] at this
      exact this
    have hzero : ∀ (r k : ℕ), 2 ≤ r → Function.Injective (edgeStep r k) →
        ∀ x, d r ((k:ℤ) - r) (r - 1) k 0 (by omega) (by omega) x = 0 := by
      intro r k hr hi x
      have hk := (hedge r k hr).2
      rw [LinearMap.ker_eq_bot.mpr hi] at hk
      have hm := LinearMap.mem_range_self (d r ((k:ℤ) - r) (r - 1) k 0 (by omega) (by omega)) x
      rw [← hk] at hm
      exact (Submodule.mem_bot K).mp hm
    constructor
    · intro hf
      have rowv : ∀ q : ℤ, 1 ≤ q → q ≤ n → ∀ p r, 2 ≤ r → Subsingleton (E r p q) := by
        intro q hq1 hqn p r hr
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0:ℤ) ≤ q)
        exact pages _ _ (hkun _ hq1 (hf m (by omega) (by omega)) p) r hr
      have stepInj : ∀ k m, k ≤ n + 1 → Function.Injective (edgeStep (m+2) k) := by
        intro k m hk
        rw [← LinearMap.ker_eq_bot, (hedge (m+2) k (by omega)).2, LinearMap.range_eq_bot]
        have : Subsingleton (E (m+2) ((k:ℤ) - ((m+2 : ℕ) : ℤ)) (((m+2 : ℕ) : ℤ) - 1)) := by
          by_cases hc : (k:ℤ) - ((m+2 : ℕ) : ℤ) < 0
          · exact hvan _ _ _ (Or.inl hc)
          · exact rowv _ (by omega) (by omega) _ _ (by omega)
        apply LinearMap.ext
        intro x
        rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
      have compInj : ∀ k, k ≤ n+1 → ∀ M, Function.Injective (edgeComp K E edgeStep k M) := by
        intro k hk M
        induction M with
        | zero => intro a b h; exact h
        | succ M ih => intro a b h; exact ih (stepInj k M hk h)
      refine ⟨fun k hk => ⟨?_, ?_⟩, ?_⟩
      · intro a b h
        exact compInj k (by omega) k (hinj k h)
      · have htop : ∀ i, i ≤ k → G k (k + 1 - i) = ⊤ := by
          intro i hi
          induction i with
          | zero => simpa using hGtop k
          | succ i ih =>
            have h1 := ih (by omega)
            have hs : Subsingleton (E (k+2) ((k:ℤ) - ((k-i : ℕ) : ℤ)) ((k-i : ℕ) : ℤ)) :=
              rowv _ (by omega) (by omega) _ _ (by omega)
            have h3 := Gle k (k-i) (by omega) hs
            rw [show k - i + 1 = k + 1 - i by omega, h1] at h3
            rw [show k + 1 - (i+1) = k - i by omega]
            exact top_unique h3
        have h1 : G k 1 = ⊤ := by
          have := htop k le_rfl
          rwa [show k + 1 - k = 1 by omega] at this
        rw [hG1, LinearMap.range_eq_top] at h1
        intro y
        obtain ⟨x, rfl⟩ := h1 y
        obtain ⟨w, rfl⟩ := compSurj k k x
        exact ⟨w, rfl⟩
      · intro a b h
        exact compInj (n+1) le_rfl (n+1) (hinj (n+1) h)
    · rintro ⟨hbij, hinjn⟩ q0
      induction q0 using Nat.strong_induction_on with
      | _ q0 IH =>
      intro hq1 hqn
      have rowv : ∀ q : ℤ, 1 ≤ q → q < q0 → ∀ p r, 2 ≤ r → Subsingleton (E r p q) := by
        intro q h1 h2 p r hr
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0:ℤ) ≤ q)
        exact pages _ _ (hkun _ h1 (IH m (by omega) (by omega) (by omega)) p) r hr
      have stepInj' : ∀ k M, Function.Injective (edgeComp K E edgeStep k M) →
          ∀ m, m + 1 ≤ M → Function.Injective (edgeStep (m+2) k) := by
        intro k M
        induction M with
        | zero => intro _ m hm; omega
        | succ M ih =>
          intro hM m hm
          have hM' : Function.Injective (edgeComp K E edgeStep k M) := fun a b h =>
            hM (congrArg (edgeStep (M+2) k) h)
          rcases Nat.lt_or_ge m M with h | h
          · exact ih hM' m (by omega)
          · obtain rfl : m = M := by omega
            intro a b hab
            obtain ⟨a', rfl⟩ := compSurj k m a
            obtain ⟨b', rfl⟩ := compSurj k m b
            exact congrArg _ (hM hab)
      have hcompinj : Function.Injective (edgeComp K E edgeStep (q0+1) (q0+1)) := by
        have hh : Function.Injective ((edgeInc (q0+1)).comp (edgeComp K E edgeStep (q0+1) (q0+1))) := by
          rcases Nat.lt_or_ge q0 n with h | h
          · exact (hbij (q0+1) h).1
          · obtain rfl : q0 = n := by omega
            exact hinjn
        intro a b h
        exact hh (congrArg (edgeInc (q0+1)) h)
      have hstep : Function.Injective (edgeStep (q0+1) (q0+1)) := by
        have := stepInj' (q0+1) (q0+1) hcompinj (q0-1) (by omega)
        rwa [show q0 - 1 + 2 = q0 + 1 by omega] at this
      have hsurj : Function.Surjective (edgeInc q0) := by
        have h := (hbij q0 (by omega)).2
        intro y
        obtain ⟨x, hx⟩ := h y
        exact ⟨_, hx⟩
      have hG1top : G q0 1 = ⊤ := by
        rw [hG1, LinearMap.range_eq_top]; exact hsurj
      have Gchain : ∀ j, 1 ≤ j → j ≤ q0 + 1 → G q0 1 ≤ G q0 j := by
        intro j hj1 hj2
        induction j, hj1 using Nat.le_induction with
        | base => exact le_rfl
        | succ j hj ih => exact (ih (by omega)).trans (hGmono q0 j (by omega))
      have hGqq : G q0 q0 = ⊤ := top_unique (hG1top ▸ Gchain q0 hq1 (by omega))
      obtain ⟨e⟩ := hGq q0 q0 le_rfl
      have hsq : Subsingleton (G q0 (q0+1) ⧸ (G q0 q0).comap (G q0 (q0+1)).subtype) := by
        rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top, hGqq]
        exact le_top
      have hbase : Subsingleton (E (q0+2) 0 q0) :=
        strans _ _ _ _ _ (by simp) rfl (e.symm.toEquiv.subsingleton)
      have hback : ∀ r, 2 ≤ r → r ≤ q0 + 1 → Subsingleton (E (r+1) 0 q0) →
          Subsingleton (E r 0 q0) := by
        intro r hr1 hr2 hs
        apply back r 0 (q0 : ℤ) hr1 hs
        · rcases Nat.lt_or_ge r (q0+1) with h | h
          · have : Subsingleton (E r (0 + (r:ℤ)) ((q0:ℤ) - r + 1)) :=
              rowv _ (by omega) (by omega) _ _ hr1
            intro x
            exact Subsingleton.elim _ _
          · obtain rfl : r = q0 + 1 := by omega
            exact dtrans _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
              (hzero (q0+1) (q0+1) hr1 hstep)
        · exact hvan _ _ _ (Or.inl (by omega))
      have hall : ∀ t, ∀ r, 2 ≤ r → r + t = q0 + 2 → Subsingleton (E r 0 q0) := by
        intro t
        induction t with
        | zero =>
          intro r _ h
          obtain rfl : r = q0 + 2 := by omega
          exact hbase
        | succ t ih =>
          intro r hr h
          exact hback r hr (by omega) (ih (r+1) (by omega) (by omega))
      exact hall q0 2 le_rfl (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold hopfDiff
      rw [dif_pos (by norm_num)]
      constructor
      · intro a b h
        funext i
        have hi : i = ⟨0, by simp [hopfDim]⟩ :=
          Fin.ext (by have := i.isLt; simp [hopfDim] at this; omega)
        subst hi
        exact congrFun h ⟨0, by simp [hopfDim]⟩
      · intro w
        refine ⟨fun _ => w ⟨0, by simp [hopfDim]⟩, ?_⟩
        funext i
        have hi : i = ⟨0, by simp [hopfDim]⟩ :=
          Fin.ext (by have := i.isLt; simp [hopfDim] at this; omega)
        subst hi
        rfl
    · intro r p q
      unfold hopfDiff
      split_ifs with h1 h2 h2 <;> first | (exfalso; omega) | simp
    · intro k hk
      rcases k with _ | _ | k
      · unfold hopfEdge
        rw [dif_pos rfl]
        constructor
        · intro a b h
          funext i
          have hi : i = ⟨0, by simp [hopfDim]⟩ :=
            Fin.ext (by have := i.isLt; simp [hopfDim] at this; omega)
          subst hi
          exact congrFun h ⟨0, by simp [hopfTotalDim]⟩
        · intro w
          refine ⟨fun _ => w ⟨0, by simp [hopfTotalDim]⟩, ?_⟩
          funext i
          have hi : i = ⟨0, by simp [hopfTotalDim]⟩ :=
            Fin.ext (by have := i.isLt; simp [hopfTotalDim] at this; omega)
          subst hi
          rfl
      · constructor
        · intro a b _
          funext i
          have := i.isLt
          simp [hopfDim] at this
        · intro w
          refine ⟨0, ?_⟩
          funext i
          have := i.isLt
          simp [hopfTotalDim] at this
      · omega
    · unfold hopfEdge
      rw [dif_neg (by norm_num)]
      intro h
      have h2 := congrFun (h (a₁ := fun _ => (1:ℤ)) (a₂ := 0) (by simp)) ⟨0, by simp [hopfDim]⟩
      simp at h2
    · intro h
      have h1 := h.elim (fun _ => (1:ℤ)) 0
      have h2 := congrFun h1 ⟨0, by simp [hopfDim]⟩
      simp at h2
