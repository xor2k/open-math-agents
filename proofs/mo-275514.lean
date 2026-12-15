import OMAStatements.S_mo_275514

namespace OMA.S_mo_275514_Proof

open OMA.S_mo_275514

private lemma mul_inv_cancel (G : Grp) (a : G.Carrier) : G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv a) (G.mul a (G.inv a)) = G.inv a := by
    rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
  have h2 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) = G.one := by
    rw [h1, G.inv_mul_cancel]
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at h2
  exact h2

private lemma mul_one (G : Grp) (a : G.Carrier) : G.mul a G.one = a := by
  rw [← G.inv_mul_cancel a, ← G.mul_assoc, mul_inv_cancel, G.one_mul]

private lemma mul_left_cancel (G : Grp) {a b c : G.Carrier} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at h1
  exact h1

private lemma mul_right_cancel (G : Grp) {a b c : G.Carrier} (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, mul_inv_cancel, mul_one, mul_one] at h1
  exact h1

private lemma hom_map_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  apply mul_left_cancel H (a := f.toFun G.one)
  rw [← f.map_mul, G.one_mul, mul_one]

private lemma hom_map_inv {G H : Grp} (f : GrpHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply mul_right_cancel H (c := f.toFun a)
  rw [← f.map_mul, G.inv_mul_cancel, hom_map_one, H.inv_mul_cancel]

private lemma det_mul {G : Grp} (det : GrpHom G Z2Grp) (x y : G.Carrier) :
    det.toFun (G.mul x y) = xor (det.toFun x) (det.toFun y) :=
  det.map_mul x y

private lemma det_one {G : Grp} (det : GrpHom G Z2Grp) : det.toFun G.one = false :=
  hom_map_one det

private lemma det_inv {G : Grp} (det : GrpHom G Z2Grp) (x : G.Carrier) :
    det.toFun (G.inv x) = det.toFun x :=
  hom_map_inv det x

private lemma iota_mul {H E : Grp} (ext : CentralExt H E) (a b : Bool) :
    E.mul (ext.iota.toFun a) (ext.iota.toFun b) = ext.iota.toFun (xor a b) :=
  (ext.iota.map_mul a b).symm

private lemma iota_false {H E : Grp} (ext : CentralExt H E) :
    ext.iota.toFun false = E.one :=
  hom_map_one ext.iota

private lemma iota_central {H E : Grp} (ext : CentralExt H E) (z : Bool) (e : E.Carrier) :
    E.mul e (ext.iota.toFun z) = E.mul (ext.iota.toFun z) e :=
  (ext.central z e).symm

private lemma exact_bool {H E : Grp} (ext : CentralExt H E) (e : E.Carrier)
    (h : ext.pi.toFun e = H.one) : ∃ z : Bool, ext.iota.toFun z = e :=
  (ext.exact e).mp h

private lemma pi_iota {H E : Grp} (ext : CentralExt H E) (z : Bool) :
    ext.pi.toFun (ext.iota.toFun z) = H.one :=
  (ext.exact (ext.iota.toFun z)).mpr ⟨z, rfl⟩

private lemma bool_part1_fwd {a b c : Bool} (h : xor a (xor b c) = false) : b = xor a c := by
  cases a <;> cases b <;> cases c <;> first | rfl | cases h

private lemma bool_part1_bwd (a b : Bool) : xor a (xor (xor a b) b) = false := by
  cases a <;> cases b <;> rfl

private lemma bool_cocycle2 {c1 c2 c3 c4 : Bool} (h : xor c4 c2 = xor c1 c3) :
    xor (xor c1 c2) (xor c3 c4) = false := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> first | rfl | cases h

private lemma bool_cohom2 {b1 b2 b3 c c' : Bool} (h : xor (xor b1 b2) c = xor c' b3) :
    xor c c' = xor (xor b2 b3) b1 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases c <;> cases c' <;> first | rfl | cases h

private lemma bool_cobound2 (b1 b2 b3 : Bool) :
    xor (xor b1 b2) (xor (xor b2 b3) b1) = b3 := by
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma bool_xor_false (a : Bool) : xor a false = a := by
  cases a <;> rfl

private lemma part1_main (G : Grp) (det : GrpHom G Z2Grp) (hr : ∃ r : G.Carrier, det.toFun r = true)
    (U : Cover) (g : CechCocycle U G) :
    IsCech1Cocycle U (fun i j hij => det.toFun (g.val i j hij)) ∧
    ((∃ g' : CechCocycle U G, GaugeEquiv U G g g' ∧
        ∀ i j hij, det.toFun (g'.val i j hij) = false) ↔
      IsCech1Coboundary U (fun i j hij => det.toFun (g.val i j hij))) := by
  refine ⟨?_, ?_⟩
  · intro i j k h
    dsimp only
    rw [← det_mul det, g.cocycle i j k h]
  · constructor
    · rintro ⟨g', ⟨h, hgauge⟩, hdet⟩
      refine ⟨fun i => det.toFun (h i), ?_⟩
      intro i j hij
      dsimp only
      have h1 := hdet i j hij
      rw [hgauge i j hij, det_mul, det_mul, det_inv] at h1
      exact bool_part1_fwd h1
    · rintro ⟨lam, hlam⟩
      rcases hr with ⟨r, hr⟩
      let h : U.Idx → G.Carrier := fun i => if lam i then r else G.one
      have hdet_h : ∀ i, det.toFun (h i) = lam i := by
        intro i
        dsimp [h]
        cases lam i
        · exact det_one det
        · exact hr
      let g' : CechCocycle U G := {
        val := fun i j hij => G.mul (h i) (G.mul (g.val i j hij) (G.inv (h j)))
        cocycle := fun i j k hk => by
          calc G.mul (G.mul (h i) (G.mul (g.val i j (U.ov3_sub i j k hk).1) (G.inv (h j))))
                     (G.mul (h j) (G.mul (g.val j k (U.ov3_sub i j k hk).2.1) (G.inv (h k))))
              = G.mul (h i) (G.mul (g.val i j (U.ov3_sub i j k hk).1)
                  (G.mul (G.mul (G.inv (h j)) (h j))
                    (G.mul (g.val j k (U.ov3_sub i j k hk).2.1) (G.inv (h k))))) := by
                simp only [G.mul_assoc]
            _ = G.mul (h i) (G.mul (G.mul (g.val i j (U.ov3_sub i j k hk).1)
                  (g.val j k (U.ov3_sub i j k hk).2.1)) (G.inv (h k))) := by
                rw [G.inv_mul_cancel, G.one_mul, G.mul_assoc]
            _ = G.mul (h i) (G.mul (g.val i k (U.ov3_sub i j k hk).2.2) (G.inv (h k))) := by
                rw [g.cocycle i j k hk]
      }
      refine ⟨g', ⟨h, fun i j hij => rfl⟩, ?_⟩
      intro i j hij
      have hlam' : det.toFun (g.val i j hij) = xor (lam i) (lam j) := hlam i j hij
      change det.toFun (G.mul (h i) (G.mul (g.val i j hij) (G.inv (h j)))) = false
      rw [det_mul, det_mul, det_inv, hdet_h i, hdet_h j, hlam']
      exact bool_part1_bwd (lam i) (lam j)

private lemma part1_mobius :
    ¬ IsCech1Coboundary s1Cover (fun i j hij => mobiusCocycle.val i j hij) := by
  rintro ⟨lam, hlam⟩
  have h01 : false = xor (lam ⟨0, by decide⟩) (lam ⟨1, by decide⟩) :=
    hlam ⟨0, by decide⟩ ⟨1, by decide⟩ trivial
  have h12 : false = xor (lam ⟨1, by decide⟩) (lam ⟨2, by decide⟩) :=
    hlam ⟨1, by decide⟩ ⟨2, by decide⟩ trivial
  have h02 : true = xor (lam ⟨0, by decide⟩) (lam ⟨2, by decide⟩) :=
    hlam ⟨0, by decide⟩ ⟨2, by decide⟩ trivial
  generalize lam ⟨0, by decide⟩ = a at h01 h02
  generalize lam ⟨1, by decide⟩ = b at h01 h12
  generalize lam ⟨2, by decide⟩ = c at h12 h02
  cases a <;> cases b <;> cases c <;> cases h01 <;> cases h12 <;> cases h02

private lemma part2_cocycle {H E : Grp} (ext : CentralExt H E) (U : Cover) (g : CechCocycle U H)
    (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : ∀ i j k, U.ov3 i j k → Bool)
    (hobs : IsLiftObstruction ext U g gtilde c) :
    IsCech2Cocycle U c := by
  intro i j k l h
  have h_jkl := (U.ov4_sub i j k l h).1
  have h_ikl := (U.ov4_sub i j k l h).2.1
  have h_ijl := (U.ov4_sub i j k l h).2.2.1
  have h_ijk := (U.ov4_sub i j k l h).2.2.2
  have lhs :
      E.mul (E.mul (gtilde i j (U.ov3_sub i j k h_ijk).1)
                   (gtilde j k (U.ov3_sub i j k h_ijk).2.1))
            (gtilde k l (U.ov3_sub j k l h_jkl).2.1) =
      E.mul (ext.iota.toFun (xor (c i j k h_ijk) (c i k l h_ikl)))
            (gtilde i l (U.ov3_sub i k l h_ikl).2.2) := by
    rw [hobs.2 i j k h_ijk, E.mul_assoc, hobs.2 i k l h_ikl, ← E.mul_assoc, iota_mul ext]
  have rhs :
      E.mul (gtilde i j (U.ov3_sub i j k h_ijk).1)
            (E.mul (gtilde j k (U.ov3_sub i j k h_ijk).2.1)
                   (gtilde k l (U.ov3_sub j k l h_jkl).2.1)) =
      E.mul (ext.iota.toFun (xor (c j k l h_jkl) (c i j l h_ijl)))
            (gtilde i l (U.ov3_sub i k l h_ikl).2.2) := by
    rw [hobs.2 j k l h_jkl, ← E.mul_assoc, iota_central ext, E.mul_assoc,
        hobs.2 i j l h_ijl, ← E.mul_assoc, iota_mul ext]
  have heq :
      E.mul (ext.iota.toFun (xor (c i j k h_ijk) (c i k l h_ikl)))
            (gtilde i l (U.ov3_sub i k l h_ikl).2.2) =
      E.mul (ext.iota.toFun (xor (c j k l h_jkl) (c i j l h_ijl)))
            (gtilde i l (U.ov3_sub i k l h_ikl).2.2) := by
    rw [← lhs, ← rhs, E.mul_assoc]
  have hbool : xor (c i j k h_ijk) (c i k l h_ikl) = xor (c j k l h_jkl) (c i j l h_ijl) :=
    ext.iota_inj _ _ (mul_right_cancel E heq)
  exact bool_cocycle2 hbool

private lemma part2_indep {H E : Grp} (ext : CentralExt H E) (U : Cover) (g : CechCocycle U H)
    (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : ∀ i j k, U.ov3 i j k → Bool)
    (hobs : IsLiftObstruction ext U g gtilde c)
    (gtilde' : ∀ i j, U.ov2 i j → E.Carrier) (c' : ∀ i j k, U.ov3 i j k → Bool)
    (hobs' : IsLiftObstruction ext U g gtilde' c') :
    Cech2Cohomologous U c c' := by
  have hex : ∀ i j (hij : U.ov2 i j),
      ∃ z : Bool, ext.iota.toFun z = E.mul (gtilde' i j hij) (E.inv (gtilde i j hij)) := by
    intro i j hij
    apply exact_bool ext
    rw [ext.pi.map_mul, hom_map_inv, hobs'.1 i j hij, hobs.1 i j hij, mul_inv_cancel]
  let β : ∀ i j, U.ov2 i j → Bool := fun i j hij => Classical.choose (hex i j hij)
  have hβ : ∀ i j (hij : U.ov2 i j),
      gtilde' i j hij = E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij) := by
    intro i j hij
    have hz := Classical.choose_spec (hex i j hij)
    rw [hz, E.mul_assoc, E.inv_mul_cancel, mul_one]
  refine ⟨β, ?_⟩
  intro i j k h
  have hij := (U.ov3_sub i j k h).1
  have hjk := (U.ov3_sub i j k h).2.1
  have hik := (U.ov3_sub i j k h).2.2
  have lhs :
      E.mul (gtilde' i j hij) (gtilde' j k hjk) =
      E.mul (ext.iota.toFun (xor (xor (β i j hij) (β j k hjk)) (c i j k h)))
            (gtilde i k hik) := by
    rw [hβ i j hij, hβ j k hjk]
    calc E.mul (E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij))
               (E.mul (ext.iota.toFun (β j k hjk)) (gtilde j k hjk))
        = E.mul (ext.iota.toFun (β i j hij))
            (E.mul (E.mul (gtilde i j hij) (ext.iota.toFun (β j k hjk)))
              (gtilde j k hjk)) := by simp only [E.mul_assoc]
      _ = E.mul (ext.iota.toFun (β i j hij))
            (E.mul (E.mul (ext.iota.toFun (β j k hjk)) (gtilde i j hij))
              (gtilde j k hjk)) := by rw [iota_central ext]
      _ = E.mul (E.mul (ext.iota.toFun (β i j hij)) (ext.iota.toFun (β j k hjk)))
            (E.mul (gtilde i j hij) (gtilde j k hjk)) := by simp only [E.mul_assoc]
      _ = E.mul (ext.iota.toFun (xor (β i j hij) (β j k hjk)))
            (E.mul (ext.iota.toFun (c i j k h)) (gtilde i k hik)) := by
          rw [iota_mul ext, hobs.2 i j k h]
      _ = E.mul (ext.iota.toFun (xor (xor (β i j hij) (β j k hjk)) (c i j k h)))
            (gtilde i k hik) := by
          rw [← E.mul_assoc, iota_mul ext]
  have rhs :
      E.mul (gtilde' i j hij) (gtilde' j k hjk) =
      E.mul (ext.iota.toFun (xor (c' i j k h) (β i k hik)))
            (gtilde i k hik) := by
    rw [hobs'.2 i j k h, hβ i k hik, ← E.mul_assoc, iota_mul ext]
  have hbool : xor (xor (β i j hij) (β j k hjk)) (c i j k h) = xor (c' i j k h) (β i k hik) :=
    ext.iota_inj _ _ (mul_right_cancel E (lhs.symm.trans rhs))
  exact bool_cohom2 hbool

private lemma part2_gauge {H E : Grp} (ext : CentralExt H E) (U : Cover) (g : CechCocycle U H)
    (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : ∀ i j k, U.ov3 i j k → Bool)
    (hobs : IsLiftObstruction ext U g gtilde c)
    (g' : CechCocycle U H) (gtilde' : ∀ i j, U.ov2 i j → E.Carrier)
    (c' : ∀ i j k, U.ov3 i j k → Bool)
    (hgauge : GaugeEquiv U H g g') (hobs' : IsLiftObstruction ext U g' gtilde' c') :
    Cech2Cohomologous U c c' := by
  rcases hgauge with ⟨h, hh⟩
  let htilde : U.Idx → E.Carrier := fun i => Classical.choose (ext.pi_surj (h i))
  have hhtilde : ∀ i, ext.pi.toFun (htilde i) = h i := fun i =>
    Classical.choose_spec (ext.pi_surj (h i))
  let gtilde_conj : ∀ i j, U.ov2 i j → E.Carrier :=
    fun i j hij => E.mul (htilde i) (E.mul (gtilde i j hij) (E.inv (htilde j)))
  have hobs_conj : IsLiftObstruction ext U g' gtilde_conj c := by
    constructor
    · intro i j hij
      dsimp [gtilde_conj]
      rw [ext.pi.map_mul, ext.pi.map_mul, hom_map_inv, hhtilde i, hhtilde j, hobs.1 i j hij,
          hh i j hij]
    · intro i j k hk
      dsimp [gtilde_conj]
      calc E.mul (E.mul (htilde i) (E.mul (gtilde i j (U.ov3_sub i j k hk).1) (E.inv (htilde j))))
                 (E.mul (htilde j) (E.mul (gtilde j k (U.ov3_sub i j k hk).2.1) (E.inv (htilde k))))
          = E.mul (htilde i) (E.mul (gtilde i j (U.ov3_sub i j k hk).1)
              (E.mul (E.mul (E.inv (htilde j)) (htilde j))
                (E.mul (gtilde j k (U.ov3_sub i j k hk).2.1) (E.inv (htilde k))))) := by
            simp only [E.mul_assoc]
        _ = E.mul (htilde i) (E.mul (E.mul (gtilde i j (U.ov3_sub i j k hk).1)
              (gtilde j k (U.ov3_sub i j k hk).2.1)) (E.inv (htilde k))) := by
            rw [E.inv_mul_cancel, E.one_mul, E.mul_assoc]
        _ = E.mul (htilde i) (E.mul (E.mul (ext.iota.toFun (c i j k hk))
              (gtilde i k (U.ov3_sub i j k hk).2.2)) (E.inv (htilde k))) := by
            rw [hobs.2 i j k hk]
        _ = E.mul (E.mul (htilde i) (ext.iota.toFun (c i j k hk)))
              (E.mul (gtilde i k (U.ov3_sub i j k hk).2.2) (E.inv (htilde k))) := by
            simp only [E.mul_assoc]
        _ = E.mul (E.mul (ext.iota.toFun (c i j k hk)) (htilde i))
              (E.mul (gtilde i k (U.ov3_sub i j k hk).2.2) (E.inv (htilde k))) := by
            rw [iota_central ext]
        _ = E.mul (ext.iota.toFun (c i j k hk))
              (E.mul (htilde i) (E.mul (gtilde i k (U.ov3_sub i j k hk).2.2) (E.inv (htilde k)))) := by
            simp only [E.mul_assoc]
  exact part2_indep ext U g' gtilde_conj c hobs_conj gtilde' c' hobs'

private lemma part2_lift_iff {H E : Grp} (ext : CentralExt H E) (U : Cover) (g : CechCocycle U H)
    (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : ∀ i j k, U.ov3 i j k → Bool)
    (hobs : IsLiftObstruction ext U g gtilde c) :
    (∃ ghat : CechCocycle U E, ∀ i j hij, ext.pi.toFun (ghat.val i j hij) = g.val i j hij) ↔
      IsCech2Coboundary U c := by
  constructor
  · rintro ⟨ghat, hghat⟩
    have hobs_zero : IsLiftObstruction ext U g ghat.val (fun _ _ _ _ => false) := by
      refine ⟨hghat, ?_⟩
      intro i j k h
      dsimp only
      rw [iota_false ext, E.one_mul]
      exact ghat.cocycle i j k h
    rcases part2_indep ext U g gtilde c hobs ghat.val (fun _ _ _ _ => false) hobs_zero with ⟨β, hβ⟩
    refine ⟨β, ?_⟩
    intro i j k h
    have h1 := hβ i j k h
    dsimp only at h1
    rw [bool_xor_false] at h1
    exact h1
  · rintro ⟨β, hβ⟩
    let ghat : CechCocycle U E := {
      val := fun i j hij => E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij)
      cocycle := fun i j k h => by
        have hij := (U.ov3_sub i j k h).1
        have hjk := (U.ov3_sub i j k h).2.1
        have hik := (U.ov3_sub i j k h).2.2
        calc E.mul (E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij))
                   (E.mul (ext.iota.toFun (β j k hjk)) (gtilde j k hjk))
            = E.mul (ext.iota.toFun (β i j hij))
                (E.mul (E.mul (gtilde i j hij) (ext.iota.toFun (β j k hjk)))
                  (gtilde j k hjk)) := by simp only [E.mul_assoc]
          _ = E.mul (ext.iota.toFun (β i j hij))
                (E.mul (E.mul (ext.iota.toFun (β j k hjk)) (gtilde i j hij))
                  (gtilde j k hjk)) := by rw [iota_central ext]
          _ = E.mul (E.mul (ext.iota.toFun (β i j hij)) (ext.iota.toFun (β j k hjk)))
                (E.mul (gtilde i j hij) (gtilde j k hjk)) := by simp only [E.mul_assoc]
          _ = E.mul (ext.iota.toFun (xor (β i j hij) (β j k hjk)))
                (E.mul (ext.iota.toFun (c i j k h)) (gtilde i k hik)) := by
              rw [iota_mul ext, hobs.2 i j k h]
          _ = E.mul (ext.iota.toFun (xor (xor (β i j hij) (β j k hjk)) (c i j k h)))
                (gtilde i k hik) := by
              rw [← E.mul_assoc, iota_mul ext]
          _ = E.mul (ext.iota.toFun (β i k hik)) (gtilde i k hik) := by
              rw [hβ i j k h]
              change E.mul (ext.iota.toFun (xor (xor (β i j hij) (β j k hjk))
                (xor (xor (β j k hjk) (β i k hik)) (β i j hij)))) (gtilde i k hik) = _
              rw [bool_cobound2]
    }
    refine ⟨ghat, ?_⟩
    intro i j hij
    change ext.pi.toFun (E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij)) = g.val i j hij
    rw [ext.pi.map_mul, pi_iota, H.one_mul, hobs.1 i j hij]

private lemma part3_cocycle {H E : Grp} (ext : CentralExt H E) (s : H.Carrier → E.Carrier)
    (ω : H.Carrier → H.Carrier → Bool) (hs : IsSchreierCocycle ext s ω) :
    IsGrp2Cocycle H ω := by
  intro x y z
  have lhs :
      E.mul (E.mul (s x) (s y)) (s z) =
      E.mul (ext.iota.toFun (xor (ω x y) (ω (H.mul x y) z))) (s (H.mul (H.mul x y) z)) := by
    rw [hs.2 x y, E.mul_assoc, hs.2 (H.mul x y) z, ← E.mul_assoc, iota_mul ext]
  have rhs :
      E.mul (s x) (E.mul (s y) (s z)) =
      E.mul (ext.iota.toFun (xor (ω y z) (ω x (H.mul y z)))) (s (H.mul (H.mul x y) z)) := by
    rw [hs.2 y z, ← E.mul_assoc, iota_central ext, E.mul_assoc, hs.2 x (H.mul y z),
        ← E.mul_assoc, iota_mul ext, H.mul_assoc]
  have heq :
      E.mul (ext.iota.toFun (xor (ω x y) (ω (H.mul x y) z))) (s (H.mul (H.mul x y) z)) =
      E.mul (ext.iota.toFun (xor (ω y z) (ω x (H.mul y z)))) (s (H.mul (H.mul x y) z)) := by
    rw [← lhs, ← rhs, E.mul_assoc]
  have hbool : xor (ω x y) (ω (H.mul x y) z) = xor (ω y z) (ω x (H.mul y z)) :=
    ext.iota_inj _ _ (mul_right_cancel E heq)
  exact bool_cocycle2 hbool

private lemma part3_indep {H E : Grp} (ext : CentralExt H E) (s : H.Carrier → E.Carrier)
    (ω : H.Carrier → H.Carrier → Bool) (hs : IsSchreierCocycle ext s ω)
    (s' : H.Carrier → E.Carrier) (ω' : H.Carrier → H.Carrier → Bool)
    (hs' : IsSchreierCocycle ext s' ω') :
    Grp2Cohomologous H ω ω' := by
  have hex : ∀ x : H.Carrier, ∃ z : Bool, ext.iota.toFun z = E.mul (s' x) (E.inv (s x)) := by
    intro x
    apply exact_bool ext
    rw [ext.pi.map_mul, hom_map_inv, hs'.1 x, hs.1 x, mul_inv_cancel]
  let η : H.Carrier → Bool := fun x => Classical.choose (hex x)
  have hη : ∀ x, s' x = E.mul (ext.iota.toFun (η x)) (s x) := by
    intro x
    have hz := Classical.choose_spec (hex x)
    rw [hz, E.mul_assoc, E.inv_mul_cancel, mul_one]
  refine ⟨η, ?_⟩
  intro x y
  have lhs :
      E.mul (s' x) (s' y) =
      E.mul (ext.iota.toFun (xor (xor (η x) (η y)) (ω x y))) (s (H.mul x y)) := by
    rw [hη x, hη y]
    calc E.mul (E.mul (ext.iota.toFun (η x)) (s x)) (E.mul (ext.iota.toFun (η y)) (s y))
        = E.mul (ext.iota.toFun (η x))
            (E.mul (E.mul (s x) (ext.iota.toFun (η y))) (s y)) := by simp only [E.mul_assoc]
      _ = E.mul (ext.iota.toFun (η x))
            (E.mul (E.mul (ext.iota.toFun (η y)) (s x)) (s y)) := by rw [iota_central ext]
      _ = E.mul (E.mul (ext.iota.toFun (η x)) (ext.iota.toFun (η y)))
            (E.mul (s x) (s y)) := by simp only [E.mul_assoc]
      _ = E.mul (ext.iota.toFun (xor (η x) (η y)))
            (E.mul (ext.iota.toFun (ω x y)) (s (H.mul x y))) := by
          rw [iota_mul ext, hs.2 x y]
      _ = E.mul (ext.iota.toFun (xor (xor (η x) (η y)) (ω x y))) (s (H.mul x y)) := by
          rw [← E.mul_assoc, iota_mul ext]
  have rhs :
      E.mul (s' x) (s' y) =
      E.mul (ext.iota.toFun (xor (ω' x y) (η (H.mul x y)))) (s (H.mul x y)) := by
    rw [hs'.2 x y, hη (H.mul x y), ← E.mul_assoc, iota_mul ext]
  have hbool : xor (xor (η x) (η y)) (ω x y) = xor (ω' x y) (η (H.mul x y)) :=
    ext.iota_inj _ _ (mul_right_cancel E (lhs.symm.trans rhs))
  exact bool_cohom2 hbool

private lemma part3_split_iff {H E : Grp} (ext : CentralExt H E) (s : H.Carrier → E.Carrier)
    (ω : H.Carrier → H.Carrier → Bool) (hs : IsSchreierCocycle ext s ω) :
    (∃ σ : GrpHom H E, ∀ x, ext.pi.toFun (σ.toFun x) = x) ↔ IsGrp2Coboundary H ω := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hσ_sch : IsSchreierCocycle ext σ.toFun (fun _ _ => false) := by
      refine ⟨hσ, ?_⟩
      intro x y
      dsimp only
      rw [iota_false ext, E.one_mul, σ.map_mul]
    rcases part3_indep ext s ω hs σ.toFun (fun _ _ => false) hσ_sch with ⟨η, hη⟩
    refine ⟨η, ?_⟩
    intro x y
    have h1 := hη x y
    dsimp only at h1
    rw [bool_xor_false] at h1
    exact h1
  · rintro ⟨η, hη⟩
    let σ : GrpHom H E := {
      toFun := fun x => E.mul (ext.iota.toFun (η x)) (s x)
      map_mul := fun x y => by
        symm
        calc E.mul (E.mul (ext.iota.toFun (η x)) (s x)) (E.mul (ext.iota.toFun (η y)) (s y))
            = E.mul (ext.iota.toFun (η x))
                (E.mul (E.mul (s x) (ext.iota.toFun (η y))) (s y)) := by simp only [E.mul_assoc]
          _ = E.mul (ext.iota.toFun (η x))
                (E.mul (E.mul (ext.iota.toFun (η y)) (s x)) (s y)) := by rw [iota_central ext]
          _ = E.mul (E.mul (ext.iota.toFun (η x)) (ext.iota.toFun (η y)))
                (E.mul (s x) (s y)) := by simp only [E.mul_assoc]
          _ = E.mul (ext.iota.toFun (xor (η x) (η y)))
                (E.mul (ext.iota.toFun (ω x y)) (s (H.mul x y))) := by
              rw [iota_mul ext, hs.2 x y]
          _ = E.mul (ext.iota.toFun (xor (xor (η x) (η y)) (ω x y))) (s (H.mul x y)) := by
              rw [← E.mul_assoc, iota_mul ext]
          _ = E.mul (ext.iota.toFun (η (H.mul x y))) (s (H.mul x y)) := by
              rw [hη x y]
              change E.mul (ext.iota.toFun (xor (xor (η x) (η y))
                (xor (xor (η y) (η (H.mul x y))) (η x)))) (s (H.mul x y)) = _
              rw [bool_cobound2]
    }
    refine ⟨σ, ?_⟩
    intro x
    change ext.pi.toFun (E.mul (ext.iota.toFun (η x)) (s x)) = x
    rw [ext.pi.map_mul, pi_iota, H.one_mul, hs.1 x]

private def q8IotaFun : Bool → Q8
  | false => Q8.p1
  | true => Q8.m1

private def q8PiFun : Q8 → Bool × Bool
  | Q8.p1 | Q8.m1 => (false, false)
  | Q8.pi | Q8.mi => (true, false)
  | Q8.pj | Q8.mj => (false, true)
  | Q8.pk | Q8.mk => (true, true)

private def q8Ext : CentralExt V4Grp Q8Grp where
  iota := {
    toFun := q8IotaFun
    map_mul := fun x y => by cases x <;> cases y <;> rfl
  }
  pi := {
    toFun := q8PiFun
    map_mul := fun x y => by cases x <;> cases y <;> rfl
  }
  iota_inj := fun a b h => by cases a <;> cases b <;> first | rfl | cases h
  pi_surj := fun ⟨a, b⟩ => by
    cases a <;> cases b
    · exact ⟨Q8.p1, rfl⟩
    · exact ⟨Q8.pj, rfl⟩
    · exact ⟨Q8.pi, rfl⟩
    · exact ⟨Q8.pk, rfl⟩
  exact := fun e => by
    cases e <;> constructor
    · intro _; exact ⟨false, rfl⟩
    · intro _; rfl
    · intro _; exact ⟨true, rfl⟩
    · intro _; rfl
    · intro h; cases h
    · rintro ⟨z, hz⟩; cases z <;> cases hz
    · intro h; cases h
    · rintro ⟨z, hz⟩; cases z <;> cases hz
    · intro h; cases h
    · rintro ⟨z, hz⟩; cases z <;> cases hz
    · intro h; cases h
    · rintro ⟨z, hz⟩; cases z <;> cases hz
    · intro h; cases h
    · rintro ⟨z, hz⟩; cases z <;> cases hz
    · intro h; cases h
    · rintro ⟨z, hz⟩; cases z <;> cases hz
  central := fun z e => by cases z <;> cases e <;> rfl

private def q8Sec : Bool × Bool → Q8
  | (false, false) => Q8.p1
  | (true, false) => Q8.pi
  | (false, true) => Q8.pj
  | (true, true) => Q8.pk

private lemma q8Sec_schreier : IsSchreierCocycle q8Ext q8Sec w2Gamma3 := by
  constructor
  · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl

private lemma w2Gamma3_not_coboundary : ¬ IsGrp2Coboundary V4Grp w2Gamma3 := by
  rintro ⟨η, hη⟩
  have h1 : false = xor (xor (η (false, true)) (η (true, true))) (η (true, false)) :=
    hη (true, false) (false, true)
  have h2 : true = xor (xor (η (true, false)) (η (true, true))) (η (false, true)) :=
    hη (false, true) (true, false)
  generalize η (true, false) = a at h1 h2
  generalize η (false, true) = b at h1 h2
  generalize η (true, true) = c at h1 h2
  cases a <;> cases b <;> cases c <;> cases h1 <;> cases h2

private lemma q8_adjoint :
    ∀ q : Q8, ∀ a : Fin 3,
      Q8.mul (Q8.mul q (q8Basis a)) (Q8.inv q) =
        if v4DiagSO3 (q8Ext.pi.toFun q) a = 1 then q8Basis a else Q8.mul Q8.m1 (q8Basis a) := by
  intro q a
  rcases a with ⟨n, hn⟩
  match n, hn with
  | 0, _ => cases q <;> rfl
  | 1, _ => cases q <;> rfl
  | 2, _ => cases q <;> rfl

end OMA.S_mo_275514_Proof

open OMA.S_mo_275514 OMA.S_mo_275514_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_275514.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact part1_main
  · exact part1_mobius
  · intro H E ext U g gtilde c hobs
    refine ⟨part2_cocycle ext U g gtilde c hobs,
      part2_indep ext U g gtilde c hobs,
      part2_gauge ext U g gtilde c hobs,
      part2_lift_iff ext U g gtilde c hobs, ?_⟩
    intro V φ
    refine ⟨fun i j hij => hobs.1 (φ.map i) (φ.map j) (φ.map_ov2 i j hij),
      fun i j k h => hobs.2 (φ.map i) (φ.map j) (φ.map k) (φ.map_ov3 i j k h)⟩
  · intro H E ext s ω hs
    refine ⟨part3_cocycle ext s ω hs,
      part3_indep ext s ω hs,
      part3_split_iff ext s ω hs, ?_⟩
    intro U g
    refine ⟨fun i j hij => hs.1 (g.val i j hij), ?_⟩
    intro i j k h
    rw [hs.2, g.cocycle i j k h]
  · refine ⟨q8Ext, q8_adjoint, ?_, ?_, ?_, w2Gamma3_not_coboundary, ?_⟩
    · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
    · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
    · intro s ω hs
      exact part3_indep q8Ext s ω hs q8Sec w2Gamma3 q8Sec_schreier
    · intro c_xx c_xy c_yy ⟨h1, h2⟩
      cases c_xx <;> cases c_xy <;> cases c_yy
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · cases h1
      · cases h2
      · cases h1
      · cases h1
      · cases h2
      · cases h1
      · exact Or.inr ⟨rfl, rfl, rfl⟩
