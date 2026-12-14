import OMAStatements.S_mo_165736

open OMA.S_mo_165736

namespace FlagProof

noncomputable def e (i : Fin 3) : Vec := fun j => if j = i then 1 else 0

lemma ene (i : Fin 3) : e i ≠ 0 := by
  intro h
  simpa [e] using congrFun h i

lemma pair (x : Vec) : pairing (e 2) x = x 2 := by
  simp [pairing, e]

noncomputable def shear (i j : Fin 3) (h : i ≠ j) (t : ℂ) : Vec ≃ₗ[ℂ] Vec :=
  LinearEquiv.transvection (f := LinearMap.proj i) (v := t • e j)
    (by simp [e, h])

lemma coord (i j : Fin 3) (h : i ≠ j) (t : ℂ) (x : Vec) (k : Fin 3) :
    shear i j h t x k = x k + x i * (t * e j k) := by
  rfl

lemma distinct (i j : Fin 3) (h : i ≠ j) (d : Fin 4)
    (hi : i.val < d.val) (hj : d.val ≤ j.val) :
    Function.Injective (fun t => cut (shear i j h t) d) := by
  intro s t he
  have hm : shear i j h s (e i) ∈ cut (shear i j h s) d := by
    refine ⟨e i, ?_, rfl⟩
    intro k hk
    simp [e, show k ≠ i by intro hk'; subst k; omega]
  change cut (shear i j h s) d = cut (shear i j h t) d at he
  rw [he] at hm
  obtain ⟨x, hx, eq⟩ := hm
  have xi : x i = 1 := by
    simpa [coord, e, h] using congrFun eq i
  have xj : x j = 0 := hx j hj
  simpa [coord, e, xi, xj, h.symm] using (congrFun eq j).symm

lemma vary {D : Finset (Fin 4)} {p q : D} {a b : Vec}
    (hf : Finite (Fiber D p q a b)) (k : D) (g : ℂ → Vec ≃ₗ[ℂ] Vec)
    (inj : Function.Injective (fun t => cut (g t) k.val))
    (ha : ∀ t, a ∈ cut (g t) p.val)
    (hb : ∀ t, ∀ x ∈ cut (g t) q.val, pairing b x = 0) : False := by
  let f : ℂ → Fiber D p q a b := fun t =>
    ⟨fun l => cut (g t) l.val, ⟨g t, fun _ => rfl⟩, ha t, hb t⟩
  refine Infinite.not_finite (Finite.of_injective f ?_)
  intro s t eq
  exact inj (congrFun (congrArg Subtype.val eq) k)

end FlagProof

open FlagProof

theorem OMA.solution : type_of% @OMA.S_mo_165736.main := by
  intro D _ _ p q onto small
  have hp : 0 < p.val.val := by
    by_contra! h
    obtain ⟨⟨F, ⟨g, hg⟩, ha, _⟩⟩ := (onto (e 0) 0).mpr (by simp [pairing])
    rw [hg] at ha
    obtain ⟨x, hx, eq⟩ := ha
    have hz : x = 0 := funext fun i => hx i (by omega)
    exact ene 0 (eq.symm.trans (by rw [hz, map_zero]))
  have hq : q.val.val ≤ 2 := by
    by_contra! h
    obtain ⟨⟨F, ⟨g, hg⟩, _, hb⟩⟩ := (onto 0 (e 2)).mpr (by simp [pair])
    rw [hg] at hb
    have hz := hb (e 2) ⟨g.symm (e 2), by intro i hi; omega, g.apply_symm_apply _⟩
    rw [pair] at hz
    simp [e] at hz
  by_cases h : p.val.val = 1
  · have hf := small 0 (e 2) (by simp [pair]) (by simp [orbitCodim, ene])
    refine vary hf p (shear 0 1 (by decide))
      (distinct 0 1 (by decide) _ (by omega) (by omega)) ?_ ?_
    · intro t
      exact ⟨0, fun _ _ => rfl, map_zero _⟩
    · rintro t _ ⟨x, hx, rfl⟩
      rw [pair, coord]
      simp [e, show x 2 = 0 from hx 2 hq]
  have hq' : 2 ≤ q.val.val := by
    by_contra! h'
    have hz := (onto (e 1) (e 1)).mp (by
      let g := LinearEquiv.refl ℂ Vec
      refine ⟨⟨fun k => cut g k.val, ⟨g, fun _ => rfl⟩, ⟨e 1, ?_, rfl⟩, ?_⟩⟩
      · intro i hi
        simp [e, show i ≠ 1 by intro he; subst i; omega]
      · rintro _ ⟨x, hx, rfl⟩
        change pairing (e 1) x = 0
        simp [pairing, e, show x 1 = 0 from hx 1 (by omega)])
    simp [pairing, e] at hz
  have hf := small (e 0) 0 (by simp [pairing]) (by simp [orbitCodim, ene])
  refine vary hf q (shear 1 2 (by decide))
    (distinct 1 2 (by decide) _ (by omega) (by omega)) ?_ ?_
  · intro t
    refine ⟨e 0, ?_, ?_⟩
    · intro i hi
      simp [e, show i ≠ 0 by intro he; subst i; omega]
    · funext i
      simp [coord, e]
  · intros
    simp [pairing]
