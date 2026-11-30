import OMAStatements.S_mo_163041

namespace OMA

private theorem extensionCoordinates {A E G : Type} [Group A] [Group E] [Group G]
    (S : GroupExtension A E G) (e b : E) (h : S.rightHom e = S.rightHom b) :
    ∃ a : A, S.inl a * b = e := by
  have hm : e * b⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h,
      mul_inv_cancel]
  obtain ⟨a, ha⟩ := hm
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

private theorem extensionFinite {A E G : Type} [Group A] [Group E] [Group G]
    [Finite A] [Finite G] (S : GroupExtension A E G) : Finite E := by
  let b : G → E := fun g => (S.rightHom_surjective g).choose
  have hb (g : G) : S.rightHom (b g) = g := (S.rightHom_surjective g).choose_spec
  apply Finite.of_surjective (f := fun z : A × G => S.inl z.1 * b z.2)
  intro e
  obtain ⟨a, ha⟩ := extensionCoordinates S e (b (S.rightHom e)) (hb _).symm
  exact ⟨(a, S.rightHom e), ha⟩

private theorem splitOfSameAction {A G E₁ E₂ : Type}
    [Group A] [Finite A] [Group G] [Finite G] [Group E₁] [Group E₂]
    (S₁ : GroupExtension A E₁ G) (S₂ : GroupExtension A E₂ G)
    (action : ∀ e₁ e₂, S₁.rightHom e₁ = S₂.rightHom e₂ →
      S₁.conjAct e₁ = S₂.conjAct e₂)
    (s : S₁.Splitting) (iso : E₁ ≃* E₂) : Nonempty S₂.Splitting := by
  classical
  have : Finite E₂ := extensionFinite S₂
  have : Finite (G →* E₂) := Finite.of_injective (fun f => (f : G → E₂))
    DFunLike.coe_injective
  let b (q : G →* G) : G →* E₂ :=
    Classical.epsilon (fun h => S₂.rightHom.comp h = q)
  have hb (f : G →* E₂) : S₂.rightHom.comp (b (S₂.rightHom.comp f)) =
      S₂.rightHom.comp f := Classical.epsilon_spec (p := fun h => S₂.rightHom.comp h = S₂.rightHom.comp f) ⟨f, rfl⟩
  let d (f : G →* E₂) (x : G) : A :=
    (extensionCoordinates S₂ (f x) (b (S₂.rightHom.comp f) x)
      (DFunLike.congr_fun (hb f) x).symm).choose
  have hd (f : G →* E₂) (x : G) :
      S₂.inl (d f x) * b (S₂.rightHom.comp f) x = f x :=
    (extensionCoordinates S₂ (f x) (b (S₂.rightHom.comp f) x)
      (DFunLike.congr_fun (hb f) x).symm).choose_spec
  let k (f : G →* E₂) := s.toMonoidHom.comp (S₂.rightHom.comp f)
  have hk (f : G →* E₂) (x : G) : S₁.rightHom (k f x) = S₂.rightHom (f x) :=
    s.rightInverse_rightHom _
  have hact (f : G →* E₂) (x : G) :
      S₁.conjAct (k f x) = S₂.conjAct (b (S₂.rightHom.comp f) x) :=
    action _ _ ((hk f x).trans (DFunLike.congr_fun (hb f) x).symm)
  have hd_one (f : G →* E₂) : d f 1 = 1 := by
    apply S₂.inl_injective
    simpa only [map_one, mul_one] using hd f 1
  have hd_mul (f : G →* E₂) (x y : G) :
      d f (x * y) = d f x * S₂.conjAct (b (S₂.rightHom.comp f) x) (d f y) := by
    let c := b (S₂.rightHom.comp f)
    apply S₂.inl_injective
    apply mul_right_cancel (b := c (x * y))
    calc
      S₂.inl (d f (x * y)) * c (x * y) = f (x * y) := hd f _
      _ = (S₂.inl (d f x) * c x) * (S₂.inl (d f y) * c y) := by
        rw [map_mul, ← hd f x, ← hd f y]
      _ = S₂.inl (d f x * S₂.conjAct (c x) (d f y)) * c (x * y) := by
        rw [map_mul S₂.inl, S₂.inl_conjAct_comm, map_mul c]
        group
  let lift (f : G →* E₂) : G →* E₁ :=
    { toFun := fun x => S₁.inl (d f x) * k f x
      map_one' := by simp only [hd_one, map_one, mul_one]
      map_mul' := fun x y => by
        rw [hd_mul, ← hact, map_mul S₁.inl, S₁.inl_conjAct_comm, map_mul (k f)]
        group }
  have hl (f : G →* E₂) (x : G) : S₁.rightHom (lift f x) = S₂.rightHom (f x) := by
    change S₁.rightHom (S₁.inl (d f x) * k f x) = _
    rw [map_mul, S₁.rightHom_inl, one_mul, hk]
  have hinj : Function.Injective lift := by
    intro f g h
    have hq : S₂.rightHom.comp f = S₂.rightHom.comp g := by
      ext x
      exact (hl f x).symm.trans ((congrArg (fun k : G →* E₁ => S₁.rightHom (k x)) h).trans (hl g x))
    ext x
    have hc : k f x = k g x := by simp only [k, hq]
    have ha : d f x = d g x := by
      apply S₁.inl_injective
      apply mul_right_cancel (b := k f x)
      change lift f x = S₁.inl (d g x) * k f x
      rw [h, hc]
      rfl
    rw [← hd f x, ← hd g x, ha, hq]
  let embed : (G →* E₂) → (G →* E₂) := fun f => iso.toMonoidHom.comp (lift f)
  have hembed : Function.Injective embed := by
    intro f g h
    apply hinj
    ext x
    exact iso.injective (DFunLike.congr_fun h x)
  obtain ⟨f, hf⟩ := Finite.surjective_of_injective hembed
    (iso.toMonoidHom.comp s.toMonoidHom)
  refine ⟨GroupExtension.Splitting.mk f ?_⟩
  intro x
  have hx : lift f x = s x := iso.injective (DFunLike.congr_fun hf x)
  change S₂.rightHom (f x) = x
  rw [← hl f x, hx]
  exact s.rightInverse_rightHom x

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163041.main) := by
  rintro ⟨A, G, E₁, E₂, iA, fA, iG, fG, iE₁, iE₂, S₁, S₂,
    action, ⟨s⟩, nonsplit, ⟨iso⟩⟩
  exact (OMA.splitOfSameAction S₁ S₂ action s iso).elim nonsplit.false

