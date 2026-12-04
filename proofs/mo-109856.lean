import OMAStatements.S_mo_109856

open OMA.S_mo_109856

namespace PackingCounterexample

abbrev Q := QuaternionGroup 2
abbrev C := Multiplicative (ZMod 8)

def tq : Q := QuaternionGroup.a 2
def tc : C := Multiplicative.ofAdd 4

def Coord (g : Type) [Group g] (t : g) : Prop :=
  t ≠ 1 ∧ ∀ x : g, x ≠ 1 → t ∈ Subgroup.zpowers x

lemma q_power : ∀ x : Q, x = 1 ∨ x = tq ∨ x ^ (2 : ℕ) = tq := by decide
lemma c_power : ∀ x : C, x = 1 ∨ x = tc ∨ x ^ (2 : ℕ) = tc ∨ x ^ (4 : ℕ) = tc := by decide

lemma q_coord : Coord Q tq := by
  refine ⟨by decide, fun x hx => ?_⟩
  rcases q_power x with h | h | h
  · contradiction
  · exact Subgroup.mem_zpowers_iff.mpr ⟨1, by simpa using h⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨2, by simpa using h⟩

lemma c_coord : Coord C tc := by
  refine ⟨by decide, fun x hx => ?_⟩
  rcases c_power x with h | h | h | h
  · contradiction
  · exact Subgroup.mem_zpowers_iff.mpr ⟨1, by simpa using h⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨2, by simpa using h⟩
  · exact Subgroup.mem_zpowers_iff.mpr ⟨4, by simpa using h⟩

def qToC : Q → C
  | .a i => Multiplicative.ofAdd (2 * (i.val : ZMod 8))
  | .xa i => Multiplicative.ofAdd (2 * (i.val : ZMod 8) + 1)

lemma qToC_inj : Function.Injective qToC := by decide
lemma qToC_surj : Function.Surjective qToC := by decide
lemma qToC_mul : ∀ x, qToC (tq * x) = tc * qToC x := by decide

noncomputable def eQC : Q ≃ C := Equiv.ofBijective qToC ⟨qToC_inj, qToC_surj⟩

lemma not_iso : ¬ Nonempty (Q ≃* C) := by
  rintro ⟨e⟩
  let a : Q := QuaternionGroup.a 1
  let b : Q := QuaternionGroup.xa 0
  have hn : a * b ≠ b * a := by decide
  apply hn
  apply e.injective
  simp only [map_mul]
  exact mul_comm _ _

open MulAction

lemma free_at {G X : Type} [Group G] [MulAction G X] {t : G}
    (ht : Coord G t) {x : X} (hx : t • x ≠ x) :
    Function.Injective (fun g : G => g • x) := by
  intro a b hab
  change a • x = b • x at hab
  by_contra hn
  have hn' : a⁻¹ * b ≠ 1 := by simpa [inv_mul_eq_one] using hn
  have hs : a⁻¹ * b ∈ stabilizer G x := by
    change (a⁻¹ * b) • x = x
    rw [mul_smul, ← hab, ← mul_smul, inv_mul_cancel, one_smul]
  exact hx (show t ∈ stabilizer G x from
    (Subgroup.zpowers_le.mpr hs) (ht.2 _ hn'))

noncomputable def orbitEquiv {G X : Type} [Group G] [MulAction G X] {t : G}
    (ht : Coord G t) {x : X} (hx : t • x ≠ x) : G ≃ orbit G x :=
  Equiv.ofBijective (fun g => ⟨g • x, mem_orbit x g⟩)
    ⟨fun _ _ h => free_at ht hx (congrArg Subtype.val h),
     fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩

def conjPerm {X Y : Type} (e : X ≃ Y) : Equiv.Perm X →* Equiv.Perm Y where
  toFun := e.permCongr
  map_one' := by ext x; change e (e.symm x) = x; simp
  map_mul' := by
    intro a b
    ext x
    change e (a (b (e.symm x))) = e (a (e.symm (e (b (e.symm x)))))
    rw [Equiv.symm_apply_apply]

noncomputable def orbitAction {G H X : Type} [Group G] [Group H] [MulAction G X] {t : G}
    (ht : Coord G t) (e : G ≃ H) (x : X) : H →* Equiv.Perm (orbit G x) := by
  classical
  exact if hx : t • x ≠ x then
    (conjPerm (e.symm.trans (orbitEquiv ht hx))).comp (MulAction.toPermHom H H)
  else 1

lemma orbitAction_mark {G H X : Type} [Group G] [Group H] [MulAction G X]
    {t : G} {u : H} (ht : Coord G t) (e : G ≃ H)
    (he : ∀ g, e (t * g) = u * e g) (x : X) (y : orbit G x) :
    ((orbitAction ht e x u) y : X) = t • (y : X) := by
  classical
  unfold orbitAction
  split
  next hx =>
    let E := e.symm.trans (orbitEquiv ht hx)
    let v := E.symm y
    have hy : E v = y := E.apply_symm_apply y
    have hev : e.symm (u * v) = t * e.symm v := by
      apply e.injective
      simp [he]
    change (e.symm (u * v)) • x = t • (y : X)
    rw [hev, mul_smul]
    exact congrArg (t • ·) (congrArg Subtype.val hy)
  next hx =>
    obtain ⟨y, g, hg⟩ := y
    change y = t • y
    have hz : t • (g • x) = g • x := by
      by_contra hm
      have hh := free_at ht hm (show g⁻¹ • (g • x) = (t * g⁻¹) • (g • x) by
        rw [mul_smul, ← mul_smul, inv_mul_cancel, one_smul]
        exact (not_ne_iff.mp hx).symm)
      exact ht.1 (mul_right_cancel (by simpa only [one_mul] using hh.symm : t * g⁻¹ = 1 * g⁻¹))
    exact hg ▸ hz.symm

lemma orbitAction_inj {G H X : Type} [Group G] [Group H] [MulAction G X] {t : G}
    (ht : Coord G t) (e : G ≃ H) {x : X} (hx : t • x ≠ x) :
    Function.Injective (orbitAction ht e x) := by
  classical
  unfold orbitAction
  rw [dif_pos hx]
  intro a b hab
  have hh := (e.symm.trans (orbitEquiv ht hx)).permCongr.injective hab
  exact (by simpa using Equiv.congr_fun hh (1 : H) : a = b)

def sigmaPerm {I : Type} {Y : I → Type} {H : Type} [Group H]
    (f : ∀ i, H →* Equiv.Perm (Y i)) : H →* Equiv.Perm (Σ i, Y i) where
  toFun h := Equiv.sigmaCongrRight fun i => f i h
  map_one' := by
    apply Equiv.ext
    rintro ⟨i, y⟩
    change Sigma.mk i (f i 1 y) = Sigma.mk i y
    rw [map_one]
    rfl
  map_mul' := by
    intro a b
    apply Equiv.ext
    rintro ⟨i, y⟩
    change Sigma.mk i (f i (a * b) y) = Sigma.mk i (f i a (f i b y))
    rw [map_mul]
    rfl

lemma transfer {G H X : Type} [Group G] [Group H] {t : G} {u : H}
    (ht : Coord G t) (e : G ≃ H) (he : ∀ g, e (t * g) = u * e g)
    (f : G →* Equiv.Perm X) (hf : Function.Injective f) :
    ∃ k : H →* Equiv.Perm X, Function.Injective k ∧ k u = f t := by
  classical
  let _ : MulAction G X := {
    smul := fun g x => f g x
    one_smul := fun x => by change f 1 x = x; rw [map_one]; rfl
    mul_smul := fun g g' x => by change f (g * g') x = f g (f g' x); rw [map_mul]; rfl }
  let E := selfEquivSigmaOrbits G X
  let F := sigmaPerm (fun i : orbitRel.Quotient G X => orbitAction ht e i.out)
  have heval (p : Σ i : orbitRel.Quotient G X, orbit G i.out) :
      E.symm p = (p.2 : X) := by
    rcases p with ⟨i, y⟩
    rfl
  have hm : ∃ i : orbitRel.Quotient G X, t • i.out ≠ i.out := by
    by_contra! h
    apply ht.1
    apply hf
    rw [map_one]
    apply Equiv.ext
    intro x
    have hx : ((E x).2 : X) = x := (heval (E x)).symm.trans (E.symm_apply_apply x)
    have hfix := orbitAction_mark ht e he (E x).1.out (E x).2
    have hz : orbitAction ht e (E x).1.out u = 1 := by
      unfold orbitAction
      rw [dif_neg (not_not_intro (h (E x).1)), MonoidHom.one_apply]
    rw [hz] at hfix
    change ((E x).2 : X) = t • ((E x).2 : X) at hfix
    change t • x = x
    simpa only [hx] using hfix.symm
  refine ⟨(conjPerm E.symm).comp F, ?_, ?_⟩
  · intro a b hab
    obtain ⟨i, hi⟩ := hm
    have hF : F a = F b := E.symm.permCongr.injective hab
    apply orbitAction_inj ht e hi
    apply Equiv.ext
    intro y
    have hy := Equiv.congr_fun hF ⟨i, y⟩
    exact (Sigma.mk.inj_iff.mp hy).2 |> eq_of_heq
  · apply Equiv.ext
    intro x
    have hx : ((E x).2 : X) = x := (heval (E x)).symm.trans (E.symm_apply_apply x)
    change E.symm (F u (E x)) = t • x
    rw [heval, ← hx]
    exact orbitAction_mark ht e he (E x).1.out (E x).2

lemma same_marker {P : Type} [Group P] {z w w' : P}
    (hw : w ≠ 1) (hw' : w' ≠ 1) (hs : w ^ (2 : ℕ) = 1) (hs' : w' ^ (2 : ℕ) = 1)
    (h : z = w ∨ z ^ (2 : ℕ) = w ∨ z ^ (4 : ℕ) = w)
    (h' : z = w' ∨ z ^ (2 : ℕ) = w' ∨ z ^ (4 : ℕ) = w') : w = w' := by
  classical
  have hp : z ^ (4 : ℕ) = (z ^ (2 : ℕ)) ^ (2 : ℕ) := pow_mul z 2 2
  let v := if z ^ (2 : ℕ) = 1 then z else if z ^ (4 : ℕ) = 1 then z ^ (2 : ℕ) else z ^ (4 : ℕ)
  have hv (y : P) (hy : y ≠ 1) (hy2 : y ^ (2 : ℕ) = 1)
      (hz : z = y ∨ z ^ (2 : ℕ) = y ∨ z ^ (4 : ℕ) = y) : v = y := by
    rcases hz with h | h | h
    · simp [v, h, hy2]
    · have h4 : z ^ (4 : ℕ) = 1 := by rw [hp, h, hy2]
      simp [v, h, hy, h4]
    · have h4 : z ^ (4 : ℕ) ≠ 1 := h.trans_ne hy
      have h2 : z ^ (2 : ℕ) ≠ 1 := fun hh => h4 (by rw [hp, hh, one_pow])
      dsimp only [v]
      rw [if_neg h2, if_neg h4, h]
  exact (hv w hw hs h).symm.trans (hv w' hw' hs' h')

lemma ranges_disjoint {H P : Type} [Group H] [Group P] {u : H}
    (hu : u ≠ 1) (hu2 : u ^ (2 : ℕ) = 1)
    (huP : ∀ x : H, x ≠ 1 → x = u ∨ x ^ (2 : ℕ) = u ∨ x ^ (4 : ℕ) = u)
    {f k : H →* P} (hf : Function.Injective f) (hk : Function.Injective k)
    (hne : f u ≠ k u) : f.range ⊓ k.range = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  change z = 1
  by_contra h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hz
  have hmarker (m : H →* P) (x : H) (hx : m x = z) :
      z = m u ∨ z ^ (2 : ℕ) = m u ∨ z ^ (4 : ℕ) = m u := by
    have hn : x ≠ 1 := by
      intro he
      apply h
      rw [← hx, he, map_one]
    rcases huP x hn with e | e | e
    · exact Or.inl (by rw [← hx, e])
    · exact Or.inr (Or.inl (by rw [← hx, ← map_pow, e]))
    · exact Or.inr (Or.inr (by rw [← hx, ← map_pow, e]))
  apply hne
  exact same_marker
    (fun h => hu (hf (h.trans f.map_one.symm)))
    (fun h => hu (hk (h.trans k.map_one.symm)))
    (by rw [← map_pow, hu2, map_one])
    (by rw [← map_pow, hu2, map_one])
    (hmarker f a ha) (hmarker k b hb)

def HasPacking (G P : Type) [Group G] [Group P] (m : ℕ) : Prop :=
  ∃ family : Finset (Subgroup P),
    family.card = m ∧
      (∀ K ∈ family, Nonempty (G ≃* ↥K)) ∧
      (∀ K ∈ family, ∀ L ∈ family, K ≠ L → K ⊓ L = ⊥)

lemma transfer_packing {G H X : Type} [Group G] [Group H] {t : G} {u : H}
    (ht : Coord G t) (e : G ≃ H) (he : ∀ g, e (t * g) = u * e g)
    (hu : u ≠ 1) (hu2 : u ^ (2 : ℕ) = 1)
    (huP : ∀ x : H, x ≠ 1 → x = u ∨ x ^ (2 : ℕ) = u ∨ x ^ (4 : ℕ) = u)
    {m : ℕ} (hm : HasPacking G (Equiv.Perm X) m) : HasPacking H (Equiv.Perm X) m := by
  classical
  obtain ⟨family, hcard, hcopy, hdisj⟩ := hm
  let iso (K : {K // K ∈ family}) : G ≃* ↥(K : Subgroup (Equiv.Perm X)) :=
    Classical.choice (hcopy K K.2)
  let f (K : {K // K ∈ family}) : G →* Equiv.Perm X := K.1.subtype.comp (iso K).toMonoidHom
  have hf (K : {K // K ∈ family}) : Function.Injective (f K) :=
    Subtype.val_injective.comp (iso K).injective
  choose k hk hku using fun K => transfer ht e he (f K) (hf K)
  have hne (K L : {K // K ∈ family}) (hKL : K ≠ L) : k K u ≠ k L u := by
    intro heq
    have hi : f K t ∈ (K.1 ⊓ L.1 : Subgroup (Equiv.Perm X)) :=
      ⟨(iso K t).property, by rw [← hku K, heq, hku L]; exact (iso L t).property⟩
    rw [hdisj K K.2 L L.2 (fun h => hKL (Subtype.ext h))] at hi
    exact ht.1 (hf K ((Subgroup.mem_bot.mp hi).trans (f K).map_one.symm))
  let J (K : {K // K ∈ family}) := (k K).range
  have hd (K L : {K // K ∈ family}) (hKL : K ≠ L) : J K ⊓ J L = ⊥ :=
    ranges_disjoint hu hu2 huP (hk K) (hk L) (hne K L hKL)
  have hj : Function.Injective J := by
    intro K L heq
    by_contra hn
    have hi : k K u ∈ J K := ⟨u, rfl⟩
    have hh : k K u ∈ J K ⊓ J L := ⟨hi, heq ▸ hi⟩
    rw [hd K L hn] at hh
    exact hu (hk K ((Subgroup.mem_bot.mp hh).trans (k K).map_one.symm))
  refine ⟨family.attach.map ⟨J, hj⟩, by simpa using hcard, ?_, ?_⟩
  · intro K hK
    obtain ⟨L, _, rfl⟩ := Finset.mem_map.mp hK
    exact ⟨MonoidHom.ofInjective (hk L)⟩
  · intro K hK L hL hKL
    obtain ⟨K', _, rfl⟩ := Finset.mem_map.mp hK
    obtain ⟨L', _, rfl⟩ := Finset.mem_map.mp hL
    exact hd K' L' (fun h => hKL (congrArg J h))

lemma tc_sq : tc ^ (2 : ℕ) = 1 := by decide
lemma tq_sq : tq ^ (2 : ℕ) = 1 := by decide

lemma c_mark (x : C) (hx : x ≠ 1) : x = tc ∨ x ^ (2 : ℕ) = tc ∨ x ^ (4 : ℕ) = tc :=
  (c_power x).resolve_left hx

lemma q_mark (x : Q) (hx : x ≠ 1) : x = tq ∨ x ^ (2 : ℕ) = tq ∨ x ^ (4 : ℕ) = tq := by
  rcases (q_power x).resolve_left hx with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma eQC_mul (g : Q) : eQC (tq * g) = tc * eQC g := qToC_mul g

lemma eCQ_mul (g : C) : eQC.symm (tc * g) = tq * eQC.symm g := by
  apply eQC.injective
  simp [eQC_mul]

lemma packing_eq : packingNumber Q = packingNumber C := by
  funext n
  unfold packingNumber
  congr 1
  ext m
  change HasPacking Q (Equiv.Perm (Fin n)) m ↔ HasPacking C (Equiv.Perm (Fin n)) m
  exact ⟨transfer_packing q_coord eQC eQC_mul c_coord.1 tc_sq c_mark,
    transfer_packing c_coord eQC.symm eCQ_mul q_coord.1 tq_sq q_mark⟩

end PackingCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109856.main) := by
  intro h
  exact PackingCounterexample.not_iso
    (h.1 PackingCounterexample.Q PackingCounterexample.C PackingCounterexample.packing_eq)
