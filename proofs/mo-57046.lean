import OMAStatements.S_mo_57046
import Mathlib

open OMA.S_mo_57046
namespace SplitResolution
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

def lin (f : M → N) (h : IsRLinear R f) : M →ₗ[R] N :=
  { toFun := f, map_add' := h.1, map_smul' := h.2 }

lemma proj [Module.Projective R P] : IsProjectiveMod R P := by
  intro X Y _ _ _ _ d f hd hs hf
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (lin d hd) (lin f hf) hs
  exact ⟨g, ⟨map_add g, map_smul g⟩, fun p => DFunLike.congr_fun hg p⟩

lemma splitFree {n : ℕ} (d : (Fin n → R) →ₗ[R] P)
    (hp : IsProjectiveMod R P) (hs : Function.Surjective d) :
    IsProjectiveMod R d.ker ∧ Nonempty ((P × d.ker) ≃ₗ[R] (Fin n → R)) := by
  obtain ⟨s, hl, hr⟩ := hp _ _ d id ⟨map_add d, map_smul d⟩ hs
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let t := lin s hl
  have ht (x : P) : d (t x) = x := hr x
  let q := (LinearMap.id - t.comp d).codRestrict d.ker (by
    intro x
    change d (x - t (d x)) = 0
    rw [map_sub, ht, sub_self])
  have : Module.Projective R d.ker := Module.Projective.of_split d.ker.subtype q (by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val - t (d x.val) = x.val
    rw [show d x.val = 0 from x.property, map_zero, sub_zero])
  refine ⟨proj, ⟨{ toLinearMap := t.coprod d.ker.subtype
                   invFun := fun x => (d x, q x)
                   left_inv := ?_
                   right_inv := ?_ }⟩⟩
  · rintro ⟨p, x⟩
    have h : d (t p + x.val) = p := by
      rw [map_add, ht, show d x.val = 0 from x.property, add_zero]
    refine Prod.ext h (Subtype.ext ?_)
    change t p + x.val - t (d (t p + x.val)) = x.val
    rw [h, add_sub_cancel_left]
  · intro x
    change t (d x) + (x - t (d x)) = x
    exact add_sub_cancel _ _

lemma stable (r : ℕ) (m : Fin r → ℕ) (hp : IsProjectiveMod R P)
    (h : HasFreeResolution R P r m) :
    ∃ a b : ℕ, Nonempty ((P × (Fin a → R)) ≃ₗ[R] (Fin b → R)) := by
  induction r generalizing P with
  | zero =>
    rw [HasFreeResolution] at h
    have : Subsingleton P := ⟨fun x y => (h x).trans (h y).symm⟩
    exact ⟨0, 0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  | succ r ih =>
    cases r with
    | zero =>
      rw [HasFreeResolution] at h
      obtain ⟨f, hf, hs, hi⟩ := h
      let d := lin f hf
      have hb : Function.Bijective d :=
        ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hi), hs⟩
      exact ⟨0, m 0, ⟨LinearEquiv.prodUnique.trans (LinearEquiv.ofBijective d hb).symm⟩⟩
    | succ r =>
      rw [HasFreeResolution] at h
      obtain ⟨f, ds, hf, hl, hs, he, hx, ht⟩ := h
      let d := lin f hf
      obtain ⟨hk, ⟨E⟩⟩ := splitFree d hp hs
      let g := (lin (ds 0) (hl 0)).codRestrict d.ker
        (fun x => (he _).mpr ⟨x, rfl⟩)
      have sg : Function.Surjective g := by
        intro x
        obtain ⟨y, hy⟩ := (he x.val).mp x.property
        exact ⟨y, Subtype.ext hy⟩
      have zg (x) : g x = 0 ↔ ds 0 x = 0 :=
        ⟨fun eq => congrArg Subtype.val eq, fun eq => Subtype.ext eq⟩
      have tail : HasFreeResolution R d.ker (r + 1) (fun i => m i.succ) := by
        cases r with
        | zero =>
          rw [HasFreeResolution]
          exact ⟨g, ⟨map_add g, map_smul g⟩, sg, fun x eq => ht x ((zg x).mp eq)⟩
        | succ r =>
          rw [HasFreeResolution]
          exact ⟨g, fun i => ds i.succ, ⟨map_add g, map_smul g⟩, fun i => hl i.succ,
            sg, fun x => (zg x).trans (hx 0 x), fun i => hx i.succ, ht⟩
      obtain ⟨a, b, ⟨F⟩⟩ := ih _ hk tail
      refine ⟨b, m 0 + a, ⟨?_⟩⟩
      exact (LinearEquiv.prodCongr (LinearEquiv.refl R P) F.symm).trans
        ((LinearEquiv.prodAssoc R _ _ _).symm.trans
          ((E.prodCongr (LinearEquiv.refl R _)).trans
            ((AlgEquiv.sumArrowEquivProdArrow (Fin (m 0)) (Fin a) R R).toLinearEquiv.symm.trans
              (LinearEquiv.piCongrLeft R (fun _ => R) finSumFinEquiv))))

lemma resolve (hp : IsProjectiveMod R P) (r : ℕ) (m : Fin r → ℕ)
    (h : HasFreeResolution R P r m) : IsStablyFree R P := by
  obtain ⟨a, b, ⟨E⟩⟩ := stable r m hp h
  refine ⟨a, b, fun p v => E (p,v), fun w => (E.symm w).1, fun w => (E.symm w).2,
    fun p q v w => map_add E (p,v) (q,w), fun r p v => map_smul E r (p,v), ?_, ?_, ?_,
    fun w => E.apply_symm_apply w⟩
  · intro x y
    dsimp only
    rw [map_add]
    exact ⟨rfl, rfl⟩
  · intro r x
    dsimp only
    rw [map_smul]
    exact ⟨rfl, rfl⟩
  · intro p v
    dsimp only
    rw [E.symm_apply_apply]
    exact ⟨rfl, rfl⟩

lemma obstruction {k : Type} [Field k] (e : R) (u v : R →+* k)
    (hu : u e = 1) (hv : v e = 0) (i : P →ₗ[R] R) (p : R →ₗ[R] P)
    (hi : ∀ x, p (i x) = x) (he : ∀ x, i (p x) = e * x) :
    ¬ IsStablyFree R P := by
  rintro ⟨a, b, f, g, j, ha, hs, ga, gs, hl, hr⟩
  have : Nontrivial R := ⟨⟨e, 0, fun h => one_ne_zero (α := k)
    (hu.symm.trans ((congrArg u h).trans (map_zero u)))⟩⟩
  let F : (P × (Fin a → R)) →ₗ[R] (Fin b → R) :=
    { toFun := fun x => f x.1 x.2
      map_add' := fun x y => ha x.1 y.1 x.2 y.2
      map_smul' := fun r x => hs r x.1 x.2 }
  let G : (Fin b → R) →ₗ[R] (P × (Fin a → R)) :=
    { toFun := fun x => (g x, j x)
      map_add' := fun x y => Prod.ext (ga x y).1 (ga x y).2
      map_smul' := fun r x => Prod.ext (gs r x).1 (gs r x).2 }
  let I := (i.prodMap (LinearMap.id : (Fin a → R) →ₗ[R] _)).comp G
  let J := F.comp (p.prodMap (LinearMap.id : (Fin a → R) →ₗ[R] _))
  have h₁ : J.comp I = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change f (p (i (g x))) (j x) = x
    rw [hi, hr]
  have h₂ : I.comp J = (e • (LinearMap.id : R →ₗ[R] R)).prodMap LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change (i (g (f (p x) y)), j (f (p x) y)) = (e * x, y)
    rw [(hl _ _).1, (hl _ _).2, he]
  have eq := LinearMap.trace_comp_comm' I J
  rw [h₁, h₂, LinearMap.trace_prodMap', map_smul, LinearMap.trace_id,
    LinearMap.trace_id, LinearMap.trace_id, Module.finrank_self, Nat.cast_one,
    smul_eq_mul, mul_one] at eq
  have eu := congrArg u eq
  have ev := congrArg v eq
  rw [map_natCast, map_add, hu, map_natCast] at eu
  rw [map_natCast, map_add, hv, map_natCast] at ev
  exact one_ne_zero (add_right_cancel (eu.symm.trans ev))

end SplitResolution

open SplitResolution

theorem OMA.solution : type_of% @OMA.S_mo_57046.main := by
  refine ⟨?_, ?_, fun _ _ _ _ _ => resolve, ?_⟩
  · intro A _ x y hx hy
    refine ⟨fun c h => hx c h.2, ?_⟩
    intro a b
    constructor
    · intro h
      obtain ⟨c, rfl⟩ := hy a b h
      refine ⟨c, sub_eq_zero.mp (hx _ ?_), rfl⟩
      linear_combination h
    · rintro ⟨c, rfl, rfl⟩
      ring
  · intro k _ h
    refine ⟨?_, ?_, fun a => by simp [ktDiff]⟩
    · intro n a
      unfold ktDiff
      split_ifs <;> first | omega | simp
    · intro n a hn
      by_cases he : n % 2 = 0
      · have ho : (n - 1) % 2 = 1 := by omega
        have hd : (n - 1) / 2 + 1 = n / 2 := by omega
        simp only [ktDiff, ktHomotopy, if_pos he, if_pos ho, hd,
          if_neg (show (n + 1) % 2 ≠ 0 by omega), zero_add]
        exact inv_mul_cancel_left₀ (h _ (by omega)) a
      · have ho : n % 2 = 1 := by omega
        have hd : (n + 1) / 2 = n / 2 + 1 := by omega
        simp only [ktDiff, ktHomotopy, if_neg he, if_pos ho, hd,
          if_pos (show (n + 1) % 2 = 0 by omega),
          if_neg (show (n - 1) % 2 ≠ 1 by omega), add_zero]
        exact mul_inv_cancel_left₀ (h _ (by omega)) a
  · intro B k P _ _ _ _ e u v i p hu hv h₁ h₂ hi hp hr he
    have : Module.Projective B P :=
      Module.Projective.of_split (lin i hi) (lin p hp) (LinearMap.ext hr)
    have hproj : IsProjectiveMod B P := proj
    let U : B →+* k := RingHom.mk' ⟨⟨u, hu.1⟩, hu.2.2⟩ hu.2.1
    let V : B →+* k := RingHom.mk' ⟨⟨v, hv.1⟩, hv.2.2⟩ hv.2.1
    have hn := obstruction e U V h₁ h₂ (lin i hi) (lin p hp) hr he
    exact ⟨hproj, hn, fun r m h => hn (resolve hproj r m h)⟩
