import OMAStatements.S_mo_16218
import Mathlib

open OMA.S_mo_16218

theorem OMA.solution : type_of% @OMA.S_mo_16218.main := by
  classical
  intro A _ T _ _ i m d hi hexact hextend
  let E := Module.End A T
  let x : T := i 1
  let coord (n : ℕ) (k : Fin n) : (Fin n → T) →ₗ[A] T :=
    LinearMap.proj (R := A) (φ := fun _ : Fin n => T) k
  have extend : ∀ f : A →ₗ[A] T, ∃ g : E, g.comp i = f := by
    intro f
    exact hextend T LinearMap.id LinearMap.id (by simp) f
  have hcyclic : ∀ t : T, ∃ g : E, g x = t := by
    intro t
    obtain ⟨g, hg⟩ := extend (LinearMap.toSpanSingleton A T t)
    refine ⟨g, ?_⟩
    calc
      g x = (LinearMap.toSpanSingleton A T t) 1 := LinearMap.congr_fun hg 1
      _ = t := by simp only [LinearMap.toSpanSingleton_apply, one_smul]
  let ev : E →ₗ[E] T := LinearMap.toSpanSingleton E T x
  have hev (g : E) : ev g = g x :=
    (LinearMap.toSpanSingleton_apply E T x g).trans (Module.End.smul_def g x)
  have hsurj : Function.Surjective ev := by
    intro t
    obtain ⟨g, hg⟩ := hcyclic t
    exact ⟨g, (hev g).trans hg⟩
  have hproj : Module.Projective E T ↔
      ∃ r : T →ₗ[A] A, r.comp i = LinearMap.id := by
    constructor
    · intro hp
      letI : Module.Projective E T := hp
      obtain ⟨s, hs⟩ := Module.projective_lifting_property ev LinearMap.id hsurj
      let e : E := s x
      have he : e x = x :=
        (hev e).symm.trans (LinearMap.congr_fun hs x)
      have hxker : x ∈ d.ker := by
        rw [← hexact]
        exact LinearMap.mem_range_self i 1
      have hx : d x = 0 := LinearMap.mem_ker.mp hxker
      have hrange (t : T) : e t ∈ i.range := by
        rw [hexact]
        apply LinearMap.mem_ker.mpr
        funext k
        let q : E := (coord m k).comp d
        have hq : q x = 0 := congrFun hx k
        have hqe : q * e = 0 := by
          calc
            q * e = s (q • x) := (s.map_smulₛₗ q x).symm
            _ = 0 := by
              change s (q x) = 0
              rw [hq, map_zero]
        change q (e t) = 0
        exact LinearMap.congr_fun hqe t
      let eRange : T →ₗ[A] i.range := LinearMap.codRestrict i.range e hrange
      let equiv : A ≃ₗ[A] i.range := LinearEquiv.ofInjective i hi
      refine ⟨equiv.symm.toLinearMap.comp eRange, ?_⟩
      apply LinearMap.ext_ring
      change equiv.symm (eRange x) = (1 : A)
      apply equiv.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      exact he
    · rintro ⟨r, hr⟩
      let s : T →ₗ[E] E :=
        { toFun := fun t => (LinearMap.toSpanSingleton A T t).comp r
          map_add' := by
            intro t v
            apply LinearMap.ext
            intro y
            change r y • (t + v) = r y • t + r y • v
            exact smul_add (r y) t v
          map_smul' := by
            intro g t
            apply LinearMap.ext
            intro y
            change r y • g t = g (r y • t)
            exact (map_smul g (r y) t).symm }
      apply Module.Projective.of_split s ev
      apply LinearMap.ext
      intro t
      have hrx : r x = 1 := LinearMap.congr_fun hr 1
      change ev (s t) = t
      calc
        ev (s t) = (s t) x := hev (s t)
        _ = r x • t := rfl
        _ = t := by rw [hrx, one_smul]
  have hfinite : (∃ r : T →ₗ[A] A, r.comp i = LinearMap.id) ↔
      ∃ (n : ℕ) (j : A →ₗ[A] (Fin n → T)) (p : (Fin n → T) →ₗ[A] A),
        p.comp j = LinearMap.id := by
    constructor
    · rintro ⟨r, hr⟩
      let j : A →ₗ[A] (Fin 1 → T) := LinearMap.pi (fun _ : Fin 1 => i)
      let p : (Fin 1 → T) →ₗ[A] A := r.comp (coord 1 0)
      refine ⟨1, j, p, ?_⟩
      apply LinearMap.ext
      intro a
      change r (i a) = a
      exact LinearMap.congr_fun hr a
    · rintro ⟨n, j, p, hp⟩
      have hcoord : ∀ k : Fin n, ∃ g : E, g.comp i = (coord n k).comp j := by
        intro k
        exact extend ((coord n k).comp j)
      choose g hg using hcoord
      let G : T →ₗ[A] (Fin n → T) := LinearMap.pi g
      have hG (a : A) : G (i a) = j a := by
        funext k
        change g k (i a) = (j a) k
        exact LinearMap.congr_fun (hg k) a
      refine ⟨p.comp G, ?_⟩
      apply LinearMap.ext
      intro a
      change p (G (i a)) = a
      rw [hG a]
      exact LinearMap.congr_fun hp a
  exact ⟨hcyclic, hproj, hproj.trans hfinite⟩
