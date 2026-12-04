import OMAStatements.S_mo_278223

open OMA.S_mo_278223
open scoped Pointwise

namespace OMA.Mo278223

variable {G : Type*} [Group G]

def error (f : G → G) (x y : G) : G :=
  f (x * y) * (f x * f y)⁻¹

def errors (f : G → G) : Set G :=
  Set.range fun p : G × G => error f p.1 p.2

lemma error_mem (f : G → G) (x y : G) : error f x y ∈ errors f :=
  ⟨(x, y), rfl⟩

lemma expand (f : G → G) (x y : G) :
    f (x * y) = error f x y * (f x * f y) := by
  unfold error
  group

def comm (x y : G) : G :=
  x * y * x⁻¹ * y⁻¹

def comms (G : Type*) [Group G] : Set G :=
  Set.range fun p : G × G => comm p.1 p.2

lemma comm_mem (x y : G) : comm x y ∈ comms G :=
  ⟨(x, y), rfl⟩

lemma comp_error (f g : G → G) (x y : G) :
    error (f ∘ g) x y =
      error f (error g x y) (g x * g y) *
        (f (error g x y) * error f (g x) (g y)) := by
  change f (g (x * y)) * (f (g x) * f (g y))⁻¹ = _
  rw [expand g x y, expand f (error g x y) (g x * g y), expand f (g x) (g y)]
  group

lemma almost_comp (f g : G → G) (hf : Almost f) (hg : Almost g) :
    Almost (f ∘ g) := by
  change (errors f).Finite at hf
  change (errors g).Finite at hg
  change (errors (f ∘ g)).Finite
  refine (hf.mul ((hg.image f).mul hf)).subset ?_
  rintro z ⟨⟨x, y⟩, rfl⟩
  change error (f ∘ g) x y ∈ _
  rw [comp_error]
  exact ⟨_, error_mem _ _ _, _, ⟨_, ⟨_, error_mem _ _ _, rfl⟩,
    _, error_mem _ _ _, rfl⟩, rfl⟩

lemma mul_error (f g : G → G) (x y : G) :
    error (fun z => f z * g z) x y =
      error f x y *
        ((comm (f x * f y) (error g x y) * error g x y) *
          (comm (f x) (comm (f y) (g x)) * comm (f y) (g x))) := by
  change (f (x * y) * g (x * y)) * ((f x * g x) * (f y * g y))⁻¹ = _
  rw [expand f x y, expand g x y]
  unfold comm
  group

lemma almost_mul (hc : (comms G).Finite) (f g : G → G)
    (hf : Almost f) (hg : Almost g) : Almost (fun z => f z * g z) := by
  change (errors f).Finite at hf
  change (errors g).Finite at hg
  change (errors (fun z => f z * g z)).Finite
  refine (hf.mul ((hc.mul hg).mul (hc.mul hc))).subset ?_
  rintro z ⟨⟨x, y⟩, rfl⟩
  change error (fun z => f z * g z) x y ∈ _
  rw [mul_error]
  exact ⟨_, error_mem _ _ _, _, ⟨_, ⟨_, comm_mem _ _, _, error_mem _ _ _, rfl⟩,
    _, ⟨_, comm_mem _ _, _, comm_mem _ _, rfl⟩, rfl⟩, rfl⟩

lemma almost_id : Almost (id : G → G) := by
  change (errors (id : G → G)).Finite
  refine (Set.finite_singleton (1 : G)).subset ?_
  rintro z ⟨⟨x, y⟩, rfl⟩
  change error id x y ∈ ({1} : Set G)
  simp [error]

lemma comms_subset_sq : comms G ⊆ errors (fun z : G => z * z) := by
  rintro z ⟨⟨x, y⟩, rfl⟩
  refine ⟨(y, y⁻¹ * x * y), ?_⟩
  change error (fun z : G => z * z) y (y⁻¹ * x * y) = comm x y
  unfold error comm
  dsimp only
  group

end OMA.Mo278223

theorem OMA.solution : type_of% @OMA.S_mo_278223.main := by
  intro G _
  constructor
  · exact OMA.Mo278223.almost_comp
  · constructor
    · intro h
      have hs := h id id OMA.Mo278223.almost_id OMA.Mo278223.almost_id
      change (OMA.Mo278223.errors (fun z : G => z * z)).Finite at hs
      exact hs.subset OMA.Mo278223.comms_subset_sq
    · intro hc
      exact OMA.Mo278223.almost_mul hc
