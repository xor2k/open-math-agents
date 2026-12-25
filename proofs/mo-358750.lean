import OMAStatements.S_mo_358750

/-!
Source: https://mathoverflow.net/questions/358750
Credit: @Kay0k1

Covariant Bianchi obstruction for three commuting coordinate derivations in an associative algebra. The pointwise consequence excludes curvature vanishing at a point with nonzero cyclic derivative. This is a local matrix model and gives no global sufficiency criterion.
-/

open OMA.S_mo_358750

theorem OMA.solution : type_of% @OMA.S_mo_358750.main := by
  intro R _ X Y Z hx hy hz xy yz zx a b c S _ ev h1 h2 h3
  have bi : X (curv Y Z b c) + Y (curv Z X c a) + Z (curv X Y a b) =
      curv Y Z b c*a - a*curv Y Z b c + (curv Z X c a*b - b*curv Z X c a) +
      (curv X Y a b*c - c*curv X Y a b) := by
    simp only [curv, map_add, map_sub, hx, hy, hz, xy c, yz a, zx b]
    noncomm_ring
  rw [bi]
  simp [h1,h2,h3]
