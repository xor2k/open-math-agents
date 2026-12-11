import OMAStatements.S_mo_403814

namespace OMA.Mo403814
open OMA.S_mo_403814

private theorem bracket_identity (r m n p : Spin) :
    br r n * br m p - br r m * br n p = br m n * br r p := by
  unfold br
  ring

private theorem coord_identity (k m p : Spin) (w : Tang) (hm : br m (hat m) = 1) :
    coord k (hat m) w * br m p - coord k m w * br (hat m) p =
      k.2 * br w.row0 p - k.1 * br w.row1 p := by
  unfold coord
  calc
    _ = k.2 * (br w.row0 (hat m) * br m p - br w.row0 m * br (hat m) p) -
        k.1 * (br w.row1 (hat m) * br m p - br w.row1 m * br (hat m) p) := by
          ring
    _ = _ := by
      rw [bracket_identity, bracket_identity, hm, one_mul, one_mul]

private theorem area_identity (k m p : Spin) (w : Tang) :
    area p (barChi k m) w = br m p * (k.1 * br w.row1 p - k.2 * br w.row0 p) := by
  unfold area barChi br
  dsimp only
  ring

end OMA.Mo403814

open OMA.S_mo_403814 OMA.Mo403814 in
theorem OMA.solution : type_of% @OMA.S_mo_403814.main := by
  intro k m p _ hm _ phi u v
  have hz : br (barChi k m).fibre p = 0 := by
    simp [barChi, br, Prod.fst_zero, Prod.snd_zero]
  unfold omega
  rw [hz, area_identity k m p v, area_identity k m p u,
    coord_identity k m p v hm, coord_identity k m p u hm]
  ring
