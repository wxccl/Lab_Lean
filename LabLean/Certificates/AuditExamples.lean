import Certificates

namespace LabLean.Certificates

example : Valid 450 2 0 20000 [(450,9900,9910),(451,9890,9900)] :=
  check_sound 450 2 0 20000 _ (by decide)

example : check 450 2 0 20000 [(450,9900,9910)] = false := by decide

example : check 450 2 0 20000 [(450,9900,9910),(450,9890,9900)] = false := by decide

example : outward 1000000 1 3 333333 333334 = true := by decide

example : outward 1000000 1 3 333334 333334 = false := by decide

example : check 450 1 20001 1000000 [(450,20000,21000)] = false := by decide

example : geometricTailCap 12 1 4 16 = true := by decide

example : geometricTailCap 12 1 4 15 = false := by decide

example : checkRelative 450 1 0 20000
    [⟨450,9900000000,9900000000,1000000000000,1000000000000,10000,10000⟩] = true := by
  decide

example : checkRelative 450 1 0 20000
    [⟨450,9900000000,9900000000,1000000000000,1000000000000,10001,10001⟩] = false := by
  decide

end LabLean.Certificates
