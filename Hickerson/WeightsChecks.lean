module

public import Hickerson.WeightsData

@[expose] public section

namespace Hickerson.Weights
noncomputable section

set_option maxHeartbeats 5000000
set_option Elab.async false
set_option maxRecDepth 4096

theorem smallChecks :
    check testSmall 8000
      [4390, 5572, 5868, 5986, 6036, 6078, 6120, 6162, 6216, 6268, 6316, 6352, 6378,
       6420, 6480, 6562, 6658, 6762, 6862, 6966, 7068, 7210, 7392, 7576, 7758, 7992, 8000]
      2 = true := by decide +kernel

theorem largeChecks :
    check testLarge 39999
      [8160, 8328, 8542, 8752, 8998, 9240, 9478, 9766, 10090, 10456, 10866, 11352,
       11938, 12576, 13296, 14142, 15130, 16222, 17496, 19078, 20946, 23062, 25642,
       28728, 32530, 37170, 39999]
      8001 = true := by decide +kernel

end
end Hickerson.Weights
