module

public import PeakReview.Proofs.LaneSweep
import PeakInputs

/-! Candidate integer cells for terminal root 19. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face19
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := contractedRoot 19

noncomputable def data1_0 : Block := childBatch 19 1 0 2 [data0_0]

noncomputable def data2_0 : Block := childBatch 19 1 0 4 [data1_0]

noncomputable def data3_0 : Block := childBatch 19 1 0 8 [data2_0]

noncomputable def data4_0 : Block := childBatch 19 1 0 16 [data3_0]

noncomputable def data5_0 : Block := childBatch 19 1 0 32 [data4_0]

noncomputable def data6_0 : Block := childBatch 19 1 0 50 [data5_0]

noncomputable def data7_0 : Block := childBatch 19 1 0 93 [data6_0]

noncomputable def data8_0 : Block := childBatch 19 1 0 149 [data7_0]

noncomputable def data9_0 : Block := childBatch 19 1 0 250 [data8_0]

noncomputable def data10_0 : Block := childBatch 19 1 0 353 [data9_0]

noncomputable def data11_0 : Block := childBatch 19 1 0 564 [data10_0]

noncomputable def data12_0 : Block := childBatch 19 1 0 824 [data11_0]

noncomputable def data13_0 : Block := childBatch 19 1 0 1187 [data12_0]

noncomputable def data14_0 : Block := childBatch 19 1 0 1457 [data13_0]

noncomputable def data15_0 : Block := childBatch 19 1 0 1713 [data14_0]

noncomputable def data16_0 : Block := childBatch 19 1 0 2446 [data15_0]

noncomputable def data17_0 : Block := childBatch 19 1 0 1875 [data16_0]
noncomputable def data17_1 : Block := childBatch 19 1 1875 1875 [data16_0]

noncomputable def data18_0 : Block := childBatch 19 1 0 2726 [data17_0]
noncomputable def data18_1 : Block := childBatch 19 1 2726 2727 [data17_0, data17_1]

noncomputable def data19_0 : Block := childBatch 19 1 0 3509 [data18_0]
noncomputable def data19_1 : Block := childBatch 19 1 3509 3509 [data18_0, data18_1]

noncomputable def data20_0 : Block := childBatch 19 1 0 2867 [data19_0]
noncomputable def data20_1 : Block := childBatch 19 1 2867 2867 [data19_0, data19_1]
noncomputable def data20_2 : Block := childBatch 19 1 1403 2867 [data19_1]

noncomputable def data21_0 : Block := childBatch 19 1 0 3342 [data20_0]
noncomputable def data21_1 : Block := childBatch 19 1 3342 3343 [data20_0, data20_1]
noncomputable def data21_2 : Block := childBatch 19 1 3300 3343 [data20_1, data20_2]

noncomputable def data22_0 : Block := childBatch 19 1 0 3330 [data21_0]
noncomputable def data22_1 : Block := childBatch 19 1 3330 3330 [data21_0, data21_1]
noncomputable def data22_2 : Block := childBatch 19 1 3275 3330 [data21_1, data21_2]

noncomputable def data23_0 : Block := childBatch 19 1 0 2791 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 19 1 108 2792 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 19 1 29 2792 [data22_2]

noncomputable def data24_0 : Block := childBatch 19 1 0 2443 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 19 1 230 2444 [data23_1, data23_2]
noncomputable def data24_2 : Block := childBatch 19 1 180 2444 [data23_2]

noncomputable def data25_0 : Block := childBatch 19 1 0 3544 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 19 1 1447 3544 [data24_1, data24_2]

noncomputable def data26_0 : Block := childBatch 19 1 0 3561 [data25_0, data25_1]
noncomputable def data26_1 : Block := childBatch 19 1 81 3562 [data25_1]

noncomputable def data27_0 : Block := childBatch 19 1 0 3404 [data26_0, data26_1]
noncomputable def data27_1 : Block := childBatch 19 1 68 3404 [data26_1]

noncomputable def data28_0 : Block := childBatch 19 1 0 2994 [data27_0, data27_1]
noncomputable def data28_1 : Block := childBatch 19 1 182 2995 [data27_1]

noncomputable def data29_0 : Block := childBatch 19 1 0 2317 [data28_0, data28_1]
noncomputable def data29_1 : Block := childBatch 19 1 22 2318 [data28_1]

noncomputable def data30_0 : Block := childBatch 19 1 0 3240 [data29_0, data29_1]

noncomputable def data31_0 : Block := childBatch 19 1 0 2154 [data30_0]

noncomputable def data32_0 : Block := childBatch 19 1 0 1464 [data31_0]

noncomputable def data33_0 : Block := childBatch 19 1 0 1012 [data32_0]

noncomputable def data34_0 : Block := childBatch 19 1 0 659 [data33_0]

noncomputable def data35_0 : Block := childBatch 19 1 0 448 [data34_0]

noncomputable def data36_0 : Block := childBatch 19 1 0 234 [data35_0]

noncomputable def data37_0 : Block := childBatch 19 1 0 117 [data36_0]

noncomputable def data38_0 : Block := childBatch 19 1 0 46 [data37_0]

noncomputable def data39_0 : Block := childBatch 19 1 0 12 [data38_0]

noncomputable def data40_0 : Block := childBatch 19 1 0 12 [data39_0]

noncomputable def data41_0 : Block := childBatch 19 1 0 2 [data40_0]

