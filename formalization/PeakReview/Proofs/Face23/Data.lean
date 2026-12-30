module

public import PeakReview.Proofs.LaneSweep
import PeakInputs

/-! Candidate integer cells for terminal root 23. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face23
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := contractedRoot 23

noncomputable def data1_0 : Block := childBatch 23 1 0 2 [data0_0]

noncomputable def data2_0 : Block := childBatch 23 1 0 4 [data1_0]

noncomputable def data3_0 : Block := childBatch 23 1 0 8 [data2_0]

noncomputable def data4_0 : Block := childBatch 23 1 0 16 [data3_0]

noncomputable def data5_0 : Block := childBatch 23 1 0 32 [data4_0]

noncomputable def data6_0 : Block := childBatch 23 1 0 50 [data5_0]

noncomputable def data7_0 : Block := childBatch 23 1 0 93 [data6_0]

noncomputable def data8_0 : Block := childBatch 23 1 0 149 [data7_0]

noncomputable def data9_0 : Block := childBatch 23 1 0 250 [data8_0]

noncomputable def data10_0 : Block := childBatch 23 1 0 353 [data9_0]

noncomputable def data11_0 : Block := childBatch 23 1 0 562 [data10_0]

noncomputable def data12_0 : Block := childBatch 23 1 0 814 [data11_0]

noncomputable def data13_0 : Block := childBatch 23 1 0 1157 [data12_0]

noncomputable def data14_0 : Block := childBatch 23 1 0 1391 [data13_0]

noncomputable def data15_0 : Block := childBatch 23 1 0 1695 [data14_0]

noncomputable def data16_0 : Block := childBatch 23 1 0 2565 [data15_0]

noncomputable def data17_0 : Block := childBatch 23 1 0 2021 [data16_0]
noncomputable def data17_1 : Block := childBatch 23 1 2021 2021 [data16_0]

noncomputable def data18_0 : Block := childBatch 23 1 0 2891 [data17_0]
noncomputable def data18_1 : Block := childBatch 23 1 2891 2892 [data17_0, data17_1]

noncomputable def data19_0 : Block := childBatch 23 1 0 2544 [data18_0]
noncomputable def data19_1 : Block := childBatch 23 1 2544 2544 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 23 1 1159 2544 [data18_1]

noncomputable def data20_0 : Block := childBatch 23 1 0 3009 [data19_0]
noncomputable def data20_1 : Block := childBatch 23 1 3009 3009 [data19_0, data19_1]
noncomputable def data20_2 : Block := childBatch 23 1 2919 3009 [data19_1, data19_2]

noncomputable def data21_0 : Block := childBatch 23 1 0 3113 [data20_0]
noncomputable def data21_1 : Block := childBatch 23 1 3113 3113 [data20_0, data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 23 1 19 3114 [data20_2]

noncomputable def data22_0 : Block := childBatch 23 1 0 2666 [data21_0]
noncomputable def data22_1 : Block := childBatch 23 1 2666 2666 [data21_0, data21_1]
noncomputable def data22_2 : Block := childBatch 23 1 2621 2667 [data21_1, data21_2]

noncomputable def data23_0 : Block := childBatch 23 1 0 2879 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 23 1 1092 2880 [data22_1, data22_2]

noncomputable def data24_0 : Block := childBatch 23 1 0 2332 [data23_0]
noncomputable def data24_1 : Block := childBatch 23 1 2332 2332 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 23 1 0 2017 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 23 1 133 2018 [data24_1]

noncomputable def data26_0 : Block := childBatch 23 1 0 3426 [data25_0, data25_1]

noncomputable def data27_0 : Block := childBatch 23 1 0 2857 [data26_0]

noncomputable def data28_0 : Block := childBatch 23 1 0 2119 [data27_0]

noncomputable def data29_0 : Block := childBatch 23 1 0 1337 [data28_0]

noncomputable def data30_0 : Block := childBatch 23 1 0 784 [data29_0]

noncomputable def data31_0 : Block := childBatch 23 1 0 478 [data30_0]

noncomputable def data32_0 : Block := childBatch 23 1 0 246 [data31_0]

noncomputable def data33_0 : Block := childBatch 23 1 0 110 [data32_0]

noncomputable def data34_0 : Block := childBatch 23 1 0 54 [data33_0]

noncomputable def data35_0 : Block := childBatch 23 1 0 23 [data34_0]

noncomputable def data36_0 : Block := childBatch 23 1 0 3 [data35_0]

