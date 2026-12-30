module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S055
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 377 1042 [Edge16.data19_9]

noncomputable def data1_0 : Block := childBatch 16 0 0 1432 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1834 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2136 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2406 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3013 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2215 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2215 2215 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3090 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 29 3091 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 4002 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 4002 4002 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3010 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3010 3010 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 1504 3011 [data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 2904 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 132 2904 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 173 2904 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3677 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 1355 3677 [data10_1, data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 3478 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3478 3479 [data11_0, data11_1]

noncomputable def data13_0 : Block := childBatch 16 0 0 4020 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 4020 4021 [data12_0, data12_1]

noncomputable def data14_0 : Block := childBatch 16 0 0 3219 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3219 3219 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 1532 3220 [data13_1]

noncomputable def data15_0 : Block := childBatch 16 0 0 3675 [data14_0, data14_1]
noncomputable def data15_1 : Block := childBatch 16 0 105 3675 [data14_1, data14_2]
noncomputable def data15_2 : Block := childBatch 16 0 89 3676 [data14_2]

noncomputable def data16_0 : Block := childBatch 16 0 0 3952 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 232 3953 [data15_1, data15_2]
noncomputable def data16_2 : Block := childBatch 16 0 170 3953 [data15_2]

noncomputable def data17_0 : Block := childBatch 16 0 0 3853 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 139 3853 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 278 3854 [data16_2]

noncomputable def data18_0 : Block := childBatch 16 0 0 3541 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3541 3542 [data17_0, data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 25 3542 [data17_2]

noncomputable def data19_0 : Block := childBatch 16 0 0 2849 [data18_0]
noncomputable def data19_1 : Block := childBatch 16 0 2849 2850 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 16 0 2665 2850 [data18_1, data18_2]

noncomputable def data20_0 : Block := childBatch 16 0 0 3200 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 991 3200 [data19_1, data19_2]

noncomputable def data21_0 : Block := childBatch 16 0 0 2364 [data20_0]
noncomputable def data21_1 : Block := childBatch 16 0 2364 2364 [data20_0, data20_1]

noncomputable def data22_0 : Block := childBatch 16 0 0 3448 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 2206 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 1222 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 441 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 65 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 1 [data26_0]

