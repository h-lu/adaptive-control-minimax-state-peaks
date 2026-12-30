module

public import PeakReview.Proofs.LaneSweep
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := contractedRoot 16

noncomputable def data1_0 : Block := childBatch 16 0 0 2 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 4 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 8 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 16 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 32 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 57 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 111 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 186 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 335 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 620 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 1151 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 2018 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 3723 [data12_0]

noncomputable def data14_0 : Block := childBatch 16 0 0 3314 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3314 3315 [data13_0]

noncomputable def data15_0 : Block := childBatch 16 0 0 3014 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3014 3015 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 1295 3015 [data14_1]

noncomputable def data16_0 : Block := childBatch 16 0 0 3420 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3420 3420 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 1848 3420 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 623 3420 [data15_2]

noncomputable def data17_0 : Block := childBatch 16 0 0 4009 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 4009 4010 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 2021 4009 [data16_1]
noncomputable def data17_3 : Block := childBatch 16 0 6030 4010 [data16_1, data16_2]
noncomputable def data17_4 : Block := childBatch 16 0 3993 4009 [data16_2, data16_3]
noncomputable def data17_5 : Block := childBatch 16 0 2059 4010 [data16_3]

noncomputable def data18_0 : Block := childBatch 16 0 0 3884 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3884 3885 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 16 0 804 3885 [data17_1]
noncomputable def data18_3 : Block := childBatch 16 0 4689 3885 [data17_1, data17_2]
noncomputable def data18_4 : Block := childBatch 16 0 1411 3885 [data17_2]
noncomputable def data18_5 : Block := childBatch 16 0 5296 3884 [data17_2, data17_3]
noncomputable def data18_6 : Block := childBatch 16 0 2083 3885 [data17_3]
noncomputable def data18_7 : Block := childBatch 16 0 5968 3885 [data17_3, data17_4]
noncomputable def data18_8 : Block := childBatch 16 0 2695 3885 [data17_4]
noncomputable def data18_9 : Block := childBatch 16 0 6580 3885 [data17_4, data17_5]
noncomputable def data18_10 : Block := childBatch 16 0 3291 3885 [data17_5]

noncomputable def data19_0 : Block := childBatch 16 0 0 4020 [data18_0]
noncomputable def data19_1 : Block := childBatch 16 0 4020 4021 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 16 0 1922 4021 [data18_1]
noncomputable def data19_3 : Block := childBatch 16 0 5943 4021 [data18_1, data18_2]
noncomputable def data19_4 : Block := childBatch 16 0 3689 4021 [data18_2, data18_3]
noncomputable def data19_5 : Block := childBatch 16 0 1073 4021 [data18_3]
noncomputable def data19_6 : Block := childBatch 16 0 5094 4021 [data18_3, data18_4]
noncomputable def data19_7 : Block := childBatch 16 0 2507 4021 [data18_4]
noncomputable def data19_8 : Block := childBatch 16 0 6528 4021 [data18_4, data18_5]
noncomputable def data19_9 : Block := childBatch 16 0 3858 4021 [data18_5, data18_6]
noncomputable def data19_10 : Block := childBatch 16 0 1254 4021 [data18_6]
noncomputable def data19_11 : Block := childBatch 16 0 5275 4021 [data18_6, data18_7]
noncomputable def data19_12 : Block := childBatch 16 0 2605 4021 [data18_7]
noncomputable def data19_13 : Block := childBatch 16 0 6626 4021 [data18_7, data18_8]
noncomputable def data19_14 : Block := childBatch 16 0 3948 4021 [data18_8, data18_9]
noncomputable def data19_15 : Block := childBatch 16 0 1364 4021 [data18_9]
noncomputable def data19_16 : Block := childBatch 16 0 5385 4021 [data18_9, data18_10]
noncomputable def data19_17 : Block := childBatch 16 0 2605 4021 [data18_10]

