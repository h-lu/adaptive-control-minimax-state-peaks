module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S022
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4419 1042 [Edge16.data19_3]

noncomputable def data1_0 : Block := childBatch 16 0 0 1631 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2248 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2699 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3203 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3833 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2698 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2698 2698 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3784 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 63 3784 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3368 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3368 3368 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1802 3368 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3984 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 180 3984 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 160 3985 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3114 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3114 3114 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2447 3114 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 1300 3114 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3639 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 1173 3639 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 2156 3639 [data10_2, data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3137 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3137 3138 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3062 3138 [data11_1, data11_2]

noncomputable def data13_0 : Block := childBatch 16 0 0 3366 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3366 3367 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3268 3367 [data12_1, data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3826 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 147 3826 [data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3973 3826 [data13_1, data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 3181 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3181 3182 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2368 3182 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1154 3182 [data14_2]

noncomputable def data16_0 : Block := childBatch 16 0 0 3646 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 380 3646 [data15_1, data15_2]
noncomputable def data16_2 : Block := childBatch 16 0 394 3646 [data15_2, data15_3]
noncomputable def data16_3 : Block := childBatch 16 0 333 3646 [data15_3]

noncomputable def data17_0 : Block := childBatch 16 0 0 3494 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 409 3495 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 641 3494 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 490 3495 [data16_3]

noncomputable def data18_0 : Block := childBatch 16 0 0 3875 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 1429 3875 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 2489 3875 [data17_2, data17_3]

noncomputable def data19_0 : Block := childBatch 16 0 0 2792 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 101 2792 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 178 2792 [data18_2]

noncomputable def data20_0 : Block := childBatch 16 0 0 2477 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 665 2478 [data19_1, data19_2]

noncomputable def data21_0 : Block := childBatch 16 0 0 2984 [data20_0, data20_1]

noncomputable def data22_0 : Block := childBatch 16 0 0 1783 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 841 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 275 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 76 [data24_0]

