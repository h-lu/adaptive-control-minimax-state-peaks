module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 1041 [Edge16.data19_0]

noncomputable def data1_0 : Block := childBatch 16 0 0 1568 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2222 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2719 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3116 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2027 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2027 2027 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2912 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 2 2912 [data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 2716 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2716 2716 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1422 2716 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3388 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 175 3388 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 16 0 153 3389 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3456 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 336 3456 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 258 3457 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 2996 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 606 2996 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 539 2997 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3391 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 1288 3392 [data10_1, data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 2855 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 28 2856 [data11_1]

noncomputable def data13_0 : Block := childBatch 16 0 0 2616 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 47 2616 [data12_1]

noncomputable def data14_0 : Block := childBatch 16 0 0 2583 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 2583 2583 [data13_0, data13_1]

noncomputable def data15_0 : Block := childBatch 16 0 0 2625 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 2625 2625 [data14_0, data14_1]

noncomputable def data16_0 : Block := childBatch 16 0 0 2597 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 114 2598 [data15_1]

noncomputable def data17_0 : Block := childBatch 16 0 0 2183 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 2183 2183 [data16_0, data16_1]

noncomputable def data18_0 : Block := childBatch 16 0 0 3442 [data17_0, data17_1]

noncomputable def data19_0 : Block := childBatch 16 0 0 2096 [data18_0]

noncomputable def data20_0 : Block := childBatch 16 0 0 1505 [data19_0]

noncomputable def data21_0 : Block := childBatch 16 0 0 826 [data20_0]

noncomputable def data22_0 : Block := childBatch 16 0 0 82 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 1 [data22_0]

