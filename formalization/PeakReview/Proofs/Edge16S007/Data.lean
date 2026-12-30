module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1046 1041 [Edge16.data19_1]

noncomputable def data1_0 : Block := childBatch 16 0 0 1592 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2191 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2616 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3028 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2081 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2081 2081 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3019 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3019 3019 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 2807 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2807 2807 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1450 2808 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3455 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3455 3456 [data7_0, data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 16 0 3 3456 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3526 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 249 3526 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 272 3527 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 2977 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 392 2978 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 342 2978 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3525 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 1155 3525 [data10_1, data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 3133 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 94 3134 [data11_1]

noncomputable def data13_0 : Block := childBatch 16 0 0 3264 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 140 3264 [data12_1]

noncomputable def data14_0 : Block := childBatch 16 0 0 3339 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3339 3339 [data13_0, data13_1]

noncomputable def data15_0 : Block := childBatch 16 0 0 3340 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3340 3340 [data14_0, data14_1]

noncomputable def data16_0 : Block := childBatch 16 0 0 2827 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 139 2828 [data15_1]

noncomputable def data17_0 : Block := childBatch 16 0 0 3737 [data16_0, data16_1]

noncomputable def data18_0 : Block := childBatch 16 0 0 2086 [data17_0]

noncomputable def data19_0 : Block := childBatch 16 0 0 1355 [data18_0]

noncomputable def data20_0 : Block := childBatch 16 0 0 718 [data19_0]

noncomputable def data21_0 : Block := childBatch 16 0 0 229 [data20_0]

noncomputable def data22_0 : Block := childBatch 16 0 0 39 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 3 [data22_0]

