module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S039
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2847 1041 [Edge16.data19_6]

noncomputable def data1_0 : Block := childBatch 16 0 0 1455 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1771 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2065 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2429 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3178 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2354 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2354 2355 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3527 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3527 3527 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3260 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3260 3261 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1660 3261 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3969 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 177 3970 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 199 3970 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3025 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3025 3026 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2344 3026 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 1316 3026 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3515 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 1259 3515 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 2203 3515 [data10_2, data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 2944 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 68 2944 [data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3012 2945 [data11_1, data11_2]

noncomputable def data13_0 : Block := childBatch 16 0 0 2879 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 2879 2879 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2814 2879 [data12_1, data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3089 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3089 3090 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3053 3090 [data13_1, data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 3290 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3290 3290 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3224 3291 [data14_1, data14_2]

noncomputable def data16_0 : Block := childBatch 16 0 0 3141 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3141 3141 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3003 3141 [data15_1, data15_2]

noncomputable def data17_0 : Block := childBatch 16 0 0 3607 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 1362 3607 [data16_1, data16_2]

noncomputable def data18_0 : Block := childBatch 16 0 0 2160 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 81 2160 [data17_1]

noncomputable def data19_0 : Block := childBatch 16 0 0 2149 [data18_0, data18_1]

noncomputable def data20_0 : Block := childBatch 16 0 0 891 [data19_0]

noncomputable def data21_0 : Block := childBatch 16 0 0 359 [data20_0]

noncomputable def data22_0 : Block := childBatch 16 0 0 24 [data21_0]

