module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2082 1042 [Edge16.data19_0]

noncomputable def data1_0 : Block := childBatch 16 0 0 1594 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2222 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2557 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2927 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 4015 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2898 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2898 2898 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2736 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2736 2736 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1384 2736 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3282 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 136 3282 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 16 0 147 3282 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3223 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 249 3223 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 210 3223 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 2757 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 407 2757 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 387 2758 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3017 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 1296 3018 [data10_1, data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 2286 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 2286 2287 [data11_0, data11_1]

noncomputable def data13_0 : Block := childBatch 16 0 0 2120 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 100 2121 [data12_1]

noncomputable def data14_0 : Block := childBatch 16 0 0 2068 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 27 2068 [data13_1]

noncomputable def data15_0 : Block := childBatch 16 0 0 2076 [data14_0, data14_1]
noncomputable def data15_1 : Block := childBatch 16 0 25 2076 [data14_1]

noncomputable def data16_0 : Block := childBatch 16 0 0 2091 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 2091 2092 [data15_0, data15_1]

noncomputable def data17_0 : Block := childBatch 16 0 0 3794 [data16_0, data16_1]

noncomputable def data18_0 : Block := childBatch 16 0 0 2897 [data17_0]

noncomputable def data19_0 : Block := childBatch 16 0 0 644 [data18_0]

noncomputable def data20_0 : Block := childBatch 16 0 0 207 [data19_0]

noncomputable def data21_0 : Block := childBatch 16 0 0 36 [data20_0]

