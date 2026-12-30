module

public import PeakReview.Proofs.Edge20S016.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 2460 3919 [Edge20S016.data19_50, Edge20S016.data19_51, Edge20S016.data19_52]
noncomputable def data0_1 : Block := childBatch 20 0 537 3919 [Edge20S016.data19_52, Edge20S016.data19_53]
noncomputable def data0_2 : Block := childBatch 20 0 1222 3919 [Edge20S016.data19_53, Edge20S016.data19_54]
noncomputable def data0_3 : Block := childBatch 20 0 1875 3919 [Edge20S016.data19_54, Edge20S016.data19_55]
noncomputable def data0_4 : Block := childBatch 20 0 2452 3919 [Edge20S016.data19_55, Edge20S016.data19_56, Edge20S016.data19_57]
noncomputable def data0_5 : Block := childBatch 20 0 246 3919 [Edge20S016.data19_57, Edge20S016.data19_58]
noncomputable def data0_6 : Block := childBatch 20 0 1380 3919 [Edge20S016.data19_58, Edge20S016.data19_59]
noncomputable def data0_7 : Block := childBatch 20 0 2499 3919 [Edge20S016.data19_59, Edge20S016.data19_60, Edge20S016.data19_61]
noncomputable def data0_8 : Block := childBatch 20 0 987 3919 [Edge20S016.data19_61, Edge20S016.data19_62]
noncomputable def data0_9 : Block := childBatch 20 0 2169 3919 [Edge20S016.data19_62, Edge20S016.data19_63, Edge20S016.data19_64]
noncomputable def data0_10 : Block := childBatch 20 0 664 3919 [Edge20S016.data19_64, Edge20S016.data19_65]

noncomputable def data1_0 : Block := childBatch 20 0 0 3655 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 1092 3655 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 2165 3656 [data0_2, data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 20 0 204 3655 [data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 20 0 1296 3655 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 20 0 2389 3656 [data0_6, data0_7, data0_8]
noncomputable def data1_6 : Block := childBatch 20 0 423 3655 [data0_8, data0_9]
noncomputable def data1_7 : Block := childBatch 20 0 1307 3656 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 20 0 0 3929 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 1609 3929 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 20 0 841 3929 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 20 0 2411 3929 [data1_4, data1_5, data1_6]
noncomputable def data2_4 : Block := childBatch 20 0 974 3930 [data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 20 0 0 3118 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 810 3119 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 1357 3118 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 20 0 1664 3119 [data2_3, data2_4]

noncomputable def data4_0 : Block := childBatch 20 0 0 3840 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 20 0 1983 3841 [data3_1, data3_2, data3_3]

noncomputable def data5_0 : Block := childBatch 20 0 0 3344 [data4_0, data4_1]

noncomputable def data6_0 : Block := childBatch 20 0 0 1124 [data5_0]

noncomputable def data7_0 : Block := childBatch 20 0 0 196 [data6_0]

noncomputable def data8_0 : Block := childBatch 20 0 0 5 [data7_0]

