module

public import PeakReview.Proofs.Edge16S090.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3162 3949 [Edge16S090.data25_55, Edge16S090.data25_56]
noncomputable def data0_1 : Block := childBatch 16 0 2664 3950 [Edge16S090.data25_56, Edge16S090.data25_57]
noncomputable def data0_2 : Block := childBatch 16 0 2054 3949 [Edge16S090.data25_57, Edge16S090.data25_58]
noncomputable def data0_3 : Block := childBatch 16 0 1557 3950 [Edge16S090.data25_58, Edge16S090.data25_59]
noncomputable def data0_4 : Block := childBatch 16 0 922 3949 [Edge16S090.data25_59, Edge16S090.data25_60]
noncomputable def data0_5 : Block := childBatch 16 0 298 3950 [Edge16S090.data25_60]
noncomputable def data0_6 : Block := childBatch 16 0 4248 3949 [Edge16S090.data25_60, Edge16S090.data25_61]
noncomputable def data0_7 : Block := childBatch 16 0 3683 3950 [Edge16S090.data25_61, Edge16S090.data25_62]
noncomputable def data0_8 : Block := childBatch 16 0 3119 3949 [Edge16S090.data25_62, Edge16S090.data25_63]
noncomputable def data0_9 : Block := childBatch 16 0 2563 3950 [Edge16S090.data25_63, Edge16S090.data25_64]
noncomputable def data0_10 : Block := childBatch 16 0 2006 3949 [Edge16S090.data25_64, Edge16S090.data25_65]
noncomputable def data0_11 : Block := childBatch 16 0 1306 3950 [Edge16S090.data25_65, Edge16S090.data25_66]
noncomputable def data0_12 : Block := childBatch 16 0 637 3950 [Edge16S090.data25_66]

noncomputable def data1_0 : Block := childBatch 16 0 0 3870 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3870 3870 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3853 3870 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3830 3870 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3841 3870 [data0_3, data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 17 3870 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 102 3871 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 303 3870 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 332 3870 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 197 3870 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 202 3870 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 195 3870 [data0_11, data0_12]
noncomputable def data1_12 : Block := childBatch 16 0 161 3871 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3684 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 727 3685 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1435 3684 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2220 3685 [data1_3, data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 172 3685 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 964 3684 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 1870 3685 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 2700 3684 [data1_8, data1_9, data1_10]
noncomputable def data2_8 : Block := childBatch 16 0 763 3685 [data1_10, data1_11]
noncomputable def data2_9 : Block := childBatch 16 0 1715 3685 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3755 [data2_0, data2_1, data2_2, data2_3]
noncomputable def data3_1 : Block := childBatch 16 0 246 3755 [data2_3, data2_4, data2_5, data2_6]
noncomputable def data3_2 : Block := childBatch 16 0 243 3756 [data2_6, data2_7, data2_8, data2_9]

noncomputable def data4_0 : Block := childBatch 16 0 0 1271 [data3_0, data3_1, data3_2]

noncomputable def data5_0 : Block := childBatch 16 0 0 204 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 13 [data5_0]

