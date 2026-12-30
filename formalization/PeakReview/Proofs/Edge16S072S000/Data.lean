module

public import PeakReview.Proofs.Edge16S072.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 4025 [Edge16S072.data20_0, Edge16S072.data20_1]
noncomputable def data0_1 : Block := childBatch 16 0 638 4025 [Edge16S072.data20_1, Edge16S072.data20_2]
noncomputable def data0_2 : Block := childBatch 16 0 1134 4025 [Edge16S072.data20_2, Edge16S072.data20_3]
noncomputable def data0_3 : Block := childBatch 16 0 1704 4025 [Edge16S072.data20_3, Edge16S072.data20_4]
noncomputable def data0_4 : Block := childBatch 16 0 2475 4025 [Edge16S072.data20_4, Edge16S072.data20_5]
noncomputable def data0_5 : Block := childBatch 16 0 3269 4026 [Edge16S072.data20_5, Edge16S072.data20_6, Edge16S072.data20_7]
noncomputable def data0_6 : Block := childBatch 16 0 453 4025 [Edge16S072.data20_7, Edge16S072.data20_8]
noncomputable def data0_7 : Block := childBatch 16 0 898 4025 [Edge16S072.data20_8, Edge16S072.data20_9]
noncomputable def data0_8 : Block := childBatch 16 0 1398 4025 [Edge16S072.data20_9, Edge16S072.data20_10]
noncomputable def data0_9 : Block := childBatch 16 0 1851 4025 [Edge16S072.data20_10, Edge16S072.data20_11]
noncomputable def data0_10 : Block := childBatch 16 0 2376 4025 [Edge16S072.data20_11, Edge16S072.data20_12]
noncomputable def data0_11 : Block := childBatch 16 0 3009 4026 [Edge16S072.data20_12, Edge16S072.data20_13, Edge16S072.data20_14]

noncomputable def data1_0 : Block := childBatch 16 0 0 3776 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 931 3777 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1709 3777 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2494 3777 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 3170 3777 [data0_4, data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 467 3777 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 993 3777 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 1544 3777 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 2139 3777 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 2714 3777 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 4028 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1553 4028 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 411 4028 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 1578 4029 [data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 2702 4028 [data1_5, data1_6, data1_7]
noncomputable def data2_5 : Block := childBatch 16 0 614 4028 [data1_7, data1_8]
noncomputable def data2_6 : Block := childBatch 16 0 1649 4029 [data1_8, data1_9]

noncomputable def data3_0 : Block := childBatch 16 0 0 3458 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 367 3458 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 449 3458 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 395 3458 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 285 3458 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 226 3458 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 112 3459 [data2_6]

noncomputable def data4_0 : Block := childBatch 16 0 0 3640 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1330 3641 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 2483 3640 [data3_2, data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 735 3641 [data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 1752 3641 [data3_5, data3_6]

noncomputable def data5_0 : Block := childBatch 16 0 0 2790 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1241 2791 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 1050 2791 [data4_3, data4_4]

noncomputable def data6_0 : Block := childBatch 16 0 0 3489 [data5_0, data5_1, data5_2]

noncomputable def data7_0 : Block := childBatch 16 0 0 973 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 165 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 3 [data8_0]

