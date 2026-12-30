module

public import PeakReview.Proofs.Edge16S102.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4342 3948 [Edge16S102.data25_48, Edge16S102.data25_49]
noncomputable def data0_1 : Block := childBatch 16 0 3400 3948 [Edge16S102.data25_49, Edge16S102.data25_50]
noncomputable def data0_2 : Block := childBatch 16 0 2477 3948 [Edge16S102.data25_50, Edge16S102.data25_51]
noncomputable def data0_3 : Block := childBatch 16 0 1566 3948 [Edge16S102.data25_51, Edge16S102.data25_52]
noncomputable def data0_4 : Block := childBatch 16 0 565 3948 [Edge16S102.data25_52]
noncomputable def data0_5 : Block := childBatch 16 0 4513 3948 [Edge16S102.data25_52, Edge16S102.data25_53]
noncomputable def data0_6 : Block := childBatch 16 0 3513 3949 [Edge16S102.data25_53, Edge16S102.data25_54]
noncomputable def data0_7 : Block := childBatch 16 0 2531 3948 [Edge16S102.data25_54, Edge16S102.data25_55]
noncomputable def data0_8 : Block := childBatch 16 0 1187 3948 [Edge16S102.data25_55, Edge16S102.data25_56]
noncomputable def data0_9 : Block := childBatch 16 0 298 3948 [Edge16S102.data25_56]
noncomputable def data0_10 : Block := childBatch 16 0 4246 3948 [Edge16S102.data25_56, Edge16S102.data25_57]
noncomputable def data0_11 : Block := childBatch 16 0 2976 3948 [Edge16S102.data25_57, Edge16S102.data25_58]
noncomputable def data0_12 : Block := childBatch 16 0 1700 3949 [Edge16S102.data25_58, Edge16S102.data25_59]

noncomputable def data1_0 : Block := childBatch 16 0 0 4022 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 4022 4022 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3594 4022 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3232 4022 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2826 4022 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2202 4022 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 1568 4022 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1039 4022 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 253 4022 [data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 4275 4022 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 3579 4022 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 2933 4022 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 2324 4022 [data0_10, data0_11]
noncomputable def data1_13 : Block := childBatch 16 0 1436 4022 [data0_11, data0_12]
noncomputable def data1_14 : Block := childBatch 16 0 627 4022 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3860 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 705 3861 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1304 3861 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1916 3861 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2750 3861 [data1_4, data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 112 3861 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 643 3860 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 1290 3861 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 1811 3861 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 1879 3861 [data1_10, data1_11]
noncomputable def data2_10 : Block := childBatch 16 0 2250 3861 [data1_11, data1_12]
noncomputable def data2_11 : Block := childBatch 16 0 2695 3861 [data1_12, data1_13]
noncomputable def data2_12 : Block := childBatch 16 0 3167 3861 [data1_13, data1_14]

noncomputable def data3_0 : Block := childBatch 16 0 0 3882 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1548 3882 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1102 3882 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 188 3883 [data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 1613 3882 [data2_6, data2_7, data2_8]
noncomputable def data3_5 : Block := childBatch 16 0 597 3882 [data2_8, data2_9]
noncomputable def data3_6 : Block := childBatch 16 0 2046 3882 [data2_9, data2_10, data2_11]
noncomputable def data3_7 : Block := childBatch 16 0 1076 3883 [data2_11, data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3540 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 157 3540 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 379 3540 [data3_4, data3_5, data3_6]
noncomputable def data4_3 : Block := childBatch 16 0 10 3540 [data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 2615 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1383 2616 [data4_1, data4_2, data4_3]

noncomputable def data6_0 : Block := childBatch 16 0 0 1987 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 712 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 78 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 6 [data8_0]

