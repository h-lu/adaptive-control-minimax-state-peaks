module

public import PeakReview.Proofs.Edge16S102.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 624 3948 [Edge16S102.data25_59]
noncomputable def data0_1 : Block := childBatch 16 0 4572 3948 [Edge16S102.data25_59, Edge16S102.data25_60]
noncomputable def data0_2 : Block := childBatch 16 0 3082 3948 [Edge16S102.data25_60, Edge16S102.data25_61]
noncomputable def data0_3 : Block := childBatch 16 0 1616 3948 [Edge16S102.data25_61, Edge16S102.data25_62]
noncomputable def data0_4 : Block := childBatch 16 0 183 3948 [Edge16S102.data25_62]
noncomputable def data0_5 : Block := childBatch 16 0 4131 3948 [Edge16S102.data25_62, Edge16S102.data25_63]
noncomputable def data0_6 : Block := childBatch 16 0 2829 3949 [Edge16S102.data25_63, Edge16S102.data25_64]
noncomputable def data0_7 : Block := childBatch 16 0 1238 3948 [Edge16S102.data25_64]
noncomputable def data0_8 : Block := childBatch 16 0 5186 3948 [Edge16S102.data25_64, Edge16S102.data25_65]
noncomputable def data0_9 : Block := childBatch 16 0 3811 3948 [Edge16S102.data25_65, Edge16S102.data25_66]
noncomputable def data0_10 : Block := childBatch 16 0 2067 3948 [Edge16S102.data25_66, Edge16S102.data25_67]
noncomputable def data0_11 : Block := childBatch 16 0 574 3948 [Edge16S102.data25_67]
noncomputable def data0_12 : Block := childBatch 16 0 4522 3949 [Edge16S102.data25_67, Edge16S102.data25_68]

noncomputable def data1_0 : Block := childBatch 16 0 0 3944 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3944 3944 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3100 3944 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2321 3944 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1467 3944 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 620 3944 [data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 4564 3944 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 3638 3944 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 2673 3944 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 1818 3944 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 1047 3944 [data0_8]
noncomputable def data1_11 : Block := childBatch 16 0 4991 3944 [data0_8, data0_9]
noncomputable def data1_12 : Block := childBatch 16 0 3909 3944 [data0_9, data0_10]
noncomputable def data1_13 : Block := childBatch 16 0 2783 3944 [data0_10, data0_11]
noncomputable def data1_14 : Block := childBatch 16 0 1810 3944 [data0_11, data0_12]
noncomputable def data1_15 : Block := childBatch 16 0 1022 3944 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3755 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 429 3755 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1000 3755 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1450 3755 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1985 3755 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2567 3755 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2883 3755 [data1_6, data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 92 3755 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 564 3755 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 1077 3755 [data1_10, data1_11]
noncomputable def data2_10 : Block := childBatch 16 0 1537 3755 [data1_11, data1_12]
noncomputable def data2_11 : Block := childBatch 16 0 1841 3755 [data1_12, data1_13]
noncomputable def data2_12 : Block := childBatch 16 0 2155 3755 [data1_13, data1_14]
noncomputable def data2_13 : Block := childBatch 16 0 2763 3755 [data1_14, data1_15]

noncomputable def data3_0 : Block := childBatch 16 0 0 4028 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1509 4029 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 583 4029 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 5 4029 [data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 1673 4029 [data2_6, data2_7, data2_8]
noncomputable def data3_5 : Block := childBatch 16 0 977 4029 [data2_8, data2_9, data2_10]
noncomputable def data3_6 : Block := childBatch 16 0 497 4029 [data2_10, data2_11, data2_12]
noncomputable def data3_7 : Block := childBatch 16 0 178 4029 [data2_12, data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3535 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1788 3535 [data3_1, data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 174 3535 [data3_4, data3_5]
noncomputable def data4_3 : Block := childBatch 16 0 1857 3536 [data3_5, data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 2385 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 37 2385 [data4_2, data4_3]

noncomputable def data6_0 : Block := childBatch 16 0 0 1772 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 563 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 90 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 2 [data8_0]

