module

public import PeakReview.Proofs.Edge16S102.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2978 3948 [Edge16S102.data25_68, Edge16S102.data25_69]
noncomputable def data0_1 : Block := childBatch 16 0 1561 3948 [Edge16S102.data25_69, Edge16S102.data25_70]
noncomputable def data0_2 : Block := childBatch 16 0 8 3948 [Edge16S102.data25_70]
noncomputable def data0_3 : Block := childBatch 16 0 3956 3948 [Edge16S102.data25_70, Edge16S102.data25_71]
noncomputable def data0_4 : Block := childBatch 16 0 2387 3948 [Edge16S102.data25_71, Edge16S102.data25_72]
noncomputable def data0_5 : Block := childBatch 16 0 957 3948 [Edge16S102.data25_72]
noncomputable def data0_6 : Block := childBatch 16 0 4905 3949 [Edge16S102.data25_72, Edge16S102.data25_73]
noncomputable def data0_7 : Block := childBatch 16 0 3347 3948 [Edge16S102.data25_73, Edge16S102.data25_74]
noncomputable def data0_8 : Block := childBatch 16 0 1755 3948 [Edge16S102.data25_74, Edge16S102.data25_75]
noncomputable def data0_9 : Block := childBatch 16 0 263 3948 [Edge16S102.data25_75]
noncomputable def data0_10 : Block := childBatch 16 0 4211 3948 [Edge16S102.data25_75, Edge16S102.data25_76]
noncomputable def data0_11 : Block := childBatch 16 0 2907 3948 [Edge16S102.data25_76, Edge16S102.data25_77]
noncomputable def data0_12 : Block := childBatch 16 0 1301 3949 [Edge16S102.data25_77]

noncomputable def data1_0 : Block := childBatch 16 0 0 4021 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 4021 4022 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3146 4022 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2374 4022 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1535 4022 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 634 4022 [data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 4656 4022 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 3631 4022 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 2589 4021 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 1562 4022 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 637 4022 [data0_8]
noncomputable def data1_11 : Block := childBatch 16 0 4659 4022 [data0_8, data0_9]
noncomputable def data1_12 : Block := childBatch 16 0 3787 4022 [data0_9, data0_10]
noncomputable def data1_13 : Block := childBatch 16 0 2789 4022 [data0_10, data0_11]
noncomputable def data1_14 : Block := childBatch 16 0 1854 4022 [data0_11, data0_12]
noncomputable def data1_15 : Block := childBatch 16 0 919 4022 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3932 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 562 3932 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1166 3932 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1836 3932 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2491 3932 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 3013 3932 [data1_5, data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 142 3932 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 671 3932 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 1058 3932 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 1584 3932 [data1_10, data1_11]
noncomputable def data2_10 : Block := childBatch 16 0 2222 3932 [data1_11, data1_12]
noncomputable def data2_11 : Block := childBatch 16 0 2429 3932 [data1_12, data1_13]
noncomputable def data2_12 : Block := childBatch 16 0 2835 3932 [data1_13, data1_14]
noncomputable def data2_13 : Block := childBatch 16 0 3335 3933 [data1_14, data1_15]

noncomputable def data3_0 : Block := childBatch 16 0 0 3841 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1625 3841 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1324 3841 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 1411 3841 [data2_5, data2_6, data2_7]
noncomputable def data3_4 : Block := childBatch 16 0 1185 3841 [data2_7, data2_8, data2_9]
noncomputable def data3_5 : Block := childBatch 16 0 1457 3841 [data2_9, data2_10, data2_11]
noncomputable def data3_6 : Block := childBatch 16 0 1551 3841 [data2_11, data2_12, data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3098 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 359 3098 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 806 3098 [data3_4, data3_5, data3_6]

noncomputable def data5_0 : Block := childBatch 16 0 0 2099 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 644 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 159 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 77 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 43 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 3 [data9_0]

