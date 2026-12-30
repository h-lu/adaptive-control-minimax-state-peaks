module

public import PeakReview.Proofs.Edge16S102.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 859 3948 [Edge16S102.data25_14, Edge16S102.data25_15]
noncomputable def data0_1 : Block := childBatch 16 0 1732 3948 [Edge16S102.data25_15, Edge16S102.data25_16]
noncomputable def data0_2 : Block := childBatch 16 0 2225 3948 [Edge16S102.data25_16, Edge16S102.data25_17]
noncomputable def data0_3 : Block := childBatch 16 0 2571 3948 [Edge16S102.data25_17, Edge16S102.data25_18]
noncomputable def data0_4 : Block := childBatch 16 0 3070 3948 [Edge16S102.data25_18, Edge16S102.data25_19]
noncomputable def data0_5 : Block := childBatch 16 0 3649 3948 [Edge16S102.data25_19, Edge16S102.data25_20]
noncomputable def data0_6 : Block := childBatch 16 0 3790 3949 [Edge16S102.data25_20, Edge16S102.data25_21]
noncomputable def data0_7 : Block := childBatch 16 0 3797 3948 [Edge16S102.data25_21, Edge16S102.data25_22]
noncomputable def data0_8 : Block := childBatch 16 0 3682 3948 [Edge16S102.data25_22, Edge16S102.data25_23]
noncomputable def data0_9 : Block := childBatch 16 0 3520 3948 [Edge16S102.data25_23, Edge16S102.data25_24]
noncomputable def data0_10 : Block := childBatch 16 0 3142 3948 [Edge16S102.data25_24, Edge16S102.data25_25]
noncomputable def data0_11 : Block := childBatch 16 0 2854 3948 [Edge16S102.data25_25, Edge16S102.data25_26]
noncomputable def data0_12 : Block := childBatch 16 0 2438 3949 [Edge16S102.data25_26, Edge16S102.data25_27]

noncomputable def data1_0 : Block := childBatch 16 0 0 3842 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 611 3842 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1007 3842 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1586 3842 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2396 3842 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2980 3842 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 3501 3842 [data0_6, data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 232 3842 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 178 3842 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 221 3842 [data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 211 3842 [data0_11, data0_12]
noncomputable def data1_11 : Block := childBatch 16 0 95 3843 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3554 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1295 3555 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 961 3555 [data1_3, data1_4, data1_5]
noncomputable def data2_3 : Block := childBatch 16 0 198 3555 [data1_5, data1_6]
noncomputable def data2_4 : Block := childBatch 16 0 1496 3554 [data1_6, data1_7, data1_8]
noncomputable def data2_5 : Block := childBatch 16 0 292 3555 [data1_8, data1_9]
noncomputable def data2_6 : Block := childBatch 16 0 1315 3555 [data1_9, data1_10]
noncomputable def data2_7 : Block := childBatch 16 0 2266 3555 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3687 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1473 3687 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1774 3687 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 1706 3688 [data2_5, data2_6, data2_7]

noncomputable def data4_0 : Block := childBatch 16 0 0 2852 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 908 2853 [data3_1, data3_2, data3_3]

noncomputable def data5_0 : Block := childBatch 16 0 0 1645 [data4_0, data4_1]

noncomputable def data6_0 : Block := childBatch 16 0 0 460 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 166 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 92 [data7_0]

