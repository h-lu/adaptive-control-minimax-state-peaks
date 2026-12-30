module

public import PeakReview.Proofs.Edge16S102.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1942 3948 [Edge16S102.data25_27, Edge16S102.data25_28]
noncomputable def data0_1 : Block := childBatch 16 0 1209 3948 [Edge16S102.data25_28, Edge16S102.data25_29]
noncomputable def data0_2 : Block := childBatch 16 0 562 3948 [Edge16S102.data25_29]
noncomputable def data0_3 : Block := childBatch 16 0 4510 3948 [Edge16S102.data25_29, Edge16S102.data25_30]
noncomputable def data0_4 : Block := childBatch 16 0 3800 3948 [Edge16S102.data25_30, Edge16S102.data25_31]
noncomputable def data0_5 : Block := childBatch 16 0 3023 3948 [Edge16S102.data25_31, Edge16S102.data25_32]
noncomputable def data0_6 : Block := childBatch 16 0 2290 3949 [Edge16S102.data25_32, Edge16S102.data25_33]
noncomputable def data0_7 : Block := childBatch 16 0 1411 3948 [Edge16S102.data25_33, Edge16S102.data25_34]
noncomputable def data0_8 : Block := childBatch 16 0 510 3948 [Edge16S102.data25_34]
noncomputable def data0_9 : Block := childBatch 16 0 4458 3948 [Edge16S102.data25_34, Edge16S102.data25_35]
noncomputable def data0_10 : Block := childBatch 16 0 3607 3948 [Edge16S102.data25_35, Edge16S102.data25_36]
noncomputable def data0_11 : Block := childBatch 16 0 2819 3948 [Edge16S102.data25_36, Edge16S102.data25_37]
noncomputable def data0_12 : Block := childBatch 16 0 1732 3949 [Edge16S102.data25_37, Edge16S102.data25_38]

noncomputable def data1_0 : Block := childBatch 16 0 0 3915 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3915 3915 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3840 3916 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3743 3915 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3550 3916 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3370 3915 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3201 3916 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2958 3915 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 2675 3915 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 2257 3916 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1907 3915 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 1594 3916 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 1086 3915 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 537 3916 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 4000 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1056 4000 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 2068 4001 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2997 4000 [data1_3, data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 577 4001 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 1335 4000 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 2134 4001 [data1_7, data1_8, data1_9]
noncomputable def data2_7 : Block := childBatch 16 0 184 4000 [data1_9, data1_10]
noncomputable def data2_8 : Block := childBatch 16 0 1037 4001 [data1_10, data1_11]
noncomputable def data2_9 : Block := childBatch 16 0 1786 4000 [data1_11, data1_12]
noncomputable def data2_10 : Block := childBatch 16 0 2753 4001 [data1_12, data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3951 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1941 3952 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1621 3952 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 1312 3951 [data2_5, data2_6, data2_7]
noncomputable def data3_4 : Block := childBatch 16 0 1080 3952 [data2_7, data2_8, data2_9]
noncomputable def data3_5 : Block := childBatch 16 0 718 3952 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 2752 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 100 2752 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 442 2753 [data3_4, data3_5]

noncomputable def data5_0 : Block := childBatch 16 0 0 2192 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 903 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 335 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 51 [data7_0]

