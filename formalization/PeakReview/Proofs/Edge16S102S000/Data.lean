module

public import PeakReview.Proofs.Edge16S102.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3948 [Edge16S102.data25_0]
noncomputable def data0_1 : Block := childBatch 16 0 3948 3948 [Edge16S102.data25_0, Edge16S102.data25_1]
noncomputable def data0_2 : Block := childBatch 16 0 3860 3948 [Edge16S102.data25_1, Edge16S102.data25_2]
noncomputable def data0_3 : Block := childBatch 16 0 3586 3948 [Edge16S102.data25_2, Edge16S102.data25_3]
noncomputable def data0_4 : Block := childBatch 16 0 3212 3948 [Edge16S102.data25_3, Edge16S102.data25_4]
noncomputable def data0_5 : Block := childBatch 16 0 3080 3948 [Edge16S102.data25_4, Edge16S102.data25_5]
noncomputable def data0_6 : Block := childBatch 16 0 3148 3949 [Edge16S102.data25_5, Edge16S102.data25_6]
noncomputable def data0_7 : Block := childBatch 16 0 3175 3948 [Edge16S102.data25_6, Edge16S102.data25_7, Edge16S102.data25_8]
noncomputable def data0_8 : Block := childBatch 16 0 160 3948 [Edge16S102.data25_8, Edge16S102.data25_9]
noncomputable def data0_9 : Block := childBatch 16 0 835 3948 [Edge16S102.data25_9, Edge16S102.data25_10]
noncomputable def data0_10 : Block := childBatch 16 0 1572 3948 [Edge16S102.data25_10, Edge16S102.data25_11]
noncomputable def data0_11 : Block := childBatch 16 0 2347 3948 [Edge16S102.data25_11, Edge16S102.data25_12]
noncomputable def data0_12 : Block := childBatch 16 0 3091 3949 [Edge16S102.data25_12, Edge16S102.data25_13, Edge16S102.data25_14]

noncomputable def data1_0 : Block := childBatch 16 0 0 3711 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3711 3711 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3489 3711 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3121 3712 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2729 3711 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2496 3711 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2423 3711 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2285 3712 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 2567 3711 [data0_7, data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 200 3711 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 863 3711 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 1918 3712 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3925 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 693 3926 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1522 3926 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2398 3926 [data1_3, data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 491 3925 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 1601 3926 [data1_6, data1_7, data1_8]
noncomputable def data2_6 : Block := childBatch 16 0 653 3926 [data1_8, data1_9, data1_10]
noncomputable def data2_7 : Block := childBatch 16 0 220 3926 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3247 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1442 3247 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1088 3247 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 992 3247 [data2_5, data2_6, data2_7]

noncomputable def data4_0 : Block := childBatch 16 0 0 2482 [data3_0, data3_1, data3_2, data3_3]

noncomputable def data5_0 : Block := childBatch 16 0 0 290 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 50 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 38 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 22 [data7_0]

