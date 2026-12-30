module

public import PeakReview.Proofs.Edge16S092.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2908 3918 [Edge16S092.data25_14, Edge16S092.data25_15, Edge16S092.data25_16]
noncomputable def data0_1 : Block := childBatch 16 0 61 3918 [Edge16S092.data25_16, Edge16S092.data25_17]
noncomputable def data0_2 : Block := childBatch 16 0 58 3919 [Edge16S092.data25_17]
noncomputable def data0_3 : Block := childBatch 16 0 3977 3918 [Edge16S092.data25_17, Edge16S092.data25_18]
noncomputable def data0_4 : Block := childBatch 16 0 3636 3919 [Edge16S092.data25_18, Edge16S092.data25_19]
noncomputable def data0_5 : Block := childBatch 16 0 3439 3918 [Edge16S092.data25_19, Edge16S092.data25_20]
noncomputable def data0_6 : Block := childBatch 16 0 3273 3919 [Edge16S092.data25_20, Edge16S092.data25_21]
noncomputable def data0_7 : Block := childBatch 16 0 3219 3918 [Edge16S092.data25_21, Edge16S092.data25_22]
noncomputable def data0_8 : Block := childBatch 16 0 3349 3919 [Edge16S092.data25_22, Edge16S092.data25_23]
noncomputable def data0_9 : Block := childBatch 16 0 3308 3918 [Edge16S092.data25_23, Edge16S092.data25_24]
noncomputable def data0_10 : Block := childBatch 16 0 3155 3919 [Edge16S092.data25_24, Edge16S092.data25_25]

noncomputable def data1_0 : Block := childBatch 16 0 0 3914 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1116 3914 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1920 3914 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2649 3914 [data0_3, data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 16 0 168 3915 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 961 3914 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 1872 3914 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 2586 3914 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 3100 3915 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3514 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1221 3515 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 2287 3515 [data1_2, data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 589 3514 [data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 1353 3515 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 2116 3515 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 2734 3515 [data1_7, data1_8]

noncomputable def data3_0 : Block := childBatch 16 0 0 3470 [data2_0, data2_1, data2_2]
noncomputable def data3_1 : Block := childBatch 16 0 33 3471 [data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1647 3470 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 1361 3471 [data2_5, data2_6]

noncomputable def data4_0 : Block := childBatch 16 0 0 2449 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 198 2450 [data3_2, data3_3]

noncomputable def data5_0 : Block := childBatch 16 0 0 817 [data4_0, data4_1]

noncomputable def data6_0 : Block := childBatch 16 0 0 169 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 35 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 8 [data7_0]

