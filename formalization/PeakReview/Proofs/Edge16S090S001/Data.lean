module

public import PeakReview.Proofs.Edge16S090.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3168 3949 [Edge16S090.data25_15, Edge16S090.data25_16]
noncomputable def data0_1 : Block := childBatch 16 0 3629 3950 [Edge16S090.data25_16, Edge16S090.data25_17, Edge16S090.data25_18]
noncomputable def data0_2 : Block := childBatch 16 0 283 3949 [Edge16S090.data25_18, Edge16S090.data25_19]
noncomputable def data0_3 : Block := childBatch 16 0 734 3950 [Edge16S090.data25_19, Edge16S090.data25_20]
noncomputable def data0_4 : Block := childBatch 16 0 1032 3949 [Edge16S090.data25_20, Edge16S090.data25_21]
noncomputable def data0_5 : Block := childBatch 16 0 1350 3950 [Edge16S090.data25_21, Edge16S090.data25_22]
noncomputable def data0_6 : Block := childBatch 16 0 1675 3949 [Edge16S090.data25_22, Edge16S090.data25_23]
noncomputable def data0_7 : Block := childBatch 16 0 2086 3950 [Edge16S090.data25_23, Edge16S090.data25_24]
noncomputable def data0_8 : Block := childBatch 16 0 2327 3949 [Edge16S090.data25_24, Edge16S090.data25_25]
noncomputable def data0_9 : Block := childBatch 16 0 2627 3950 [Edge16S090.data25_25, Edge16S090.data25_26]
noncomputable def data0_10 : Block := childBatch 16 0 3006 3949 [Edge16S090.data25_26, Edge16S090.data25_27]
noncomputable def data0_11 : Block := childBatch 16 0 3342 3950 [Edge16S090.data25_27, Edge16S090.data25_28, Edge16S090.data25_29]
noncomputable def data0_12 : Block := childBatch 16 0 209 3950 [Edge16S090.data25_29, Edge16S090.data25_30]

noncomputable def data1_0 : Block := childBatch 16 0 0 3762 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 580 3762 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1323 3763 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1922 3762 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2468 3762 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2988 3763 [data0_5, data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 484 3762 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 1089 3762 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 1681 3763 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 2210 3762 [data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 2666 3763 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 4024 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 87 4025 [data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 2028 4024 [data1_3, data1_4, data1_5]
noncomputable def data2_3 : Block := childBatch 16 0 1437 4025 [data1_5, data1_6, data1_7]
noncomputable def data2_4 : Block := childBatch 16 0 989 4024 [data1_7, data1_8, data1_9]
noncomputable def data2_5 : Block := childBatch 16 0 513 4025 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 2952 [data2_0, data2_1, data2_2]
noncomputable def data3_1 : Block := childBatch 16 0 246 2953 [data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1254 2953 [data2_3, data2_4, data2_5]

noncomputable def data4_0 : Block := childBatch 16 0 0 2447 [data3_0, data3_1, data3_2]

noncomputable def data5_0 : Block := childBatch 16 0 0 744 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 71 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 23 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 3 [data7_0]

