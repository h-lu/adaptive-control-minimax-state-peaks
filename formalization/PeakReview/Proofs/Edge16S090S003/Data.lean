module

public import PeakReview.Proofs.Edge16S090.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2551 3949 [Edge16S090.data25_43, Edge16S090.data25_44]
noncomputable def data0_1 : Block := childBatch 16 0 2624 3950 [Edge16S090.data25_44, Edge16S090.data25_45]
noncomputable def data0_2 : Block := childBatch 16 0 2565 3949 [Edge16S090.data25_45, Edge16S090.data25_46]
noncomputable def data0_3 : Block := childBatch 16 0 2575 3950 [Edge16S090.data25_46, Edge16S090.data25_47]
noncomputable def data0_4 : Block := childBatch 16 0 2504 3949 [Edge16S090.data25_47, Edge16S090.data25_48]
noncomputable def data0_5 : Block := childBatch 16 0 2198 3950 [Edge16S090.data25_48, Edge16S090.data25_49]
noncomputable def data0_6 : Block := childBatch 16 0 1722 3949 [Edge16S090.data25_49, Edge16S090.data25_50]
noncomputable def data0_7 : Block := childBatch 16 0 1356 3950 [Edge16S090.data25_50, Edge16S090.data25_51]
noncomputable def data0_8 : Block := childBatch 16 0 950 3949 [Edge16S090.data25_51, Edge16S090.data25_52]
noncomputable def data0_9 : Block := childBatch 16 0 482 3950 [Edge16S090.data25_52, Edge16S090.data25_53]
noncomputable def data0_10 : Block := childBatch 16 0 15 3949 [Edge16S090.data25_53]
noncomputable def data0_11 : Block := childBatch 16 0 3964 3950 [Edge16S090.data25_53, Edge16S090.data25_54]
noncomputable def data0_12 : Block := childBatch 16 0 3501 3950 [Edge16S090.data25_54, Edge16S090.data25_55]

noncomputable def data1_0 : Block := childBatch 16 0 0 3782 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 284 3783 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 494 3783 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 650 3783 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 753 3782 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 686 3783 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 529 3783 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 471 3783 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 359 3782 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 181 3783 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 126 3783 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 98 3783 [data0_11, data0_12]
noncomputable def data1_12 : Block := childBatch 16 0 62 3783 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3936 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1757 3937 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 711 3937 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 1934 3937 [data1_4, data1_5, data1_6]
noncomputable def data2_4 : Block := childBatch 16 0 245 3936 [data1_6, data1_7]
noncomputable def data2_5 : Block := childBatch 16 0 1329 3937 [data1_7, data1_8]
noncomputable def data2_6 : Block := childBatch 16 0 2427 3937 [data1_8, data1_9, data1_10]
noncomputable def data2_7 : Block := childBatch 16 0 424 3937 [data1_10, data1_11]
noncomputable def data2_8 : Block := childBatch 16 0 1581 3937 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3995 [data2_0, data2_1, data2_2, data2_3]
noncomputable def data3_1 : Block := childBatch 16 0 451 3995 [data2_3, data2_4, data2_5, data2_6]
noncomputable def data3_2 : Block := childBatch 16 0 22 3996 [data2_6, data2_7, data2_8]

noncomputable def data4_0 : Block := childBatch 16 0 0 1736 [data3_0, data3_1, data3_2]

noncomputable def data5_0 : Block := childBatch 16 0 0 354 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 36 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 1 [data6_0]

