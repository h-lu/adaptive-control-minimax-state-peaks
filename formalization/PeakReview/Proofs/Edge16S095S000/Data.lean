module

public import PeakReview.Proofs.Edge16S095.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3871 [Edge16S095.data24_0, Edge16S095.data24_1]
noncomputable def data0_1 : Block := childBatch 16 0 710 3872 [Edge16S095.data24_1, Edge16S095.data24_2]
noncomputable def data0_2 : Block := childBatch 16 0 1210 3872 [Edge16S095.data24_2, Edge16S095.data24_3]
noncomputable def data0_3 : Block := childBatch 16 0 2331 3872 [Edge16S095.data24_3, Edge16S095.data24_4, Edge16S095.data24_5]
noncomputable def data0_4 : Block := childBatch 16 0 1445 3872 [Edge16S095.data24_5, Edge16S095.data24_6]
noncomputable def data0_5 : Block := childBatch 16 0 2565 3872 [Edge16S095.data24_6, Edge16S095.data24_7, Edge16S095.data24_8]
noncomputable def data0_6 : Block := childBatch 16 0 989 3872 [Edge16S095.data24_8, Edge16S095.data24_9]
noncomputable def data0_7 : Block := childBatch 16 0 2125 3872 [Edge16S095.data24_9, Edge16S095.data24_10]
noncomputable def data0_8 : Block := childBatch 16 0 2514 3872 [Edge16S095.data24_10, Edge16S095.data24_11]
noncomputable def data0_9 : Block := childBatch 16 0 2785 3872 [Edge16S095.data24_11, Edge16S095.data24_12]
noncomputable def data0_10 : Block := childBatch 16 0 3099 3872 [Edge16S095.data24_12, Edge16S095.data24_13, Edge16S095.data24_14]
noncomputable def data0_11 : Block := childBatch 16 0 328 3872 [Edge16S095.data24_14, Edge16S095.data24_15]
noncomputable def data0_12 : Block := childBatch 16 0 592 3872 [Edge16S095.data24_15, Edge16S095.data24_16]

noncomputable def data1_0 : Block := childBatch 16 0 0 3624 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1072 3625 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 2016 3625 [data0_2, data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 1632 3625 [data0_4, data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 1916 3625 [data0_6, data0_7, data0_8]
noncomputable def data1_5 : Block := childBatch 16 0 698 3625 [data0_8, data0_9]
noncomputable def data1_6 : Block := childBatch 16 0 1157 3625 [data0_9, data0_10]
noncomputable def data1_7 : Block := childBatch 16 0 1569 3625 [data0_10, data0_11]
noncomputable def data1_8 : Block := childBatch 16 0 2409 3625 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3821 [data1_0, data1_1, data1_2, data1_3, data1_4]
noncomputable def data2_1 : Block := childBatch 16 0 753 3821 [data1_4, data1_5, data1_6]
noncomputable def data2_2 : Block := childBatch 16 0 9 3821 [data1_6, data1_7]
noncomputable def data2_3 : Block := childBatch 16 0 1022 3822 [data1_7, data1_8]

noncomputable def data3_0 : Block := childBatch 16 0 0 2912 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 2310 2912 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2883 2912 [data2_2, data2_3]

noncomputable def data4_0 : Block := childBatch 16 0 0 2928 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1531 2928 [data3_1, data3_2]

noncomputable def data5_0 : Block := childBatch 16 0 0 2572 [data4_0, data4_1]

noncomputable def data6_0 : Block := childBatch 16 0 0 628 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 121 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 18 [data7_0]

