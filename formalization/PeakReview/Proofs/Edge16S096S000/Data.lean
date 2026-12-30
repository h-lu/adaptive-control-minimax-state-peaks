module

public import PeakReview.Proofs.Edge16S096.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 4003 [Edge16S096.data23_0, Edge16S096.data23_1]
noncomputable def data0_1 : Block := childBatch 16 0 1485 4003 [Edge16S096.data23_1, Edge16S096.data23_2]
noncomputable def data0_2 : Block := childBatch 16 0 2380 4004 [Edge16S096.data23_2, Edge16S096.data23_3, Edge16S096.data23_4]
noncomputable def data0_3 : Block := childBatch 16 0 523 4003 [Edge16S096.data23_4, Edge16S096.data23_5]
noncomputable def data0_4 : Block := childBatch 16 0 1299 4003 [Edge16S096.data23_5, Edge16S096.data23_6]
noncomputable def data0_5 : Block := childBatch 16 0 2188 4004 [Edge16S096.data23_6, Edge16S096.data23_7]
noncomputable def data0_6 : Block := childBatch 16 0 3024 4003 [Edge16S096.data23_7, Edge16S096.data23_8, Edge16S096.data23_9]
noncomputable def data0_7 : Block := childBatch 16 0 254 4003 [Edge16S096.data23_9, Edge16S096.data23_10]
noncomputable def data0_8 : Block := childBatch 16 0 983 4004 [Edge16S096.data23_10, Edge16S096.data23_11]
noncomputable def data0_9 : Block := childBatch 16 0 1767 4003 [Edge16S096.data23_11, Edge16S096.data23_12]
noncomputable def data0_10 : Block := childBatch 16 0 2338 4004 [Edge16S096.data23_12, Edge16S096.data23_13]

noncomputable def data1_0 : Block := childBatch 16 0 0 3995 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1667 3995 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 2644 3996 [data0_2, data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 600 3995 [data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 16 0 1060 3995 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 1612 3996 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 1808 3995 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 2398 3995 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 3169 3996 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3499 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1658 3499 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 687 3500 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 1506 3499 [data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 2022 3500 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 2463 3499 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 2905 3500 [data1_7, data1_8]

noncomputable def data3_0 : Block := childBatch 16 0 0 3600 [data2_0, data2_1, data2_2]
noncomputable def data3_1 : Block := childBatch 16 0 1238 3601 [data2_2, data2_3, data2_4, data2_5]
noncomputable def data3_2 : Block := childBatch 16 0 13 3601 [data2_5, data2_6]

noncomputable def data4_0 : Block := childBatch 16 0 0 2845 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 910 2846 [data3_1, data3_2]

noncomputable def data5_0 : Block := childBatch 16 0 0 2715 [data4_0, data4_1]

noncomputable def data6_0 : Block := childBatch 16 0 0 914 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 115 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 6 [data7_0]

