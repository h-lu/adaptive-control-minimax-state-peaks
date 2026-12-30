module

public import PeakReview.Proofs.Edge16S075.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3753 [Edge16S075.data23_0, Edge16S075.data23_1]
noncomputable def data0_1 : Block := childBatch 16 0 655 3753 [Edge16S075.data23_1, Edge16S075.data23_2]
noncomputable def data0_2 : Block := childBatch 16 0 1166 3753 [Edge16S075.data23_2, Edge16S075.data23_3]
noncomputable def data0_3 : Block := childBatch 16 0 1438 3753 [Edge16S075.data23_3, Edge16S075.data23_4]
noncomputable def data0_4 : Block := childBatch 16 0 1676 3753 [Edge16S075.data23_4, Edge16S075.data23_5]
noncomputable def data0_5 : Block := childBatch 16 0 1893 3753 [Edge16S075.data23_5, Edge16S075.data23_6]
noncomputable def data0_6 : Block := childBatch 16 0 2248 3753 [Edge16S075.data23_6, Edge16S075.data23_7]
noncomputable def data0_7 : Block := childBatch 16 0 2266 3753 [Edge16S075.data23_7, Edge16S075.data23_8]
noncomputable def data0_8 : Block := childBatch 16 0 2133 3753 [Edge16S075.data23_8, Edge16S075.data23_9]
noncomputable def data0_9 : Block := childBatch 16 0 2083 3753 [Edge16S075.data23_9, Edge16S075.data23_10]
noncomputable def data0_10 : Block := childBatch 16 0 1863 3753 [Edge16S075.data23_10, Edge16S075.data23_11]
noncomputable def data0_11 : Block := childBatch 16 0 1667 3753 [Edge16S075.data23_11, Edge16S075.data23_12]

noncomputable def data1_0 : Block := childBatch 16 0 0 3838 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 941 3839 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1875 3839 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2621 3839 [data0_3, data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 16 0 543 3839 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 1157 3839 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 1498 3839 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 1950 3839 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 2316 3839 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 2665 3839 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3658 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1292 3658 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 165 3658 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 1557 3659 [data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 2630 3658 [data1_5, data1_6, data1_7]
noncomputable def data2_5 : Block := childBatch 16 0 805 3658 [data1_7, data1_8]
noncomputable def data2_6 : Block := childBatch 16 0 1595 3659 [data1_8, data1_9]

noncomputable def data3_0 : Block := childBatch 16 0 0 3744 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1835 3745 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1377 3744 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 956 3745 [data2_5, data2_6]

noncomputable def data4_0 : Block := childBatch 16 0 0 2563 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 109 2564 [data3_2, data3_3]

noncomputable def data5_0 : Block := childBatch 16 0 0 1242 [data4_0, data4_1]

noncomputable def data6_0 : Block := childBatch 16 0 0 21 [data5_0]

