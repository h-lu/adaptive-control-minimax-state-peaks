module

public import PeakReview.Proofs.Edge16S075.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1899 3753 [Edge16S075.data23_12, Edge16S075.data23_13]
noncomputable def data0_1 : Block := childBatch 16 0 2062 3753 [Edge16S075.data23_13, Edge16S075.data23_14]
noncomputable def data0_2 : Block := childBatch 16 0 2173 3753 [Edge16S075.data23_14, Edge16S075.data23_15]
noncomputable def data0_3 : Block := childBatch 16 0 2165 3753 [Edge16S075.data23_15, Edge16S075.data23_16]
noncomputable def data0_4 : Block := childBatch 16 0 2209 3753 [Edge16S075.data23_16, Edge16S075.data23_17]
noncomputable def data0_5 : Block := childBatch 16 0 2324 3753 [Edge16S075.data23_17, Edge16S075.data23_18]
noncomputable def data0_6 : Block := childBatch 16 0 2383 3753 [Edge16S075.data23_18, Edge16S075.data23_19]
noncomputable def data0_7 : Block := childBatch 16 0 2372 3753 [Edge16S075.data23_19, Edge16S075.data23_20]
noncomputable def data0_8 : Block := childBatch 16 0 2516 3753 [Edge16S075.data23_20, Edge16S075.data23_21]
noncomputable def data0_9 : Block := childBatch 16 0 2475 3753 [Edge16S075.data23_21, Edge16S075.data23_22]
noncomputable def data0_10 : Block := childBatch 16 0 2294 3753 [Edge16S075.data23_22, Edge16S075.data23_23]
noncomputable def data0_11 : Block := childBatch 16 0 2062 3754 [Edge16S075.data23_23, Edge16S075.data23_24]

noncomputable def data1_0 : Block := childBatch 16 0 0 3939 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 907 3939 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1682 3939 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2428 3939 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 3171 3939 [data0_4, data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 566 3939 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 1128 3939 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 1777 3939 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 2332 3939 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 2971 3939 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3831 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1514 3832 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 165 3831 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 1277 3832 [data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 2213 3831 [data1_5, data1_6, data1_7]
noncomputable def data2_5 : Block := childBatch 16 0 750 3832 [data1_7, data1_8]
noncomputable def data2_6 : Block := childBatch 16 0 2009 3832 [data1_8, data1_9]

noncomputable def data3_0 : Block := childBatch 16 0 0 3641 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1602 3642 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1143 3642 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 819 3642 [data2_5, data2_6]

noncomputable def data4_0 : Block := childBatch 16 0 0 2434 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1159 2434 [data3_1, data3_2, data3_3]

noncomputable def data5_0 : Block := childBatch 16 0 0 623 [data4_0, data4_1]

noncomputable def data6_0 : Block := childBatch 16 0 0 12 [data5_0]

