module

public import PeakReview.Proofs.Edge16S075.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1934 3753 [Edge16S075.data23_35, Edge16S075.data23_36]
noncomputable def data0_1 : Block := childBatch 16 0 1337 3753 [Edge16S075.data23_36, Edge16S075.data23_37]
noncomputable def data0_2 : Block := childBatch 16 0 922 3753 [Edge16S075.data23_37, Edge16S075.data23_38]
noncomputable def data0_3 : Block := childBatch 16 0 785 3753 [Edge16S075.data23_38, Edge16S075.data23_39]
noncomputable def data0_4 : Block := childBatch 16 0 522 3753 [Edge16S075.data23_39, Edge16S075.data23_40]
noncomputable def data0_5 : Block := childBatch 16 0 315 3753 [Edge16S075.data23_40, Edge16S075.data23_41]
noncomputable def data0_6 : Block := childBatch 16 0 31 3753 [Edge16S075.data23_41]
noncomputable def data0_7 : Block := childBatch 16 0 3784 3753 [Edge16S075.data23_41, Edge16S075.data23_42]
noncomputable def data0_8 : Block := childBatch 16 0 3421 3753 [Edge16S075.data23_42, Edge16S075.data23_43]
noncomputable def data0_9 : Block := childBatch 16 0 2753 3753 [Edge16S075.data23_43, Edge16S075.data23_44]
noncomputable def data0_10 : Block := childBatch 16 0 2308 3753 [Edge16S075.data23_44, Edge16S075.data23_45]
noncomputable def data0_11 : Block := childBatch 16 0 2014 3754 [Edge16S075.data23_45, Edge16S075.data23_46]

noncomputable def data1_0 : Block := childBatch 16 0 0 4025 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 71 4026 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 175 4026 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 305 4026 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 93 4025 [data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 4118 4026 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3991 4026 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 3953 4026 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3796 4025 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 3751 4026 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 3831 4026 [data0_9, data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 26 4026 [data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3894 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 238 3894 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 534 3894 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 683 3895 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 560 3894 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 205 3894 [data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 4099 3894 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 3814 3895 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 3574 3894 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 3384 3894 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 3328 3894 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 3379 3895 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3668 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 801 3668 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1840 3668 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 2617 3668 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 3212 3669 [data2_4, data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 270 3668 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 699 3668 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 929 3668 [data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 1356 3668 [data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 2055 3669 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3457 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 341 3458 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 718 3458 [data3_4, data3_5, data3_6]
noncomputable def data4_3 : Block := childBatch 16 0 457 3458 [data3_6, data3_7]
noncomputable def data4_4 : Block := childBatch 16 0 1840 3458 [data3_7, data3_8, data3_9]

noncomputable def data5_0 : Block := childBatch 16 0 0 3090 [data4_0, data4_1, data4_2, data4_3, data4_4]

noncomputable def data6_0 : Block := childBatch 16 0 0 225 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 20 [data6_0]

