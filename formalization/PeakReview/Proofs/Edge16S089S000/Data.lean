module

public import PeakReview.Proofs.Edge16S089.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3847 [Edge16S089.data22_0, Edge16S089.data22_1]
noncomputable def data0_1 : Block := childBatch 16 0 455 3847 [Edge16S089.data22_1, Edge16S089.data22_2]
noncomputable def data0_2 : Block := childBatch 16 0 808 3847 [Edge16S089.data22_2, Edge16S089.data22_3]
noncomputable def data0_3 : Block := childBatch 16 0 1062 3847 [Edge16S089.data22_3, Edge16S089.data22_4]
noncomputable def data0_4 : Block := childBatch 16 0 1535 3847 [Edge16S089.data22_4, Edge16S089.data22_5]
noncomputable def data0_5 : Block := childBatch 16 0 1906 3847 [Edge16S089.data22_5, Edge16S089.data22_6]
noncomputable def data0_6 : Block := childBatch 16 0 2191 3847 [Edge16S089.data22_6, Edge16S089.data22_7]
noncomputable def data0_7 : Block := childBatch 16 0 2219 3847 [Edge16S089.data22_7, Edge16S089.data22_8]
noncomputable def data0_8 : Block := childBatch 16 0 2282 3847 [Edge16S089.data22_8, Edge16S089.data22_9]
noncomputable def data0_9 : Block := childBatch 16 0 2433 3847 [Edge16S089.data22_9, Edge16S089.data22_10]
noncomputable def data0_10 : Block := childBatch 16 0 2751 3847 [Edge16S089.data22_10, Edge16S089.data22_11]

noncomputable def data1_0 : Block := childBatch 16 0 0 3733 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3733 3734 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3631 3733 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3221 3734 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2997 3733 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2679 3734 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2394 3733 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1998 3734 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1604 3733 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1113 3734 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 674 3733 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 359 3734 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3914 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 881 3915 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1320 3914 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1805 3915 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2144 3915 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2583 3914 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2900 3915 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 3093 3915 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 3161 3914 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 3181 3915 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3234 3915 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3848 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1139 3848 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1768 3848 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 2365 3848 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 3026 3849 [data2_4, data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 253 3848 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 878 3848 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 1461 3848 [data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 2067 3849 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 3676 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1437 3676 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 2468 3677 [data3_2, data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 81 3676 [data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 332 3677 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 978 3676 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 1680 3677 [data3_7, data3_8]

noncomputable def data5_0 : Block := childBatch 16 0 0 4011 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 1117 4011 [data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 1702 4011 [data4_4, data4_5, data4_6]

noncomputable def data6_0 : Block := childBatch 16 0 0 3843 [data5_0, data5_1, data5_2]

noncomputable def data7_0 : Block := childBatch 16 0 0 894 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 181 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 5 [data8_0]

