module

public import PeakReview.Proofs.Edge16S092.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3549 3918 [Edge16S092.data25_35, Edge16S092.data25_36]
noncomputable def data0_1 : Block := childBatch 16 0 3281 3919 [Edge16S092.data25_36, Edge16S092.data25_37]
noncomputable def data0_2 : Block := childBatch 16 0 2946 3918 [Edge16S092.data25_37, Edge16S092.data25_38]
noncomputable def data0_3 : Block := childBatch 16 0 2683 3919 [Edge16S092.data25_38, Edge16S092.data25_39]
noncomputable def data0_4 : Block := childBatch 16 0 2373 3918 [Edge16S092.data25_39, Edge16S092.data25_40]
noncomputable def data0_5 : Block := childBatch 16 0 2125 3919 [Edge16S092.data25_40, Edge16S092.data25_41]
noncomputable def data0_6 : Block := childBatch 16 0 1895 3918 [Edge16S092.data25_41, Edge16S092.data25_42]
noncomputable def data0_7 : Block := childBatch 16 0 1582 3919 [Edge16S092.data25_42, Edge16S092.data25_43]
noncomputable def data0_8 : Block := childBatch 16 0 1273 3918 [Edge16S092.data25_43, Edge16S092.data25_44]
noncomputable def data0_9 : Block := childBatch 16 0 806 3919 [Edge16S092.data25_44, Edge16S092.data25_45]
noncomputable def data0_10 : Block := childBatch 16 0 327 3919 [Edge16S092.data25_45]

noncomputable def data1_0 : Block := childBatch 16 0 0 4028 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 354 4029 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 866 4028 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1375 4029 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1890 4028 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2434 4029 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2884 4028 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 3302 4029 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 3598 4028 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3715 4029 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3940 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 653 3940 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1286 3940 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1821 3940 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2378 3940 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2917 3940 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 3357 3940 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 3647 3940 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 3875 3940 [data1_8, data1_9]

noncomputable def data3_0 : Block := childBatch 16 0 0 3532 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 680 3533 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1474 3533 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 2207 3533 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 2904 3533 [data2_4, data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 133 3533 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 122 3533 [data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 3655 3533 [data2_7, data2_8]

noncomputable def data4_0 : Block := childBatch 16 0 0 3432 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1589 3432 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 1124 3432 [data3_3, data3_4, data3_5]
noncomputable def data4_3 : Block := childBatch 16 0 66 3432 [data3_5, data3_6]
noncomputable def data4_4 : Block := childBatch 16 0 1177 3433 [data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 2814 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1607 2815 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 741 2815 [data4_3, data4_4]

noncomputable def data6_0 : Block := childBatch 16 0 0 2258 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 836 2258 [data5_1, data5_2]

noncomputable def data7_0 : Block := childBatch 16 0 0 1733 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 325 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 8 [data8_0]

