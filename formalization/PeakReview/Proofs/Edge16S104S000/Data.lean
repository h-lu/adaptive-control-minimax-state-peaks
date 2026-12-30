module

public import PeakReview.Proofs.Edge16S104.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3741 [Edge16S104.data19_0]
noncomputable def data0_1 : Block := childBatch 16 0 3741 3741 [Edge16S104.data19_0, Edge16S104.data19_1]
noncomputable def data0_2 : Block := childBatch 16 0 3390 3741 [Edge16S104.data19_1, Edge16S104.data19_2]
noncomputable def data0_3 : Block := childBatch 16 0 3072 3741 [Edge16S104.data19_2, Edge16S104.data19_3]
noncomputable def data0_4 : Block := childBatch 16 0 2660 3741 [Edge16S104.data19_3, Edge16S104.data19_4]
noncomputable def data0_5 : Block := childBatch 16 0 2217 3741 [Edge16S104.data19_4, Edge16S104.data19_5]
noncomputable def data0_6 : Block := childBatch 16 0 1734 3742 [Edge16S104.data19_5, Edge16S104.data19_6]
noncomputable def data0_7 : Block := childBatch 16 0 1158 3741 [Edge16S104.data19_6, Edge16S104.data19_7]
noncomputable def data0_8 : Block := childBatch 16 0 450 3741 [Edge16S104.data19_7]
noncomputable def data0_9 : Block := childBatch 16 0 4191 3741 [Edge16S104.data19_7, Edge16S104.data19_8]
noncomputable def data0_10 : Block := childBatch 16 0 3545 3741 [Edge16S104.data19_8, Edge16S104.data19_9]
noncomputable def data0_11 : Block := childBatch 16 0 3010 3741 [Edge16S104.data19_9, Edge16S104.data19_10]
noncomputable def data0_12 : Block := childBatch 16 0 2215 3742 [Edge16S104.data19_10, Edge16S104.data19_11]

noncomputable def data1_0 : Block := childBatch 16 0 0 3758 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 387 3759 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 758 3759 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1280 3759 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1662 3759 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1930 3759 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2212 3758 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2459 3759 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 2798 3759 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3050 3759 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3282 3759 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 3456 3759 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3940 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 967 3940 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1722 3940 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2525 3940 [data1_3, data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 33 3940 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 656 3940 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 1351 3940 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 2106 3940 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 2701 3940 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 3139 3941 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3826 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 902 3827 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1722 3827 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 2265 3827 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 2885 3826 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 3433 3827 [data2_5, data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 129 3827 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 177 3827 [data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 105 3827 [data2_9]

noncomputable def data4_0 : Block := childBatch 16 0 0 3643 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 866 3643 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1465 3644 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2054 3643 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 2624 3643 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2871 3644 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 3041 3643 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 3211 3644 [data3_7, data3_8]

noncomputable def data5_0 : Block := childBatch 16 0 0 3798 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1147 3799 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 1975 3799 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 2490 3799 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 2887 3799 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 3060 3799 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 3196 3799 [data4_6, data4_7]

noncomputable def data6_0 : Block := childBatch 16 0 0 3481 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1248 3482 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 2179 3481 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 2615 3482 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 2648 3481 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 16 0 2804 3482 [data5_5, data5_6]

noncomputable def data7_0 : Block := childBatch 16 0 0 4026 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 484 4027 [data6_2, data6_3, data6_4]
noncomputable def data7_2 : Block := childBatch 16 0 136 4027 [data6_4, data6_5]

noncomputable def data8_0 : Block := childBatch 16 0 0 3483 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1457 3484 [data7_1, data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 2063 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 161 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 13 [data10_0]

