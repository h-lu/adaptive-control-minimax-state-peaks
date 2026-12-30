module

public import PeakReview.Proofs.Edge16S104.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1480 3741 [Edge16S104.data19_11, Edge16S104.data19_12]
noncomputable def data0_1 : Block := childBatch 16 0 599 3741 [Edge16S104.data19_12]
noncomputable def data0_2 : Block := childBatch 16 0 4340 3741 [Edge16S104.data19_12, Edge16S104.data19_13]
noncomputable def data0_3 : Block := childBatch 16 0 3691 3741 [Edge16S104.data19_13, Edge16S104.data19_14]
noncomputable def data0_4 : Block := childBatch 16 0 3167 3742 [Edge16S104.data19_14, Edge16S104.data19_15]
noncomputable def data0_5 : Block := childBatch 16 0 2498 3741 [Edge16S104.data19_15, Edge16S104.data19_16]
noncomputable def data0_6 : Block := childBatch 16 0 1968 3741 [Edge16S104.data19_16, Edge16S104.data19_17]
noncomputable def data0_7 : Block := childBatch 16 0 1452 3741 [Edge16S104.data19_17, Edge16S104.data19_18]
noncomputable def data0_8 : Block := childBatch 16 0 908 3742 [Edge16S104.data19_18, Edge16S104.data19_19]
noncomputable def data0_9 : Block := childBatch 16 0 197 3741 [Edge16S104.data19_19]
noncomputable def data0_10 : Block := childBatch 16 0 3938 3741 [Edge16S104.data19_19, Edge16S104.data19_20]
noncomputable def data0_11 : Block := childBatch 16 0 3383 3741 [Edge16S104.data19_20, Edge16S104.data19_21]
noncomputable def data0_12 : Block := childBatch 16 0 2670 3742 [Edge16S104.data19_21, Edge16S104.data19_22]

noncomputable def data1_0 : Block := childBatch 16 0 0 3826 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 296 3827 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 560 3827 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 855 3827 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1167 3826 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1598 3827 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 1994 3827 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2272 3827 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 2518 3826 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 2705 3827 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 2938 3827 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 3288 3827 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3749 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 284 3750 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 764 3750 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1075 3750 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1356 3750 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1644 3750 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1899 3750 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2297 3750 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2705 3750 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2984 3750 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3301 3750 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3800 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 113 3800 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 596 3800 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1176 3800 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1544 3800 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 1913 3800 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 2304 3800 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 2686 3800 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 3008 3800 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 3345 3801 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 3734 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 101 3735 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 609 3735 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 951 3735 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1336 3734 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 1703 3735 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 2153 3735 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 2554 3735 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 2833 3735 [data3_8, data3_9]

noncomputable def data5_0 : Block := childBatch 16 0 0 3717 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 143 3718 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 698 3718 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 1039 3718 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 1479 3717 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 1836 3718 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 2418 3718 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 2777 3718 [data4_7, data4_8]

noncomputable def data6_0 : Block := childBatch 16 0 0 3878 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 773 3879 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1756 3879 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 2495 3879 [data5_3, data5_4, data5_5]
noncomputable def data6_4 : Block := childBatch 16 0 550 3879 [data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 16 0 1609 3879 [data5_6, data5_7]

noncomputable def data7_0 : Block := childBatch 16 0 0 3924 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1265 3924 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 16 0 2224 3924 [data6_2, data6_3, data6_4]
noncomputable def data7_3 : Block := childBatch 16 0 879 3924 [data6_4, data6_5]

noncomputable def data8_0 : Block := childBatch 16 0 0 3472 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1176 3472 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 16 0 1885 3472 [data7_2, data7_3]

noncomputable def data9_0 : Block := childBatch 16 0 0 3416 [data8_0, data8_1, data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 339 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 15 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 2 [data11_0]

