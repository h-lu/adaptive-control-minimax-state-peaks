module

public import PeakReview.Proofs.Edge16S110.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3291 3937 [Edge16S110.data19_34, Edge16S110.data19_35]
noncomputable def data0_1 : Block := childBatch 16 0 2556 3938 [Edge16S110.data19_35, Edge16S110.data19_36]
noncomputable def data0_2 : Block := childBatch 16 0 1981 3938 [Edge16S110.data19_36, Edge16S110.data19_37]
noncomputable def data0_3 : Block := childBatch 16 0 1257 3938 [Edge16S110.data19_37, Edge16S110.data19_38]
noncomputable def data0_4 : Block := childBatch 16 0 611 3938 [Edge16S110.data19_38]
noncomputable def data0_5 : Block := childBatch 16 0 4549 3938 [Edge16S110.data19_38, Edge16S110.data19_39]
noncomputable def data0_6 : Block := childBatch 16 0 3926 3937 [Edge16S110.data19_39, Edge16S110.data19_40]
noncomputable def data0_7 : Block := childBatch 16 0 3222 3938 [Edge16S110.data19_40, Edge16S110.data19_41]
noncomputable def data0_8 : Block := childBatch 16 0 2622 3938 [Edge16S110.data19_41, Edge16S110.data19_42]
noncomputable def data0_9 : Block := childBatch 16 0 1878 3938 [Edge16S110.data19_42, Edge16S110.data19_43]
noncomputable def data0_10 : Block := childBatch 16 0 1191 3938 [Edge16S110.data19_43, Edge16S110.data19_44]
noncomputable def data0_11 : Block := childBatch 16 0 484 3938 [Edge16S110.data19_44]
noncomputable def data0_12 : Block := childBatch 16 0 4422 3938 [Edge16S110.data19_44, Edge16S110.data19_45]

noncomputable def data1_0 : Block := childBatch 16 0 0 3951 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 123 3951 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 337 3951 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 538 3951 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 609 3952 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 579 3951 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 516 3951 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 411 3951 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 380 3952 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 240 3951 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 155 3951 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 43 3951 [data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 3994 3952 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3909 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 91 3910 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 216 3910 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 462 3909 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 522 3910 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 529 3910 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 400 3909 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 556 3910 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 513 3910 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 540 3909 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 360 3910 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 218 3910 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 48 3910 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3793 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3793 3794 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3687 3793 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3471 3794 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3107 3793 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2804 3794 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2428 3794 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2104 3793 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 2009 3794 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1651 3793 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1375 3794 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1026 3793 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 727 3794 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 447 3794 [data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3804 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3804 3805 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3523 3805 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 3330 3805 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 3136 3805 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 2882 3804 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 2545 3805 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 2316 3805 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 2291 3805 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 16 0 2031 3805 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 16 0 1800 3804 [data3_9, data3_10]
noncomputable def data4_11 : Block := childBatch 16 0 1507 3805 [data3_10, data3_11]
noncomputable def data4_12 : Block := childBatch 16 0 1101 3805 [data3_11, data3_12]
noncomputable def data4_13 : Block := childBatch 16 0 736 3805 [data3_12, data3_13]
noncomputable def data4_14 : Block := childBatch 16 0 369 3805 [data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3785 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 3785 3786 [data4_0, data4_1]
noncomputable def data5_2 : Block := childBatch 16 0 3645 3786 [data4_1, data4_2]
noncomputable def data5_3 : Block := childBatch 16 0 3494 3786 [data4_2, data4_3]
noncomputable def data5_4 : Block := childBatch 16 0 3117 3786 [data4_3, data4_4]
noncomputable def data5_5 : Block := childBatch 16 0 2987 3785 [data4_4, data4_5]
noncomputable def data5_6 : Block := childBatch 16 0 2884 3786 [data4_5, data4_6]
noncomputable def data5_7 : Block := childBatch 16 0 2659 3786 [data4_6, data4_7]
noncomputable def data5_8 : Block := childBatch 16 0 2484 3786 [data4_7, data4_8]
noncomputable def data5_9 : Block := childBatch 16 0 2311 3786 [data4_8, data4_9]
noncomputable def data5_10 : Block := childBatch 16 0 1955 3785 [data4_9, data4_10]
noncomputable def data5_11 : Block := childBatch 16 0 1598 3786 [data4_10, data4_11]
noncomputable def data5_12 : Block := childBatch 16 0 1343 3786 [data4_11, data4_12]
noncomputable def data5_13 : Block := childBatch 16 0 1248 3786 [data4_12, data4_13]
noncomputable def data5_14 : Block := childBatch 16 0 896 3786 [data4_13, data4_14]
noncomputable def data5_15 : Block := childBatch 16 0 537 3786 [data4_14]

noncomputable def data6_0 : Block := childBatch 16 0 0 3967 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 568 3968 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1011 3967 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 1615 3968 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 2343 3967 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 16 0 3114 3968 [data5_5, data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 406 3968 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 884 3967 [data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 1272 3968 [data5_9, data5_10]
noncomputable def data6_9 : Block := childBatch 16 0 1680 3967 [data5_10, data5_11]
noncomputable def data6_10 : Block := childBatch 16 0 2141 3968 [data5_11, data5_12]
noncomputable def data6_11 : Block := childBatch 16 0 2646 3967 [data5_12, data5_13]
noncomputable def data6_12 : Block := childBatch 16 0 3179 3968 [data5_13, data5_14]
noncomputable def data6_13 : Block := childBatch 16 0 3541 3968 [data5_14, data5_15]

noncomputable def data7_0 : Block := childBatch 16 0 0 3838 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 744 3839 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 16 0 1476 3839 [data6_2, data6_3]
noncomputable def data7_3 : Block := childBatch 16 0 2315 3839 [data6_3, data6_4, data6_5]
noncomputable def data7_4 : Block := childBatch 16 0 305 3839 [data6_5, data6_6]
noncomputable def data7_5 : Block := childBatch 16 0 1148 3839 [data6_6, data6_7]
noncomputable def data7_6 : Block := childBatch 16 0 1891 3839 [data6_7, data6_8]
noncomputable def data7_7 : Block := childBatch 16 0 2654 3839 [data6_8, data6_9, data6_10]
noncomputable def data7_8 : Block := childBatch 16 0 574 3839 [data6_10, data6_11]
noncomputable def data7_9 : Block := childBatch 16 0 1571 3839 [data6_11, data6_12]
noncomputable def data7_10 : Block := childBatch 16 0 2421 3839 [data6_12, data6_13]

noncomputable def data8_0 : Block := childBatch 16 0 0 3959 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1256 3959 [data7_1, data7_2, data7_3]
noncomputable def data8_2 : Block := childBatch 16 0 122 3959 [data7_3, data7_4]
noncomputable def data8_3 : Block := childBatch 16 0 1788 3959 [data7_4, data7_5, data7_6]
noncomputable def data8_4 : Block := childBatch 16 0 749 3959 [data7_6, data7_7]
noncomputable def data8_5 : Block := childBatch 16 0 2310 3959 [data7_7, data7_8, data7_9]
noncomputable def data8_6 : Block := childBatch 16 0 1416 3960 [data7_9, data7_10]

noncomputable def data9_0 : Block := childBatch 16 0 0 3563 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 1501 3563 [data8_1, data8_2, data8_3]
noncomputable def data9_2 : Block := childBatch 16 0 1415 3563 [data8_3, data8_4, data8_5]
noncomputable def data9_3 : Block := childBatch 16 0 910 3564 [data8_5, data8_6]

noncomputable def data10_0 : Block := childBatch 16 0 0 2406 [data9_0, data9_1, data9_2]
noncomputable def data10_1 : Block := childBatch 16 0 484 2406 [data9_2, data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 1134 [data10_0, data10_1]

noncomputable def data12_0 : Block := childBatch 16 0 0 139 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 28 [data12_0]

