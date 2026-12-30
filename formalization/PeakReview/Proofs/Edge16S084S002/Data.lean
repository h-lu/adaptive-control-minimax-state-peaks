module

public import PeakReview.Proofs.Edge16S084.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3897 3828 [Edge16S084.data21_26, Edge16S084.data21_27]
noncomputable def data0_1 : Block := childBatch 16 0 3757 3828 [Edge16S084.data21_27, Edge16S084.data21_28]
noncomputable def data0_2 : Block := childBatch 16 0 3773 3828 [Edge16S084.data21_28, Edge16S084.data21_29]
noncomputable def data0_3 : Block := childBatch 16 0 3752 3828 [Edge16S084.data21_29, Edge16S084.data21_30]
noncomputable def data0_4 : Block := childBatch 16 0 3677 3828 [Edge16S084.data21_30, Edge16S084.data21_31]
noncomputable def data0_5 : Block := childBatch 16 0 3457 3828 [Edge16S084.data21_31, Edge16S084.data21_32]
noncomputable def data0_6 : Block := childBatch 16 0 3370 3829 [Edge16S084.data21_32, Edge16S084.data21_33]
noncomputable def data0_7 : Block := childBatch 16 0 3270 3828 [Edge16S084.data21_33, Edge16S084.data21_34]
noncomputable def data0_8 : Block := childBatch 16 0 3222 3828 [Edge16S084.data21_34, Edge16S084.data21_35]
noncomputable def data0_9 : Block := childBatch 16 0 3236 3828 [Edge16S084.data21_35, Edge16S084.data21_36]
noncomputable def data0_10 : Block := childBatch 16 0 3086 3828 [Edge16S084.data21_36, Edge16S084.data21_37]
noncomputable def data0_11 : Block := childBatch 16 0 2932 3828 [Edge16S084.data21_37, Edge16S084.data21_38]
noncomputable def data0_12 : Block := childBatch 16 0 2685 3829 [Edge16S084.data21_38, Edge16S084.data21_39]

noncomputable def data1_0 : Block := childBatch 16 0 0 3792 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3792 3792 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3756 3792 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3550 3793 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3342 3792 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2895 3792 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2618 3793 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2235 3792 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1982 3792 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1696 3792 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1311 3793 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 1078 3792 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 718 3792 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 349 3793 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 4029 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 4029 4030 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3428 4030 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2776 4029 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2298 4030 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 1986 4030 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1774 4030 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1633 4029 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1536 4030 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1323 4030 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1209 4030 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 1007 4029 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 830 4030 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 622 4030 [data1_12, data1_13]
noncomputable def data2_14 : Block := childBatch 16 0 286 4030 [data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3864 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3864 3865 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3037 3864 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 2219 3865 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 1455 3864 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 650 3865 [data2_4]
noncomputable def data3_6 : Block := childBatch 16 0 4515 3864 [data2_4, data2_5]
noncomputable def data3_7 : Block := childBatch 16 0 3808 3865 [data2_5, data2_6]
noncomputable def data3_8 : Block := childBatch 16 0 3163 3865 [data2_6, data2_7]
noncomputable def data3_9 : Block := childBatch 16 0 2526 3864 [data2_7, data2_8]
noncomputable def data3_10 : Block := childBatch 16 0 1847 3865 [data2_8, data2_9]
noncomputable def data3_11 : Block := childBatch 16 0 1036 3864 [data2_9, data2_10]
noncomputable def data3_12 : Block := childBatch 16 0 387 3865 [data2_10]
noncomputable def data3_13 : Block := childBatch 16 0 4252 3864 [data2_10, data2_11]
noncomputable def data3_14 : Block := childBatch 16 0 3582 3865 [data2_11, data2_12]
noncomputable def data3_15 : Block := childBatch 16 0 2854 3864 [data2_12, data2_13]
noncomputable def data3_16 : Block := childBatch 16 0 1923 3865 [data2_13, data2_14]
noncomputable def data3_17 : Block := childBatch 16 0 941 3865 [data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3983 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 133 3984 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 449 3984 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 776 3983 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1184 3984 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 1555 3984 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 1928 3983 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 2300 3984 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 2456 3984 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 2669 3984 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 2937 3983 [data3_10, data3_11]
noncomputable def data4_11 : Block := childBatch 16 0 3064 3984 [data3_11, data3_12]
noncomputable def data4_12 : Block := childBatch 16 0 3247 3984 [data3_12, data3_13]
noncomputable def data4_13 : Block := childBatch 16 0 3438 3983 [data3_13, data3_14]
noncomputable def data4_14 : Block := childBatch 16 0 3617 3984 [data3_14, data3_15]
noncomputable def data4_15 : Block := childBatch 16 0 3559 3984 [data3_15, data3_16]
noncomputable def data4_16 : Block := childBatch 16 0 3605 3984 [data3_16, data3_17]

noncomputable def data5_0 : Block := childBatch 16 0 0 3916 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 159 3916 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 393 3917 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 475 3916 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 506 3916 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 541 3917 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 726 3916 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 957 3917 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 1277 3916 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 1641 3916 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 16 0 2023 3917 [data4_10, data4_11]
noncomputable def data5_11 : Block := childBatch 16 0 2469 3916 [data4_11, data4_12]
noncomputable def data5_12 : Block := childBatch 16 0 2773 3916 [data4_12, data4_13]
noncomputable def data5_13 : Block := childBatch 16 0 2948 3917 [data4_13, data4_14]
noncomputable def data5_14 : Block := childBatch 16 0 3253 3916 [data4_14, data4_15]
noncomputable def data5_15 : Block := childBatch 16 0 3507 3917 [data4_15, data4_16]

noncomputable def data6_0 : Block := childBatch 16 0 0 3933 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1145 3933 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 2281 3933 [data5_2, data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 611 3933 [data5_4, data5_5]
noncomputable def data6_4 : Block := childBatch 16 0 1840 3933 [data5_5, data5_6, data5_7]
noncomputable def data6_5 : Block := childBatch 16 0 557 3933 [data5_7, data5_8]
noncomputable def data6_6 : Block := childBatch 16 0 1748 3933 [data5_8, data5_9, data5_10]
noncomputable def data6_7 : Block := childBatch 16 0 285 3933 [data5_10, data5_11]
noncomputable def data6_8 : Block := childBatch 16 0 1563 3933 [data5_11, data5_12, data5_13]
noncomputable def data6_9 : Block := childBatch 16 0 201 3933 [data5_13, data5_14]
noncomputable def data6_10 : Block := childBatch 16 0 1393 3933 [data5_14, data5_15]

noncomputable def data7_0 : Block := childBatch 16 0 0 3561 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1683 3562 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 1441 3561 [data6_3, data6_4, data6_5]
noncomputable def data7_3 : Block := childBatch 16 0 1270 3562 [data6_5, data6_6, data6_7]
noncomputable def data7_4 : Block := childBatch 16 0 1220 3561 [data6_7, data6_8, data6_9]
noncomputable def data7_5 : Block := childBatch 16 0 683 3562 [data6_9, data6_10]

noncomputable def data8_0 : Block := childBatch 16 0 0 3981 [data7_0, data7_1, data7_2]
noncomputable def data8_1 : Block := childBatch 16 0 1247 3982 [data7_2, data7_3, data7_4, data7_5]

noncomputable def data9_0 : Block := childBatch 16 0 0 2692 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 608 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 126 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 52 [data11_0]

