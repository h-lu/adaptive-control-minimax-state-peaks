module

public import PeakReview.Proofs.Edge16S107.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2147 3804 [Edge16S107.data20_24, Edge16S107.data20_25]
noncomputable def data0_1 : Block := childBatch 16 0 2048 3804 [Edge16S107.data20_25, Edge16S107.data20_26]
noncomputable def data0_2 : Block := childBatch 16 0 1918 3805 [Edge16S107.data20_26, Edge16S107.data20_27]
noncomputable def data0_3 : Block := childBatch 16 0 1691 3804 [Edge16S107.data20_27, Edge16S107.data20_28]
noncomputable def data0_4 : Block := childBatch 16 0 1381 3805 [Edge16S107.data20_28, Edge16S107.data20_29]
noncomputable def data0_5 : Block := childBatch 16 0 1111 3804 [Edge16S107.data20_29, Edge16S107.data20_30]
noncomputable def data0_6 : Block := childBatch 16 0 852 3805 [Edge16S107.data20_30, Edge16S107.data20_31]
noncomputable def data0_7 : Block := childBatch 16 0 707 3804 [Edge16S107.data20_31, Edge16S107.data20_32]
noncomputable def data0_8 : Block := childBatch 16 0 463 3805 [Edge16S107.data20_32, Edge16S107.data20_33]
noncomputable def data0_9 : Block := childBatch 16 0 153 3804 [Edge16S107.data20_33]
noncomputable def data0_10 : Block := childBatch 16 0 3957 3805 [Edge16S107.data20_33, Edge16S107.data20_34]
noncomputable def data0_11 : Block := childBatch 16 0 3536 3804 [Edge16S107.data20_34, Edge16S107.data20_35]
noncomputable def data0_12 : Block := childBatch 16 0 2974 3805 [Edge16S107.data20_35, Edge16S107.data20_36]

noncomputable def data1_0 : Block := childBatch 16 0 0 3909 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 186 3909 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 281 3909 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 306 3909 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 118 3909 [data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 4027 3909 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3873 3909 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 3770 3909 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3735 3909 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 3786 3909 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 3708 3909 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 3784 3909 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 3830 3910 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3851 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3851 3852 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3657 3852 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3405 3852 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3153 3852 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2826 3852 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2447 3852 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2180 3852 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1841 3852 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1596 3852 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1352 3852 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 1078 3852 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 756 3852 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 441 3852 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3823 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3823 3824 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3545 3824 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3335 3824 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3066 3824 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2778 3824 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2584 3824 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2281 3824 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 2038 3824 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1811 3824 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1661 3824 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1447 3824 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 1167 3824 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 753 3824 [data2_12, data2_13]
noncomputable def data3_14 : Block := childBatch 16 0 473 3824 [data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3868 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3868 3868 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3247 3868 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 2651 3868 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 1986 3868 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 1283 3869 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 502 3868 [data3_5]
noncomputable def data4_7 : Block := childBatch 16 0 4370 3868 [data3_5, data3_6]
noncomputable def data4_8 : Block := childBatch 16 0 3613 3868 [data3_6, data3_7]
noncomputable def data4_9 : Block := childBatch 16 0 2940 3868 [data3_7, data3_8]
noncomputable def data4_10 : Block := childBatch 16 0 2203 3868 [data3_8, data3_9]
noncomputable def data4_11 : Block := childBatch 16 0 1461 3869 [data3_9, data3_10]
noncomputable def data4_12 : Block := childBatch 16 0 650 3868 [data3_10]
noncomputable def data4_13 : Block := childBatch 16 0 4518 3868 [data3_10, data3_11]
noncomputable def data4_14 : Block := childBatch 16 0 3596 3868 [data3_11, data3_12]
noncomputable def data4_15 : Block := childBatch 16 0 2750 3868 [data3_12, data3_13]
noncomputable def data4_16 : Block := childBatch 16 0 1814 3868 [data3_13, data3_14]
noncomputable def data4_17 : Block := childBatch 16 0 927 3869 [data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3962 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 3962 3962 [data4_0, data4_1]
noncomputable def data5_2 : Block := childBatch 16 0 3794 3962 [data4_1, data4_2]
noncomputable def data5_3 : Block := childBatch 16 0 3628 3962 [data4_2, data4_3]
noncomputable def data5_4 : Block := childBatch 16 0 3526 3962 [data4_3, data4_4]
noncomputable def data5_5 : Block := childBatch 16 0 3325 3962 [data4_4, data4_5]
noncomputable def data5_6 : Block := childBatch 16 0 3196 3962 [data4_5, data4_6]
noncomputable def data5_7 : Block := childBatch 16 0 2992 3962 [data4_6, data4_7]
noncomputable def data5_8 : Block := childBatch 16 0 2791 3962 [data4_7, data4_8]
noncomputable def data5_9 : Block := childBatch 16 0 2483 3963 [data4_8, data4_9]
noncomputable def data5_10 : Block := childBatch 16 0 2352 3962 [data4_9, data4_10]
noncomputable def data5_11 : Block := childBatch 16 0 2252 3962 [data4_10, data4_11]
noncomputable def data5_12 : Block := childBatch 16 0 2064 3962 [data4_11, data4_12]
noncomputable def data5_13 : Block := childBatch 16 0 1646 3962 [data4_12, data4_13]
noncomputable def data5_14 : Block := childBatch 16 0 1304 3962 [data4_13, data4_14]
noncomputable def data5_15 : Block := childBatch 16 0 1052 3962 [data4_14, data4_15]
noncomputable def data5_16 : Block := childBatch 16 0 936 3962 [data4_15, data4_16]
noncomputable def data5_17 : Block := childBatch 16 0 728 3962 [data4_16, data4_17]
noncomputable def data5_18 : Block := childBatch 16 0 397 3963 [data4_17]

noncomputable def data6_0 : Block := childBatch 16 0 0 3973 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 653 3974 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1313 3974 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 1859 3974 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 2343 3974 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 16 0 2787 3974 [data5_5, data5_6]
noncomputable def data6_6 : Block := childBatch 16 0 3387 3974 [data5_6, data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 529 3974 [data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 1017 3973 [data5_9, data5_10]
noncomputable def data6_9 : Block := childBatch 16 0 1657 3974 [data5_10, data5_11]
noncomputable def data6_10 : Block := childBatch 16 0 2351 3974 [data5_11, data5_12]
noncomputable def data6_11 : Block := childBatch 16 0 2994 3974 [data5_12, data5_13, data5_14]
noncomputable def data6_12 : Block := childBatch 16 0 330 3974 [data5_14, data5_15]
noncomputable def data6_13 : Block := childBatch 16 0 1078 3974 [data5_15, data5_16]
noncomputable def data6_14 : Block := childBatch 16 0 1859 3974 [data5_16, data5_17]
noncomputable def data6_15 : Block := childBatch 16 0 2512 3974 [data5_17, data5_18]

noncomputable def data7_0 : Block := childBatch 16 0 0 3861 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 906 3862 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 16 0 1696 3862 [data6_2, data6_3]
noncomputable def data7_3 : Block := childBatch 16 0 2337 3862 [data6_3, data6_4]
noncomputable def data7_4 : Block := childBatch 16 0 2930 3862 [data6_4, data6_5, data6_6]
noncomputable def data7_5 : Block := childBatch 16 0 115 3862 [data6_6, data6_7]
noncomputable def data7_6 : Block := childBatch 16 0 663 3862 [data6_7, data6_8]
noncomputable def data7_7 : Block := childBatch 16 0 1343 3862 [data6_8, data6_9]
noncomputable def data7_8 : Block := childBatch 16 0 2137 3862 [data6_9, data6_10]
noncomputable def data7_9 : Block := childBatch 16 0 3025 3862 [data6_10, data6_11, data6_12]
noncomputable def data7_10 : Block := childBatch 16 0 785 3862 [data6_12, data6_13]
noncomputable def data7_11 : Block := childBatch 16 0 1564 3862 [data6_13, data6_14]
noncomputable def data7_12 : Block := childBatch 16 0 2258 3862 [data6_14, data6_15]

noncomputable def data8_0 : Block := childBatch 16 0 0 3717 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1784 3717 [data7_1, data7_2, data7_3]
noncomputable def data8_2 : Block := childBatch 16 0 806 3717 [data7_3, data7_4]
noncomputable def data8_3 : Block := childBatch 16 0 2017 3718 [data7_4, data7_5, data7_6]
noncomputable def data8_4 : Block := childBatch 16 0 647 3717 [data7_6, data7_7, data7_8]
noncomputable def data8_5 : Block := childBatch 16 0 136 3717 [data7_8, data7_9]
noncomputable def data8_6 : Block := childBatch 16 0 1729 3717 [data7_9, data7_10, data7_11]
noncomputable def data8_7 : Block := childBatch 16 0 784 3718 [data7_11, data7_12]

noncomputable def data9_0 : Block := childBatch 16 0 0 3718 [data8_0, data8_1, data8_2]
noncomputable def data9_1 : Block := childBatch 16 0 5 3719 [data8_2, data8_3, data8_4]
noncomputable def data9_2 : Block := childBatch 16 0 115 3718 [data8_4, data8_5, data8_6]
noncomputable def data9_3 : Block := childBatch 16 0 127 3719 [data8_6, data8_7]

noncomputable def data10_0 : Block := childBatch 16 0 0 3442 [data9_0, data9_1, data9_2]
noncomputable def data10_1 : Block := childBatch 16 0 377 3442 [data9_2, data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 2307 [data10_0, data10_1]

noncomputable def data12_0 : Block := childBatch 16 0 0 690 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 370 [data12_0]

noncomputable def data14_0 : Block := childBatch 16 0 0 144 [data13_0]

noncomputable def data15_0 : Block := childBatch 16 0 0 3 [data14_0]

