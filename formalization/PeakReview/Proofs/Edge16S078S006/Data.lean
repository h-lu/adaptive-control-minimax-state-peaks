module

public import PeakReview.Proofs.Edge16S078.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3647 3777 [Edge16S078.data20_77, Edge16S078.data20_78]
noncomputable def data0_1 : Block := childBatch 16 0 3547 3778 [Edge16S078.data20_78, Edge16S078.data20_79]
noncomputable def data0_2 : Block := childBatch 16 0 3433 3777 [Edge16S078.data20_79, Edge16S078.data20_80]
noncomputable def data0_3 : Block := childBatch 16 0 3371 3778 [Edge16S078.data20_80, Edge16S078.data20_81]
noncomputable def data0_4 : Block := childBatch 16 0 3445 3777 [Edge16S078.data20_81, Edge16S078.data20_82]
noncomputable def data0_5 : Block := childBatch 16 0 3531 3778 [Edge16S078.data20_82, Edge16S078.data20_83]
noncomputable def data0_6 : Block := childBatch 16 0 3337 3777 [Edge16S078.data20_83, Edge16S078.data20_84]
noncomputable def data0_7 : Block := childBatch 16 0 3079 3778 [Edge16S078.data20_84, Edge16S078.data20_85]
noncomputable def data0_8 : Block := childBatch 16 0 2848 3777 [Edge16S078.data20_85, Edge16S078.data20_86]
noncomputable def data0_9 : Block := childBatch 16 0 2725 3778 [Edge16S078.data20_86, Edge16S078.data20_87]
noncomputable def data0_10 : Block := childBatch 16 0 2709 3777 [Edge16S078.data20_87, Edge16S078.data20_88]
noncomputable def data0_11 : Block := childBatch 16 0 2669 3778 [Edge16S078.data20_88, Edge16S078.data20_89]
noncomputable def data0_12 : Block := childBatch 16 0 2585 3778 [Edge16S078.data20_89, Edge16S078.data20_90]

noncomputable def data1_0 : Block := childBatch 16 0 0 3967 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 369 3967 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 855 3968 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1293 3967 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1731 3968 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2105 3967 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2435 3967 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2752 3968 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 2900 3967 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3072 3968 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3287 3967 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 3530 3968 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3985 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3985 3986 [data1_0, data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 71 3986 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 168 3986 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 267 3986 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 402 3986 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 361 3986 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 258 3986 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 216 3986 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 211 3986 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 134 3986 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 54 3986 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3782 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3782 3783 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3378 3783 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 2969 3783 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2670 3783 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2422 3783 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2370 3782 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2132 3783 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 1868 3783 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1441 3783 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1002 3783 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 695 3783 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 353 3783 [data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3977 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3977 3978 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3611 3978 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 3136 3978 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 2873 3978 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 2606 3978 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 2492 3978 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 2343 3977 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 2112 3978 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 16 0 1920 3978 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 16 0 1624 3978 [data3_9, data3_10]
noncomputable def data4_11 : Block := childBatch 16 0 1261 3978 [data3_10, data3_11]
noncomputable def data4_12 : Block := childBatch 16 0 989 3978 [data3_11, data3_12]
noncomputable def data4_13 : Block := childBatch 16 0 459 3978 [data3_12]

noncomputable def data5_0 : Block := childBatch 16 0 0 3999 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 155 3999 [data4_1]
noncomputable def data5_2 : Block := childBatch 16 0 4154 3999 [data4_1, data4_2]
noncomputable def data5_3 : Block := childBatch 16 0 3976 3999 [data4_2, data4_3]
noncomputable def data5_4 : Block := childBatch 16 0 3755 3999 [data4_3, data4_4]
noncomputable def data5_5 : Block := childBatch 16 0 3512 3999 [data4_4, data4_5]
noncomputable def data5_6 : Block := childBatch 16 0 3665 3999 [data4_5, data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 126 3999 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 222 3999 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 321 3999 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 16 0 379 3999 [data4_10, data4_11]
noncomputable def data5_11 : Block := childBatch 16 0 420 3999 [data4_11, data4_12]
noncomputable def data5_12 : Block := childBatch 16 0 415 3999 [data4_12, data4_13]
noncomputable def data5_13 : Block := childBatch 16 0 232 3999 [data4_13]

noncomputable def data6_0 : Block := childBatch 16 0 0 3917 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 684 3917 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1328 3918 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 1802 3917 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 2246 3917 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 16 0 2727 3918 [data5_5, data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 208 3917 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 942 3917 [data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 1486 3918 [data5_9, data5_10]
noncomputable def data6_9 : Block := childBatch 16 0 1840 3917 [data5_10, data5_11]
noncomputable def data6_10 : Block := childBatch 16 0 2345 3917 [data5_11, data5_12]
noncomputable def data6_11 : Block := childBatch 16 0 2900 3918 [data5_12, data5_13]

noncomputable def data7_0 : Block := childBatch 16 0 0 3638 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1446 3639 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 796 3639 [data6_3, data6_4]
noncomputable def data7_3 : Block := childBatch 16 0 2070 3639 [data6_4, data6_5, data6_6]
noncomputable def data7_4 : Block := childBatch 16 0 1181 3638 [data6_6, data6_7]
noncomputable def data7_5 : Block := childBatch 16 0 2175 3639 [data6_7, data6_8, data6_9]
noncomputable def data7_6 : Block := childBatch 16 0 457 3639 [data6_9, data6_10]
noncomputable def data7_7 : Block := childBatch 16 0 1357 3639 [data6_10, data6_11]

noncomputable def data8_0 : Block := childBatch 16 0 0 3147 [data7_0, data7_1, data7_2, data7_3]
noncomputable def data8_1 : Block := childBatch 16 0 322 3148 [data7_3, data7_4]
noncomputable def data8_2 : Block := childBatch 16 0 1640 3148 [data7_4, data7_5, data7_6]
noncomputable def data8_3 : Block := childBatch 16 0 893 3148 [data7_6, data7_7]

noncomputable def data9_0 : Block := childBatch 16 0 0 3530 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 1698 3530 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 2348 3530 [data8_2, data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3766 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 1706 3767 [data9_1, data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3939 [data10_0, data10_1]

noncomputable def data12_0 : Block := childBatch 16 0 0 1114 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 478 [data12_0]

noncomputable def data14_0 : Block := childBatch 16 0 0 62 [data13_0]

