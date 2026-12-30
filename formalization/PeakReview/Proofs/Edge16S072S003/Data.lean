module

public import PeakReview.Proofs.Edge16S072.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 176 4025 [Edge16S072.data20_41, Edge16S072.data20_42]
noncomputable def data0_1 : Block := childBatch 16 0 372 4025 [Edge16S072.data20_42, Edge16S072.data20_43]
noncomputable def data0_2 : Block := childBatch 16 0 364 4025 [Edge16S072.data20_43, Edge16S072.data20_44]
noncomputable def data0_3 : Block := childBatch 16 0 246 4026 [Edge16S072.data20_44, Edge16S072.data20_45]
noncomputable def data0_4 : Block := childBatch 16 0 88 4025 [Edge16S072.data20_45, Edge16S072.data20_46]
noncomputable def data0_5 : Block := childBatch 16 0 48 4025 [Edge16S072.data20_46, Edge16S072.data20_47]
noncomputable def data0_6 : Block := childBatch 16 0 16 4025 [Edge16S072.data20_47, Edge16S072.data20_48]
noncomputable def data0_7 : Block := childBatch 16 0 151 4026 [Edge16S072.data20_48, Edge16S072.data20_49]
noncomputable def data0_8 : Block := childBatch 16 0 408 4025 [Edge16S072.data20_49, Edge16S072.data20_50]
noncomputable def data0_9 : Block := childBatch 16 0 920 4025 [Edge16S072.data20_50, Edge16S072.data20_51]
noncomputable def data0_10 : Block := childBatch 16 0 1357 4025 [Edge16S072.data20_51, Edge16S072.data20_52]
noncomputable def data0_11 : Block := childBatch 16 0 1518 4026 [Edge16S072.data20_52, Edge16S072.data20_53]

noncomputable def data1_0 : Block := childBatch 16 0 0 4003 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 154 4003 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 282 4003 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 321 4003 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 275 4003 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 133 4003 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 24 4003 [data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 4027 4003 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3938 4003 [data0_7, data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 40 4003 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 37 4003 [data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 4040 4004 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3865 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3865 3865 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3580 3865 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3280 3865 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2929 3865 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2447 3865 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2070 3866 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1770 3865 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1497 3865 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1250 3865 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 915 3865 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 561 3865 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 294 3866 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3796 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3796 3796 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3184 3796 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 2674 3796 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2247 3796 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 1561 3796 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 792 3796 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 60 3796 [data2_6]
noncomputable def data3_8 : Block := childBatch 16 0 3856 3796 [data2_6, data2_7]
noncomputable def data3_9 : Block := childBatch 16 0 3311 3796 [data2_7, data2_8]
noncomputable def data3_10 : Block := childBatch 16 0 2703 3796 [data2_8, data2_9]
noncomputable def data3_11 : Block := childBatch 16 0 2088 3796 [data2_9, data2_10]
noncomputable def data3_12 : Block := childBatch 16 0 1534 3796 [data2_10, data2_11]
noncomputable def data3_13 : Block := childBatch 16 0 820 3796 [data2_11, data2_12]
noncomputable def data3_14 : Block := childBatch 16 0 346 3796 [data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3985 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 142 3986 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 292 3986 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 642 3985 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 821 3986 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 814 3986 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 639 3985 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 581 3986 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 702 3986 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 822 3985 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 835 3986 [data3_10, data3_11]
noncomputable def data4_11 : Block := childBatch 16 0 799 3986 [data3_11, data3_12]
noncomputable def data4_12 : Block := childBatch 16 0 623 3985 [data3_12, data3_13]
noncomputable def data4_13 : Block := childBatch 16 0 339 3986 [data3_13, data3_14]
noncomputable def data4_14 : Block := childBatch 16 0 193 3986 [data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3700 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 732 3701 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 1414 3701 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 2219 3700 [data4_3, data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 227 3701 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 970 3701 [data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 16 0 1748 3700 [data4_7, data4_8]
noncomputable def data5_7 : Block := childBatch 16 0 2635 3701 [data4_8, data4_9, data4_10]
noncomputable def data5_8 : Block := childBatch 16 0 352 3701 [data4_10, data4_11]
noncomputable def data5_9 : Block := childBatch 16 0 1092 3700 [data4_11, data4_12]
noncomputable def data5_10 : Block := childBatch 16 0 1766 3701 [data4_12, data4_13]
noncomputable def data5_11 : Block := childBatch 16 0 2481 3701 [data4_13, data4_14]

noncomputable def data6_0 : Block := childBatch 16 0 0 3967 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1701 3968 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 906 3967 [data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 2208 3968 [data5_4, data5_5, data5_6]
noncomputable def data6_4 : Block := childBatch 16 0 638 3968 [data5_6, data5_7]
noncomputable def data6_5 : Block := childBatch 16 0 2196 3967 [data5_7, data5_8, data5_9]
noncomputable def data6_6 : Block := childBatch 16 0 726 3968 [data5_9, data5_10]
noncomputable def data6_7 : Block := childBatch 16 0 1887 3968 [data5_10, data5_11]

noncomputable def data7_0 : Block := childBatch 16 0 0 3248 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1638 3248 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 894 3248 [data6_3, data6_4]
noncomputable def data7_3 : Block := childBatch 16 0 1705 3248 [data6_4, data6_5, data6_6]
noncomputable def data7_4 : Block := childBatch 16 0 866 3248 [data6_6, data6_7]

noncomputable def data8_0 : Block := childBatch 16 0 0 3905 [data7_0, data7_1, data7_2]
noncomputable def data8_1 : Block := childBatch 16 0 1064 3906 [data7_2, data7_3, data7_4]

noncomputable def data9_0 : Block := childBatch 16 0 0 2357 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 6 2357 [data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 2434 [data9_0, data9_1]

noncomputable def data11_0 : Block := childBatch 16 0 0 875 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 477 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 219 [data12_0]

noncomputable def data14_0 : Block := childBatch 16 0 0 8 [data13_0]

