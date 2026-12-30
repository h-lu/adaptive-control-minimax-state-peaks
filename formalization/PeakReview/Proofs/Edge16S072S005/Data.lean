module

public import PeakReview.Proofs.Edge16S072.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1691 4025 [Edge16S072.data20_65, Edge16S072.data20_66]
noncomputable def data0_1 : Block := childBatch 16 0 1620 4025 [Edge16S072.data20_66, Edge16S072.data20_67]
noncomputable def data0_2 : Block := childBatch 16 0 1648 4025 [Edge16S072.data20_67, Edge16S072.data20_68]
noncomputable def data0_3 : Block := childBatch 16 0 1687 4025 [Edge16S072.data20_68, Edge16S072.data20_69]
noncomputable def data0_4 : Block := childBatch 16 0 1709 4025 [Edge16S072.data20_69, Edge16S072.data20_70]
noncomputable def data0_5 : Block := childBatch 16 0 1559 4026 [Edge16S072.data20_70, Edge16S072.data20_71]
noncomputable def data0_6 : Block := childBatch 16 0 1344 4025 [Edge16S072.data20_71, Edge16S072.data20_72]
noncomputable def data0_7 : Block := childBatch 16 0 1324 4025 [Edge16S072.data20_72, Edge16S072.data20_73]
noncomputable def data0_8 : Block := childBatch 16 0 1492 4025 [Edge16S072.data20_73, Edge16S072.data20_74]
noncomputable def data0_9 : Block := childBatch 16 0 1438 4025 [Edge16S072.data20_74, Edge16S072.data20_75]
noncomputable def data0_10 : Block := childBatch 16 0 1292 4025 [Edge16S072.data20_75, Edge16S072.data20_76]
noncomputable def data0_11 : Block := childBatch 16 0 1235 4026 [Edge16S072.data20_76, Edge16S072.data20_77]

noncomputable def data1_0 : Block := childBatch 16 0 0 3892 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3892 3893 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3566 3893 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3303 3893 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2825 3892 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2403 3893 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2001 3893 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1616 3893 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1273 3892 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 929 3893 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 689 3893 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 441 3893 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 227 3893 [data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3921 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3921 3921 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3665 3921 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3458 3922 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3181 3921 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2827 3921 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2552 3922 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2226 3921 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 2030 3921 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1863 3921 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1600 3922 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 1275 3921 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 876 3921 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 444 3922 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3953 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3953 3953 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3383 3954 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 2593 3953 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 1899 3954 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 1196 3953 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 732 3954 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 233 3953 [data2_6]
noncomputable def data3_8 : Block := childBatch 16 0 4186 3953 [data2_6, data2_7]
noncomputable def data3_9 : Block := childBatch 16 0 3739 3954 [data2_7, data2_8]
noncomputable def data3_10 : Block := childBatch 16 0 3317 3953 [data2_8, data2_9]
noncomputable def data3_11 : Block := childBatch 16 0 2813 3954 [data2_9, data2_10]
noncomputable def data3_12 : Block := childBatch 16 0 2358 3953 [data2_10, data2_11]
noncomputable def data3_13 : Block := childBatch 16 0 2035 3954 [data2_11, data2_12]
noncomputable def data3_14 : Block := childBatch 16 0 1467 3953 [data2_12, data2_13]
noncomputable def data3_15 : Block := childBatch 16 0 783 3954 [data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3860 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3860 3861 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3555 3860 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 3200 3861 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 2628 3860 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 1993 3861 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 1281 3861 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 536 3860 [data3_6]
noncomputable def data4_8 : Block := childBatch 16 0 4396 3861 [data3_6, data3_7]
noncomputable def data4_9 : Block := childBatch 16 0 3594 3860 [data3_7, data3_8]
noncomputable def data4_10 : Block := childBatch 16 0 2852 3861 [data3_8, data3_9]
noncomputable def data4_11 : Block := childBatch 16 0 2022 3860 [data3_9, data3_10]
noncomputable def data4_12 : Block := childBatch 16 0 1257 3861 [data3_10, data3_11]
noncomputable def data4_13 : Block := childBatch 16 0 518 3861 [data3_11]
noncomputable def data4_14 : Block := childBatch 16 0 4379 3860 [data3_11, data3_12]
noncomputable def data4_15 : Block := childBatch 16 0 3610 3861 [data3_12, data3_13]
noncomputable def data4_16 : Block := childBatch 16 0 2863 3860 [data3_13, data3_14]
noncomputable def data4_17 : Block := childBatch 16 0 1996 3861 [data3_14, data3_15]
noncomputable def data4_18 : Block := childBatch 16 0 1008 3861 [data3_15]

noncomputable def data5_0 : Block := childBatch 16 0 0 3987 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 198 3988 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 544 3988 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 831 3988 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 1386 3988 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 2001 3988 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 2448 3988 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 2997 3988 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 3438 3988 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 3679 3987 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 16 0 3862 3988 [data4_10, data4_11, data4_12]
noncomputable def data5_11 : Block := childBatch 16 0 64 3988 [data4_12, data4_13]
noncomputable def data5_12 : Block := childBatch 16 0 230 3988 [data4_13, data4_14]
noncomputable def data5_13 : Block := childBatch 16 0 353 3988 [data4_14, data4_15]
noncomputable def data5_14 : Block := childBatch 16 0 461 3988 [data4_15, data4_16]
noncomputable def data5_15 : Block := childBatch 16 0 451 3988 [data4_16, data4_17]
noncomputable def data5_16 : Block := childBatch 16 0 396 3988 [data4_17, data4_18]
noncomputable def data5_17 : Block := childBatch 16 0 241 3988 [data4_18]

noncomputable def data6_0 : Block := childBatch 16 0 0 3816 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 269 3816 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 397 3817 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 672 3816 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 1270 3817 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 16 0 1838 3816 [data5_5, data5_6]
noncomputable def data6_6 : Block := childBatch 16 0 2485 3817 [data5_6, data5_7]
noncomputable def data6_7 : Block := childBatch 16 0 3117 3816 [data5_7, data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 243 3817 [data5_9, data5_10]
noncomputable def data6_9 : Block := childBatch 16 0 441 3816 [data5_10, data5_11]
noncomputable def data6_10 : Block := childBatch 16 0 555 3817 [data5_11, data5_12]
noncomputable def data6_11 : Block := childBatch 16 0 801 3816 [data5_12, data5_13]
noncomputable def data6_12 : Block := childBatch 16 0 927 3817 [data5_13, data5_14]
noncomputable def data6_13 : Block := childBatch 16 0 979 3816 [data5_14, data5_15]
noncomputable def data6_14 : Block := childBatch 16 0 970 3817 [data5_15, data5_16]
noncomputable def data6_15 : Block := childBatch 16 0 640 3816 [data5_16, data5_17]
noncomputable def data6_16 : Block := childBatch 16 0 368 3817 [data5_17]

noncomputable def data7_0 : Block := childBatch 16 0 0 3966 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1230 3967 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 16 0 2447 3967 [data6_2, data6_3, data6_4]
noncomputable def data7_3 : Block := childBatch 16 0 1572 3967 [data6_4, data6_5, data6_6]
noncomputable def data7_4 : Block := childBatch 16 0 1514 3967 [data6_6, data6_7, data6_8]
noncomputable def data7_5 : Block := childBatch 16 0 1349 3967 [data6_8, data6_9, data6_10]
noncomputable def data7_6 : Block := childBatch 16 0 429 3967 [data6_10, data6_11, data6_12]
noncomputable def data7_7 : Block := childBatch 16 0 227 3967 [data6_12, data6_13]
noncomputable def data7_8 : Block := childBatch 16 0 2012 3967 [data6_13, data6_14, data6_15]
noncomputable def data7_9 : Block := childBatch 16 0 1367 3967 [data6_15, data6_16]

noncomputable def data8_0 : Block := childBatch 16 0 0 3931 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1146 3932 [data7_1, data7_2, data7_3, data7_4]
noncomputable def data8_2 : Block := childBatch 16 0 211 3931 [data7_4, data7_5, data7_6, data7_7]
noncomputable def data8_3 : Block := childBatch 16 0 875 3932 [data7_7, data7_8, data7_9]

noncomputable def data9_0 : Block := childBatch 16 0 0 3113 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3113 3114 [data8_0, data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 79 3114 [data8_2, data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3269 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 314 3270 [data9_1, data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 2352 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 2352 2353 [data10_0, data10_1]

noncomputable def data12_0 : Block := childBatch 16 0 0 2780 [data11_0, data11_1]

noncomputable def data13_0 : Block := childBatch 16 0 0 1662 [data12_0]

noncomputable def data14_0 : Block := childBatch 16 0 0 670 [data13_0]

noncomputable def data15_0 : Block := childBatch 16 0 0 139 [data14_0]

