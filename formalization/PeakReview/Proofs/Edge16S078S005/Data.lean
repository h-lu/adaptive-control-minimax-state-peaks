module

public import PeakReview.Proofs.Edge16S078.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3340 3777 [Edge16S078.data20_64, Edge16S078.data20_65]
noncomputable def data0_1 : Block := childBatch 16 0 3427 3778 [Edge16S078.data20_65, Edge16S078.data20_66]
noncomputable def data0_2 : Block := childBatch 16 0 3570 3777 [Edge16S078.data20_66, Edge16S078.data20_67, Edge16S078.data20_68]
noncomputable def data0_3 : Block := childBatch 16 0 98 3778 [Edge16S078.data20_68, Edge16S078.data20_69]
noncomputable def data0_4 : Block := childBatch 16 0 209 3777 [Edge16S078.data20_69, Edge16S078.data20_70]
noncomputable def data0_5 : Block := childBatch 16 0 405 3778 [Edge16S078.data20_70, Edge16S078.data20_71]
noncomputable def data0_6 : Block := childBatch 16 0 485 3777 [Edge16S078.data20_71, Edge16S078.data20_72]
noncomputable def data0_7 : Block := childBatch 16 0 279 3778 [Edge16S078.data20_72, Edge16S078.data20_73]
noncomputable def data0_8 : Block := childBatch 16 0 88 3777 [Edge16S078.data20_73]
noncomputable def data0_9 : Block := childBatch 16 0 3865 3778 [Edge16S078.data20_73, Edge16S078.data20_74, Edge16S078.data20_75]
noncomputable def data0_10 : Block := childBatch 16 0 130 3777 [Edge16S078.data20_75, Edge16S078.data20_76]
noncomputable def data0_11 : Block := childBatch 16 0 140 3778 [Edge16S078.data20_76]
noncomputable def data0_12 : Block := childBatch 16 0 3918 3778 [Edge16S078.data20_76, Edge16S078.data20_77]

noncomputable def data1_0 : Block := childBatch 16 0 0 3961 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 228 3961 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 565 3962 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1097 3961 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1599 3962 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2023 3961 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2293 3961 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2485 3962 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 2681 3961 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 2918 3962 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3283 3961 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 3595 3962 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3907 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3907 3908 [data1_0, data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 132 3907 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 73 3908 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 178 3907 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 371 3908 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 364 3908 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 236 3907 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 172 3908 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 170 3907 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 248 3908 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 124 3908 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3918 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 180 3918 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 333 3918 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 367 3918 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 538 3918 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 765 3918 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 731 3918 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 633 3918 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 575 3918 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 434 3918 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 411 3918 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 186 3918 [data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3769 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 116 3769 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 118 3769 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 83 3770 [data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 3853 3769 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 3744 3769 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 3380 3770 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 2869 3769 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 2565 3769 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 16 0 2063 3770 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 16 0 1711 3769 [data3_9, data3_10]
noncomputable def data4_11 : Block := childBatch 16 0 1373 3769 [data3_10, data3_11]
noncomputable def data4_12 : Block := childBatch 16 0 602 3770 [data3_11]

noncomputable def data5_0 : Block := childBatch 16 0 0 3983 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 986 3984 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 2058 3984 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 2953 3983 [data4_3, data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 436 3984 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 1151 3984 [data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 16 0 1781 3984 [data4_7, data4_8]
noncomputable def data5_7 : Block := childBatch 16 0 2338 3983 [data4_8, data4_9]
noncomputable def data5_8 : Block := childBatch 16 0 2876 3984 [data4_9, data4_10]
noncomputable def data5_9 : Block := childBatch 16 0 3351 3984 [data4_10, data4_11]
noncomputable def data5_10 : Block := childBatch 16 0 3682 3984 [data4_11, data4_12]

noncomputable def data6_0 : Block := childBatch 16 0 0 3768 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 978 3769 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1930 3769 [data5_2, data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 9 3769 [data5_4, data5_5]
noncomputable def data6_4 : Block := childBatch 16 0 874 3768 [data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 16 0 1626 3769 [data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 2336 3769 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 2922 3769 [data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 3229 3769 [data5_9, data5_10]

noncomputable def data7_0 : Block := childBatch 16 0 0 3775 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1886 3776 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 1630 3776 [data6_3, data6_4, data6_5]
noncomputable def data7_3 : Block := childBatch 16 0 1034 3776 [data6_5, data6_6, data6_7]
noncomputable def data7_4 : Block := childBatch 16 0 630 3776 [data6_7, data6_8]

noncomputable def data8_0 : Block := childBatch 16 0 0 3528 [data7_0, data7_1, data7_2, data7_3]
noncomputable def data8_1 : Block := childBatch 16 0 31 3529 [data7_3, data7_4]

noncomputable def data9_0 : Block := childBatch 16 0 0 3988 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 1544 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 343 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 45 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 3 [data12_0]

