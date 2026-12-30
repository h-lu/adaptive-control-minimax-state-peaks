module

public import PeakReview.Proofs.Edge16S078.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2274 3777 [Edge16S078.data20_90, Edge16S078.data20_91]
noncomputable def data0_1 : Block := childBatch 16 0 1945 3778 [Edge16S078.data20_91, Edge16S078.data20_92]
noncomputable def data0_2 : Block := childBatch 16 0 1457 3777 [Edge16S078.data20_92, Edge16S078.data20_93]
noncomputable def data0_3 : Block := childBatch 16 0 1210 3778 [Edge16S078.data20_93, Edge16S078.data20_94]
noncomputable def data0_4 : Block := childBatch 16 0 1037 3777 [Edge16S078.data20_94, Edge16S078.data20_95]
noncomputable def data0_5 : Block := childBatch 16 0 658 3778 [Edge16S078.data20_95, Edge16S078.data20_96]
noncomputable def data0_6 : Block := childBatch 16 0 437 3777 [Edge16S078.data20_96, Edge16S078.data20_97]
noncomputable def data0_7 : Block := childBatch 16 0 329 3778 [Edge16S078.data20_97, Edge16S078.data20_98]
noncomputable def data0_8 : Block := childBatch 16 0 323 3777 [Edge16S078.data20_98, Edge16S078.data20_99]
noncomputable def data0_9 : Block := childBatch 16 0 154 3778 [Edge16S078.data20_99]
noncomputable def data0_10 : Block := childBatch 16 0 3932 3777 [Edge16S078.data20_99, Edge16S078.data20_100]
noncomputable def data0_11 : Block := childBatch 16 0 3774 3778 [Edge16S078.data20_100, Edge16S078.data20_101]
noncomputable def data0_12 : Block := childBatch 16 0 3626 3778 [Edge16S078.data20_101, Edge16S078.data20_102]

noncomputable def data1_0 : Block := childBatch 16 0 0 4021 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 253 4022 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 608 4022 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 980 4022 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1475 4022 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1964 4022 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2385 4021 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2706 4022 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 3008 4022 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3127 4022 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3262 4022 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 3470 4022 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3771 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3771 3772 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3319 3772 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2926 3772 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2555 3772 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2256 3772 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2046 3771 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1848 3772 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1597 3772 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1299 3772 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 895 3772 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 539 3772 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 353 3772 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3906 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3906 3906 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3716 3906 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3543 3906 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3452 3906 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 3468 3906 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3491 3906 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 3538 3906 [data2_6, data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 114 3906 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 199 3906 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 357 3906 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 379 3906 [data2_11, data2_12]
noncomputable def data3_12 : Block := childBatch 16 0 290 3906 [data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3935 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3935 3935 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3280 3936 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 2724 3935 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 2151 3935 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 1588 3936 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 1041 3935 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 471 3935 [data3_6]
noncomputable def data4_8 : Block := childBatch 16 0 4406 3936 [data3_6, data3_7]
noncomputable def data4_9 : Block := childBatch 16 0 3775 3935 [data3_7, data3_8]
noncomputable def data4_10 : Block := childBatch 16 0 3258 3935 [data3_8, data3_9]
noncomputable def data4_11 : Block := childBatch 16 0 2742 3936 [data3_9, data3_10]
noncomputable def data4_12 : Block := childBatch 16 0 2342 3935 [data3_10, data3_11]
noncomputable def data4_13 : Block := childBatch 16 0 1675 3935 [data3_11, data3_12]
noncomputable def data4_14 : Block := childBatch 16 0 884 3936 [data3_12]

noncomputable def data5_0 : Block := childBatch 16 0 0 3998 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 3998 3998 [data4_0, data4_1]
noncomputable def data5_2 : Block := childBatch 16 0 3769 3998 [data4_1, data4_2]
noncomputable def data5_3 : Block := childBatch 16 0 3626 3998 [data4_2, data4_3]
noncomputable def data5_4 : Block := childBatch 16 0 3369 3998 [data4_3, data4_4]
noncomputable def data5_5 : Block := childBatch 16 0 3296 3999 [data4_4, data4_5]
noncomputable def data5_6 : Block := childBatch 16 0 3139 3998 [data4_5, data4_6]
noncomputable def data5_7 : Block := childBatch 16 0 2958 3998 [data4_6, data4_7]
noncomputable def data5_8 : Block := childBatch 16 0 2609 3998 [data4_7, data4_8]
noncomputable def data5_9 : Block := childBatch 16 0 2249 3998 [data4_8, data4_9]
noncomputable def data5_10 : Block := childBatch 16 0 2074 3999 [data4_9, data4_10]
noncomputable def data5_11 : Block := childBatch 16 0 1952 3998 [data4_10, data4_11]
noncomputable def data5_12 : Block := childBatch 16 0 1833 3998 [data4_11, data4_12]
noncomputable def data5_13 : Block := childBatch 16 0 1598 3998 [data4_12, data4_13]
noncomputable def data5_14 : Block := childBatch 16 0 1148 3998 [data4_13, data4_14]
noncomputable def data5_15 : Block := childBatch 16 0 670 3999 [data4_14]

noncomputable def data6_0 : Block := childBatch 16 0 0 3856 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 700 3856 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1293 3857 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 1814 3856 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 2240 3856 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 16 0 2428 3857 [data5_5, data5_6]
noncomputable def data6_6 : Block := childBatch 16 0 2548 3856 [data5_6, data5_7]
noncomputable def data6_7 : Block := childBatch 16 0 2646 3856 [data5_7, data5_8]
noncomputable def data6_8 : Block := childBatch 16 0 2826 3857 [data5_8, data5_9]
noncomputable def data6_9 : Block := childBatch 16 0 2991 3856 [data5_9, data5_10]
noncomputable def data6_10 : Block := childBatch 16 0 3280 3856 [data5_10, data5_11, data5_12]
noncomputable def data6_11 : Block := childBatch 16 0 19 3857 [data5_12, data5_13]
noncomputable def data6_12 : Block := childBatch 16 0 152 3856 [data5_13, data5_14]
noncomputable def data6_13 : Block := childBatch 16 0 306 3856 [data5_14, data5_15]
noncomputable def data6_14 : Block := childBatch 16 0 245 3857 [data5_15]

noncomputable def data7_0 : Block := childBatch 16 0 0 3945 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1217 3945 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 140 3946 [data6_3, data6_4]
noncomputable def data7_3 : Block := childBatch 16 0 1461 3945 [data6_4, data6_5]
noncomputable def data7_4 : Block := childBatch 16 0 2737 3946 [data6_5, data6_6, data6_7]
noncomputable def data7_5 : Block := childBatch 16 0 1407 3945 [data6_7, data6_8, data6_9]
noncomputable def data7_6 : Block := childBatch 16 0 347 3945 [data6_9, data6_10]
noncomputable def data7_7 : Block := childBatch 16 0 1586 3946 [data6_10, data6_11, data6_12]
noncomputable def data7_8 : Block := childBatch 16 0 289 3945 [data6_12, data6_13]
noncomputable def data7_9 : Block := childBatch 16 0 1685 3946 [data6_13, data6_14]

noncomputable def data8_0 : Block := childBatch 16 0 0 3874 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1439 3874 [data7_1, data7_2, data7_3]
noncomputable def data8_2 : Block := childBatch 16 0 1045 3875 [data7_3, data7_4, data7_5]
noncomputable def data8_3 : Block := childBatch 16 0 1167 3874 [data7_5, data7_6, data7_7]
noncomputable def data8_4 : Block := childBatch 16 0 1671 3875 [data7_7, data7_8, data7_9]

noncomputable def data9_0 : Block := childBatch 16 0 0 3550 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 184 3550 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 798 3550 [data8_2, data8_3]
noncomputable def data9_3 : Block := childBatch 16 0 1404 3550 [data8_3, data8_4]

noncomputable def data10_0 : Block := childBatch 16 0 0 2829 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 314 2829 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 1050 2830 [data9_2, data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3975 [data10_0, data10_1, data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 1180 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 933 [data12_0]

noncomputable def data14_0 : Block := childBatch 16 0 0 440 [data13_0]

noncomputable def data15_0 : Block := childBatch 16 0 0 58 [data14_0]

