module

public import PeakReview.Proofs.Edge16S096.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4147 4003 [Edge16S096.data23_50, Edge16S096.data23_51]
noncomputable def data0_1 : Block := childBatch 16 0 2999 4003 [Edge16S096.data23_51, Edge16S096.data23_52]
noncomputable def data0_2 : Block := childBatch 16 0 1610 4004 [Edge16S096.data23_52, Edge16S096.data23_53]
noncomputable def data0_3 : Block := childBatch 16 0 376 4003 [Edge16S096.data23_53]
noncomputable def data0_4 : Block := childBatch 16 0 4379 4004 [Edge16S096.data23_53, Edge16S096.data23_54]
noncomputable def data0_5 : Block := childBatch 16 0 2968 4003 [Edge16S096.data23_54, Edge16S096.data23_55]
noncomputable def data0_6 : Block := childBatch 16 0 1330 4004 [Edge16S096.data23_55]
noncomputable def data0_7 : Block := childBatch 16 0 5334 4003 [Edge16S096.data23_55, Edge16S096.data23_56]
noncomputable def data0_8 : Block := childBatch 16 0 3890 4004 [Edge16S096.data23_56, Edge16S096.data23_57]
noncomputable def data0_9 : Block := childBatch 16 0 2590 4003 [Edge16S096.data23_57, Edge16S096.data23_58]
noncomputable def data0_10 : Block := childBatch 16 0 1294 4004 [Edge16S096.data23_58]

noncomputable def data1_0 : Block := childBatch 16 0 0 3998 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3998 3999 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 2655 3999 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 1248 3999 [data0_2]
noncomputable def data1_4 : Block := childBatch 16 0 5247 3999 [data0_2, data0_3]
noncomputable def data1_5 : Block := childBatch 16 0 3909 3999 [data0_3, data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 2496 3999 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 1186 3998 [data0_5]
noncomputable def data1_8 : Block := childBatch 16 0 5184 3999 [data0_5, data0_6]
noncomputable def data1_9 : Block := childBatch 16 0 3622 3999 [data0_6, data0_7]
noncomputable def data1_10 : Block := childBatch 16 0 2144 3999 [data0_7, data0_8]
noncomputable def data1_11 : Block := childBatch 16 0 700 3999 [data0_8]
noncomputable def data1_12 : Block := childBatch 16 0 4699 3999 [data0_8, data0_9]
noncomputable def data1_13 : Block := childBatch 16 0 3179 3999 [data0_9, data0_10]
noncomputable def data1_14 : Block := childBatch 16 0 1582 3999 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 4019 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 4019 4020 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 2960 4020 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 1966 4020 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 1034 4019 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 136 4020 [data1_4]
noncomputable def data2_6 : Block := childBatch 16 0 4156 4020 [data1_4, data1_5]
noncomputable def data2_7 : Block := childBatch 16 0 3017 4020 [data1_5, data1_6]
noncomputable def data2_8 : Block := childBatch 16 0 1962 4020 [data1_6, data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 833 4019 [data1_7]
noncomputable def data2_10 : Block := childBatch 16 0 4852 4020 [data1_7, data1_8]
noncomputable def data2_11 : Block := childBatch 16 0 3820 4020 [data1_8, data1_9]
noncomputable def data2_12 : Block := childBatch 16 0 2588 4020 [data1_9, data1_10]
noncomputable def data2_13 : Block := childBatch 16 0 1525 4020 [data1_10, data1_11]
noncomputable def data2_14 : Block := childBatch 16 0 553 4019 [data1_11]
noncomputable def data2_15 : Block := childBatch 16 0 4572 4020 [data1_11, data1_12]
noncomputable def data2_16 : Block := childBatch 16 0 3430 4020 [data1_12, data1_13]
noncomputable def data2_17 : Block := childBatch 16 0 2301 4020 [data1_13, data1_14]
noncomputable def data2_18 : Block := childBatch 16 0 1054 4020 [data1_14]

noncomputable def data3_0 : Block := childBatch 16 0 0 4001 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 4001 4001 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3701 4001 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3361 4001 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3098 4001 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2808 4002 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2556 4001 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2044 4001 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 1585 4001 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1089 4001 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 661 4002 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 368 4001 [data2_10]
noncomputable def data3_12 : Block := childBatch 16 0 4369 4001 [data2_10, data2_11]
noncomputable def data3_13 : Block := childBatch 16 0 3977 4001 [data2_11, data2_12]
noncomputable def data3_14 : Block := childBatch 16 0 3546 4001 [data2_12, data2_13]
noncomputable def data3_15 : Block := childBatch 16 0 3163 4002 [data2_13, data2_14]
noncomputable def data3_16 : Block := childBatch 16 0 2694 4001 [data2_14, data2_15]
noncomputable def data3_17 : Block := childBatch 16 0 2312 4001 [data2_15, data2_16]
noncomputable def data3_18 : Block := childBatch 16 0 1833 4001 [data2_16, data2_17]
noncomputable def data3_19 : Block := childBatch 16 0 1242 4001 [data2_17, data2_18]
noncomputable def data3_20 : Block := childBatch 16 0 645 4002 [data2_18]

noncomputable def data4_0 : Block := childBatch 16 0 0 3999 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 867 3999 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1793 4000 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2712 3999 [data3_3, data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 92 4000 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 726 3999 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 1439 4000 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 2107 3999 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 2768 4000 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 3383 3999 [data3_10, data3_11, data3_12]
noncomputable def data4_10 : Block := childBatch 16 0 668 4000 [data3_12, data3_13]
noncomputable def data4_11 : Block := childBatch 16 0 1579 3999 [data3_13, data3_14]
noncomputable def data4_12 : Block := childBatch 16 0 2417 4000 [data3_14, data3_15, data3_16]
noncomputable def data4_13 : Block := childBatch 16 0 52 3999 [data3_16, data3_17]
noncomputable def data4_14 : Block := childBatch 16 0 966 4000 [data3_17, data3_18]
noncomputable def data4_15 : Block := childBatch 16 0 1788 3999 [data3_18, data3_19]
noncomputable def data4_16 : Block := childBatch 16 0 2535 4000 [data3_19, data3_20]

noncomputable def data5_0 : Block := childBatch 16 0 0 3910 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1137 3911 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 2207 3911 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 269 3911 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 1246 3911 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 2069 3911 [data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 16 0 2940 3910 [data4_7, data4_8, data4_9]
noncomputable def data5_7 : Block := childBatch 16 0 1021 3911 [data4_9, data4_10]
noncomputable def data5_8 : Block := childBatch 16 0 1932 3911 [data4_10, data4_11, data4_12]
noncomputable def data5_9 : Block := childBatch 16 0 535 3911 [data4_12, data4_13]
noncomputable def data5_10 : Block := childBatch 16 0 1941 3911 [data4_13, data4_14, data4_15]
noncomputable def data5_11 : Block := childBatch 16 0 520 3911 [data4_15, data4_16]

noncomputable def data6_0 : Block := childBatch 16 0 0 3892 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 219 3892 [data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 1961 3892 [data5_3, data5_4, data5_5]
noncomputable def data6_3 : Block := childBatch 16 0 1812 3892 [data5_5, data5_6, data5_7]
noncomputable def data6_4 : Block := childBatch 16 0 1367 3892 [data5_7, data5_8, data5_9]
noncomputable def data6_5 : Block := childBatch 16 0 1273 3893 [data5_9, data5_10, data5_11]

noncomputable def data7_0 : Block := childBatch 16 0 0 3058 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 237 3058 [data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 1610 3058 [data6_3, data6_4, data6_5]

noncomputable def data8_0 : Block := childBatch 16 0 0 2406 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 875 2407 [data7_1, data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 1460 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 80 [data9_0]

