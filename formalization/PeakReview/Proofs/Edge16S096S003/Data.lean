module

public import PeakReview.Proofs.Edge16S096.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1913 4003 [Edge16S096.data23_33, Edge16S096.data23_34]
noncomputable def data0_1 : Block := childBatch 16 0 1060 4003 [Edge16S096.data23_34]
noncomputable def data0_2 : Block := childBatch 16 0 5063 4004 [Edge16S096.data23_34, Edge16S096.data23_35]
noncomputable def data0_3 : Block := childBatch 16 0 4001 4003 [Edge16S096.data23_35, Edge16S096.data23_36]
noncomputable def data0_4 : Block := childBatch 16 0 3089 4003 [Edge16S096.data23_36, Edge16S096.data23_37]
noncomputable def data0_5 : Block := childBatch 16 0 2064 4004 [Edge16S096.data23_37, Edge16S096.data23_38]
noncomputable def data0_6 : Block := childBatch 16 0 959 4003 [Edge16S096.data23_38, Edge16S096.data23_39]
noncomputable def data0_7 : Block := childBatch 16 0 15 4003 [Edge16S096.data23_39]
noncomputable def data0_8 : Block := childBatch 16 0 4018 4004 [Edge16S096.data23_39, Edge16S096.data23_40]
noncomputable def data0_9 : Block := childBatch 16 0 3008 4003 [Edge16S096.data23_40, Edge16S096.data23_41]
noncomputable def data0_10 : Block := childBatch 16 0 1939 4004 [Edge16S096.data23_41, Edge16S096.data23_42]

noncomputable def data1_0 : Block := childBatch 16 0 0 3800 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3800 3801 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 2671 3801 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 1642 3801 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 565 3801 [data0_3]
noncomputable def data1_5 : Block := childBatch 16 0 4366 3801 [data0_3, data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 3371 3801 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 2361 3801 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 1296 3801 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 349 3801 [data0_7]
noncomputable def data1_10 : Block := childBatch 16 0 4150 3801 [data0_7, data0_8]
noncomputable def data1_11 : Block := childBatch 16 0 3213 3801 [data0_8, data0_9]
noncomputable def data1_12 : Block := childBatch 16 0 2109 3801 [data0_9, data0_10]
noncomputable def data1_13 : Block := childBatch 16 0 1042 3801 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3925 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3925 3925 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3308 3925 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2685 3925 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2277 3925 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 1839 3926 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1550 3925 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1124 3925 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 562 3925 [data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 4487 3925 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 3900 3926 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 3251 3925 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 2540 3925 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 1960 3925 [data1_11, data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 1277 3925 [data1_12, data1_13]
noncomputable def data2_15 : Block := childBatch 16 0 592 3926 [data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3887 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3887 3888 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3431 3888 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3028 3887 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2620 3888 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2284 3888 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2171 3887 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2180 3888 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 2314 3888 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 2235 3888 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 2083 3887 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1607 3888 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 1382 3888 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 1256 3887 [data2_12, data2_13]
noncomputable def data3_14 : Block := childBatch 16 0 876 3888 [data2_13, data2_14]
noncomputable def data3_15 : Block := childBatch 16 0 665 3888 [data2_14, data2_15]
noncomputable def data3_16 : Block := childBatch 16 0 359 3888 [data2_15]

noncomputable def data4_0 : Block := childBatch 16 0 0 4024 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 269 4025 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 573 4024 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1015 4025 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1373 4024 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 1667 4025 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 2198 4024 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 2835 4025 [data3_7, data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 182 4024 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 758 4025 [data3_10, data3_11]
noncomputable def data4_10 : Block := childBatch 16 0 1210 4024 [data3_11, data3_12]
noncomputable def data4_11 : Block := childBatch 16 0 1846 4025 [data3_12, data3_13]
noncomputable def data4_12 : Block := childBatch 16 0 2307 4024 [data3_13, data3_14]
noncomputable def data4_13 : Block := childBatch 16 0 2805 4025 [data3_14, data3_15]
noncomputable def data4_14 : Block := childBatch 16 0 3373 4025 [data3_15, data3_16]

noncomputable def data5_0 : Block := childBatch 16 0 0 3760 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 556 3761 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 845 3761 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 991 3761 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 1285 3760 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 1689 3761 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 2135 3761 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 2791 3761 [data4_7, data4_8, data4_9]
noncomputable def data5_8 : Block := childBatch 16 0 604 3760 [data4_9, data4_10]
noncomputable def data5_9 : Block := childBatch 16 0 1286 3761 [data4_10, data4_11]
noncomputable def data5_10 : Block := childBatch 16 0 1958 3761 [data4_11, data4_12]
noncomputable def data5_11 : Block := childBatch 16 0 2607 3761 [data4_12, data4_13]
noncomputable def data5_12 : Block := childBatch 16 0 3120 3761 [data4_13, data4_14]

noncomputable def data6_0 : Block := childBatch 16 0 0 3696 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1583 3697 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 427 3697 [data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 1649 3697 [data5_4, data5_5, data5_6]
noncomputable def data6_4 : Block := childBatch 16 0 407 3696 [data5_6, data5_7]
noncomputable def data6_5 : Block := childBatch 16 0 1807 3697 [data5_7, data5_8, data5_9]
noncomputable def data6_6 : Block := childBatch 16 0 1424 3697 [data5_9, data5_10, data5_11]
noncomputable def data6_7 : Block := childBatch 16 0 910 3697 [data5_11, data5_12]

noncomputable def data7_0 : Block := childBatch 16 0 0 3973 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 785 3974 [data6_2, data6_3, data6_4]
noncomputable def data7_2 : Block := childBatch 16 0 1283 3974 [data6_4, data6_5, data6_6, data6_7]

noncomputable def data8_0 : Block := childBatch 16 0 0 2196 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 680 2197 [data7_1, data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 970 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 77 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 4 [data10_0]

