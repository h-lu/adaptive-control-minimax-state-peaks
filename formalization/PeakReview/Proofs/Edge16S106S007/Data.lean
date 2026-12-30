module

public import PeakReview.Proofs.Edge16S106.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 204 3829 [Edge16S106.data25_74]
noncomputable def data0_1 : Block := childBatch 16 0 4033 3829 [Edge16S106.data25_74, Edge16S106.data25_75]
noncomputable def data0_2 : Block := childBatch 16 0 2395 3830 [Edge16S106.data25_75, Edge16S106.data25_76]
noncomputable def data0_3 : Block := childBatch 16 0 738 3829 [Edge16S106.data25_76]
noncomputable def data0_4 : Block := childBatch 16 0 4567 3829 [Edge16S106.data25_76, Edge16S106.data25_77]
noncomputable def data0_5 : Block := childBatch 16 0 2912 3830 [Edge16S106.data25_77, Edge16S106.data25_78]
noncomputable def data0_6 : Block := childBatch 16 0 1130 3829 [Edge16S106.data25_78]
noncomputable def data0_7 : Block := childBatch 16 0 4959 3830 [Edge16S106.data25_78, Edge16S106.data25_79]
noncomputable def data0_8 : Block := childBatch 16 0 3257 3829 [Edge16S106.data25_79, Edge16S106.data25_80]
noncomputable def data0_9 : Block := childBatch 16 0 1657 3829 [Edge16S106.data25_80]
noncomputable def data0_10 : Block := childBatch 16 0 5486 3830 [Edge16S106.data25_80, Edge16S106.data25_81]
noncomputable def data0_11 : Block := childBatch 16 0 3703 3829 [Edge16S106.data25_81, Edge16S106.data25_82]
noncomputable def data0_12 : Block := childBatch 16 0 1895 3830 [Edge16S106.data25_82]

noncomputable def data1_0 : Block := childBatch 16 0 0 3969 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3969 3970 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3221 3969 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2512 3970 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1724 3969 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 926 3970 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 169 3969 [data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 4138 3970 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 3290 3970 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 2291 3969 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 1300 3970 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 351 3969 [data0_9]
noncomputable def data1_12 : Block := childBatch 16 0 4320 3970 [data0_9, data0_10]
noncomputable def data1_13 : Block := childBatch 16 0 3247 3969 [data0_10, data0_11]
noncomputable def data1_14 : Block := childBatch 16 0 2136 3970 [data0_11, data0_12]
noncomputable def data1_15 : Block := childBatch 16 0 1080 3970 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3890 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3890 3890 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3669 3890 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3446 3890 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3179 3890 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2786 3891 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2363 3890 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1890 3890 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1476 3890 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 868 3890 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 371 3890 [data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 4261 3891 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 3862 3890 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 3443 3890 [data1_11, data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 2915 3890 [data1_12, data1_13]
noncomputable def data2_15 : Block := childBatch 16 0 2287 3890 [data1_13, data1_14]
noncomputable def data2_16 : Block := childBatch 16 0 1616 3890 [data1_14, data1_15]
noncomputable def data2_17 : Block := childBatch 16 0 841 3891 [data1_15]

noncomputable def data3_0 : Block := childBatch 16 0 0 3994 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1129 3995 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2223 3995 [data2_2, data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 101 3995 [data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 821 3995 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 1509 3995 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 2154 3995 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 2860 3994 [data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 3482 3995 [data2_9, data2_10, data2_11]
noncomputable def data3_9 : Block := childBatch 16 0 512 3995 [data2_11, data2_12]
noncomputable def data3_10 : Block := childBatch 16 0 1056 3995 [data2_12, data2_13]
noncomputable def data3_11 : Block := childBatch 16 0 1632 3995 [data2_13, data2_14]
noncomputable def data3_12 : Block := childBatch 16 0 2214 3995 [data2_14, data2_15]
noncomputable def data3_13 : Block := childBatch 16 0 2720 3995 [data2_15, data2_16]
noncomputable def data3_14 : Block := childBatch 16 0 3185 3995 [data2_16, data2_17]

noncomputable def data4_0 : Block := childBatch 16 0 0 3756 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1242 3757 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 60 3756 [data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 1413 3757 [data3_4, data3_5, data3_6]
noncomputable def data4_4 : Block := childBatch 16 0 34 3757 [data3_6, data3_7]
noncomputable def data4_5 : Block := childBatch 16 0 1180 3756 [data3_7, data3_8]
noncomputable def data4_6 : Block := childBatch 16 0 2302 3757 [data3_8, data3_9, data3_10]
noncomputable def data4_7 : Block := childBatch 16 0 649 3756 [data3_10, data3_11]
noncomputable def data4_8 : Block := childBatch 16 0 1855 3757 [data3_11, data3_12, data3_13]
noncomputable def data4_9 : Block := childBatch 16 0 859 3757 [data3_13, data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 4019 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 2031 4019 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 1670 4020 [data4_3, data4_4, data4_5]
noncomputable def data5_3 : Block := childBatch 16 0 1495 4019 [data4_5, data4_6, data4_7]
noncomputable def data5_4 : Block := childBatch 16 0 1425 4020 [data4_7, data4_8, data4_9]

noncomputable def data6_0 : Block := childBatch 16 0 0 2778 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1106 2778 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 570 2778 [data5_3, data5_4]

noncomputable def data7_0 : Block := childBatch 16 0 0 3184 [data6_0, data6_1, data6_2]

noncomputable def data8_0 : Block := childBatch 16 0 0 1390 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 168 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 1 [data9_0]

