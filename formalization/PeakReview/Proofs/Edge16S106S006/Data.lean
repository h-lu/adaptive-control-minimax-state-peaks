module

public import PeakReview.Proofs.Edge16S106.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 5113 3829 [Edge16S106.data25_64, Edge16S106.data25_65]
noncomputable def data0_1 : Block := childBatch 16 0 3690 3829 [Edge16S106.data25_65, Edge16S106.data25_66]
noncomputable def data0_2 : Block := childBatch 16 0 2104 3829 [Edge16S106.data25_66, Edge16S106.data25_67]
noncomputable def data0_3 : Block := childBatch 16 0 546 3830 [Edge16S106.data25_67]
noncomputable def data0_4 : Block := childBatch 16 0 4376 3829 [Edge16S106.data25_67, Edge16S106.data25_68]
noncomputable def data0_5 : Block := childBatch 16 0 2849 3829 [Edge16S106.data25_68, Edge16S106.data25_69]
noncomputable def data0_6 : Block := childBatch 16 0 1168 3830 [Edge16S106.data25_69]
noncomputable def data0_7 : Block := childBatch 16 0 4998 3829 [Edge16S106.data25_69, Edge16S106.data25_70]
noncomputable def data0_8 : Block := childBatch 16 0 3409 3829 [Edge16S106.data25_70, Edge16S106.data25_71]
noncomputable def data0_9 : Block := childBatch 16 0 1683 3830 [Edge16S106.data25_71]
noncomputable def data0_10 : Block := childBatch 16 0 5513 3829 [Edge16S106.data25_71, Edge16S106.data25_72]
noncomputable def data0_11 : Block := childBatch 16 0 3642 3829 [Edge16S106.data25_72, Edge16S106.data25_73]
noncomputable def data0_12 : Block := childBatch 16 0 1930 3830 [Edge16S106.data25_73, Edge16S106.data25_74]

noncomputable def data1_0 : Block := childBatch 16 0 0 4028 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 4028 4029 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3578 4028 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3102 4029 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2559 4028 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 1986 4029 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 1217 4028 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 538 4029 [data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 4567 4028 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 3913 4029 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 3139 4028 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 2447 4029 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 1845 4028 [data0_10, data0_11]
noncomputable def data1_13 : Block := childBatch 16 0 1055 4029 [data0_11, data0_12]
noncomputable def data1_14 : Block := childBatch 16 0 384 4029 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 4017 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 4017 4017 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3708 4017 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3369 4017 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2943 4017 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2578 4018 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2249 4017 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1929 4017 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1688 4017 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1421 4017 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1133 4018 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 939 4017 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 663 4017 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 408 4017 [data1_12, data1_13]
noncomputable def data2_14 : Block := childBatch 16 0 157 4017 [data1_13]
noncomputable def data2_15 : Block := childBatch 16 0 4174 4018 [data1_13, data1_14]

noncomputable def data3_0 : Block := childBatch 16 0 0 3754 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 536 3755 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 982 3755 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1295 3755 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1769 3755 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 2305 3755 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 2678 3755 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 3056 3755 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 3412 3755 [data2_8, data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 326 3755 [data2_10, data2_11]
noncomputable def data3_10 : Block := childBatch 16 0 690 3755 [data2_11, data2_12]
noncomputable def data3_11 : Block := childBatch 16 0 1194 3755 [data2_12, data2_13]
noncomputable def data3_12 : Block := childBatch 16 0 1715 3755 [data2_13, data2_14]
noncomputable def data3_13 : Block := childBatch 16 0 2311 3755 [data2_14, data2_15]

noncomputable def data4_0 : Block := childBatch 16 0 0 3734 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1440 3735 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 214 3735 [data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 1370 3734 [data3_4, data3_5, data3_6]
noncomputable def data4_4 : Block := childBatch 16 0 64 3735 [data3_6, data3_7]
noncomputable def data4_5 : Block := childBatch 16 0 1341 3735 [data3_7, data3_8, data3_9]
noncomputable def data4_6 : Block := childBatch 16 0 390 3734 [data3_9, data3_10]
noncomputable def data4_7 : Block := childBatch 16 0 1777 3735 [data3_10, data3_11, data3_12]
noncomputable def data4_8 : Block := childBatch 16 0 920 3735 [data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3720 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1660 3721 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 1192 3720 [data4_3, data4_4, data4_5]
noncomputable def data5_3 : Block := childBatch 16 0 805 3721 [data4_5, data4_6, data4_7]
noncomputable def data5_4 : Block := childBatch 16 0 516 3721 [data4_7, data4_8]

noncomputable def data6_0 : Block := childBatch 16 0 0 3786 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 751 3786 [data5_2, data5_3, data5_4]

noncomputable def data7_0 : Block := childBatch 16 0 0 2419 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 939 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 139 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 2 [data9_0]

