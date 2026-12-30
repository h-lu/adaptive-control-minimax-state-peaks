module

public import PeakReview.Proofs.Edge16S089.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3167 3847 [Edge16S089.data22_34, Edge16S089.data22_35]
noncomputable def data0_1 : Block := childBatch 16 0 3214 3847 [Edge16S089.data22_35, Edge16S089.data22_36]
noncomputable def data0_2 : Block := childBatch 16 0 3374 3847 [Edge16S089.data22_36, Edge16S089.data22_37]
noncomputable def data0_3 : Block := childBatch 16 0 3518 3847 [Edge16S089.data22_37, Edge16S089.data22_38, Edge16S089.data22_39]
noncomputable def data0_4 : Block := childBatch 16 0 332 3847 [Edge16S089.data22_39, Edge16S089.data22_40]
noncomputable def data0_5 : Block := childBatch 16 0 502 3847 [Edge16S089.data22_40, Edge16S089.data22_41]
noncomputable def data0_6 : Block := childBatch 16 0 444 3847 [Edge16S089.data22_41, Edge16S089.data22_42]
noncomputable def data0_7 : Block := childBatch 16 0 417 3847 [Edge16S089.data22_42, Edge16S089.data22_43]
noncomputable def data0_8 : Block := childBatch 16 0 237 3847 [Edge16S089.data22_43, Edge16S089.data22_44]
noncomputable def data0_9 : Block := childBatch 16 0 312 3847 [Edge16S089.data22_44, Edge16S089.data22_45]
noncomputable def data0_10 : Block := childBatch 16 0 328 3848 [Edge16S089.data22_45, Edge16S089.data22_46]

noncomputable def data1_0 : Block := childBatch 16 0 0 3767 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3767 3767 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3302 3767 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2859 3767 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2601 3767 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2240 3767 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 1877 3767 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1505 3767 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1332 3767 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 942 3767 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 492 3767 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 205 3768 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3798 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3798 3798 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3243 3799 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2896 3798 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2566 3799 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2088 3798 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1586 3799 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1008 3798 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 460 3798 [data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 4258 3799 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 3502 3798 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 2696 3799 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 1743 3798 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 857 3799 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3889 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 415 3890 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 887 3889 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1198 3890 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1360 3889 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 1463 3890 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 1417 3890 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 1368 3889 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 1408 3890 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 1470 3889 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 1315 3890 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 1016 3889 [data2_11, data2_12]
noncomputable def data3_12 : Block := childBatch 16 0 671 3890 [data2_12, data2_13]
noncomputable def data3_13 : Block := childBatch 16 0 356 3890 [data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3957 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 913 3958 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 2067 3958 [data3_2, data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 350 3958 [data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 1253 3958 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 2024 3958 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 2891 3958 [data3_7, data3_8, data3_9]
noncomputable def data4_7 : Block := childBatch 16 0 768 3958 [data3_9, data3_10]
noncomputable def data4_8 : Block := childBatch 16 0 1685 3958 [data3_10, data3_11]
noncomputable def data4_9 : Block := childBatch 16 0 2451 3958 [data3_11, data3_12]
noncomputable def data4_10 : Block := childBatch 16 0 3130 3958 [data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3393 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1587 3393 [data4_1, data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 87 3393 [data4_4, data4_5, data4_6]
noncomputable def data5_3 : Block := childBatch 16 0 361 3393 [data4_6, data4_7]
noncomputable def data5_4 : Block := childBatch 16 0 1969 3393 [data4_7, data4_8, data4_9]
noncomputable def data5_5 : Block := childBatch 16 0 1115 3394 [data4_9, data4_10]

noncomputable def data6_0 : Block := childBatch 16 0 0 3934 [data5_0, data5_1, data5_2, data5_3]
noncomputable def data6_1 : Block := childBatch 16 0 944 3935 [data5_3, data5_4, data5_5]

noncomputable def data7_0 : Block := childBatch 16 0 0 3938 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 2086 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 710 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 48 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 4 [data10_0]

