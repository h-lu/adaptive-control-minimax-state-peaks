module

public import PeakReview.Proofs.Edge16S096.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2857 4003 [Edge16S096.data23_13, Edge16S096.data23_14]
noncomputable def data0_1 : Block := childBatch 16 0 3301 4003 [Edge16S096.data23_14, Edge16S096.data23_15]
noncomputable def data0_2 : Block := childBatch 16 0 3433 4004 [Edge16S096.data23_15, Edge16S096.data23_16]
noncomputable def data0_3 : Block := childBatch 16 0 3435 4003 [Edge16S096.data23_16, Edge16S096.data23_17]
noncomputable def data0_4 : Block := childBatch 16 0 3333 4003 [Edge16S096.data23_17, Edge16S096.data23_18]
noncomputable def data0_5 : Block := childBatch 16 0 3169 4004 [Edge16S096.data23_18, Edge16S096.data23_19]
noncomputable def data0_6 : Block := childBatch 16 0 2899 4003 [Edge16S096.data23_19, Edge16S096.data23_20]
noncomputable def data0_7 : Block := childBatch 16 0 2668 4003 [Edge16S096.data23_20, Edge16S096.data23_21]
noncomputable def data0_8 : Block := childBatch 16 0 2332 4004 [Edge16S096.data23_21, Edge16S096.data23_22]
noncomputable def data0_9 : Block := childBatch 16 0 1745 4003 [Edge16S096.data23_22, Edge16S096.data23_23]
noncomputable def data0_10 : Block := childBatch 16 0 971 4004 [Edge16S096.data23_23, Edge16S096.data23_24]

noncomputable def data1_0 : Block := childBatch 16 0 0 3897 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 224 3897 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 319 3897 [data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 0 3898 [data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3898 3897 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3671 3897 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3522 3897 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 3285 3898 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3054 3897 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 2510 3897 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1762 3897 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 784 3898 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3803 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 675 3803 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1055 3803 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1077 3804 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1086 3803 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1126 3803 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1222 3803 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 1401 3804 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 1495 3803 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 1321 3803 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 876 3803 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 487 3804 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3917 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1874 3918 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 813 3918 [data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 1959 3918 [data2_4, data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 133 3917 [data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 1091 3918 [data2_7, data2_8]
noncomputable def data3_6 : Block := childBatch 16 0 1941 3918 [data2_8, data2_9]
noncomputable def data3_7 : Block := childBatch 16 0 2621 3918 [data2_9, data2_10]
noncomputable def data3_8 : Block := childBatch 16 0 3108 3918 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3538 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1475 3538 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 14 3539 [data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 1084 3538 [data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 1875 3539 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 2424 3538 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 2951 3539 [data3_7, data3_8]

noncomputable def data5_0 : Block := childBatch 16 0 0 3893 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 489 3894 [data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 272 3894 [data4_4, data4_5]
noncomputable def data5_3 : Block := childBatch 16 0 1702 3894 [data4_5, data4_6]

noncomputable def data6_0 : Block := childBatch 16 0 0 3359 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 1156 3359 [data5_2, data5_3]

noncomputable def data7_0 : Block := childBatch 16 0 0 1854 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 373 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 35 [data8_0]

