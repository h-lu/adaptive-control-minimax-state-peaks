module

public import PeakReview.Proofs.Edge16S078.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3118 3777 [Edge16S078.data20_37, Edge16S078.data20_38]
noncomputable def data0_1 : Block := childBatch 16 0 3050 3778 [Edge16S078.data20_38, Edge16S078.data20_39]
noncomputable def data0_2 : Block := childBatch 16 0 3037 3777 [Edge16S078.data20_39, Edge16S078.data20_40]
noncomputable def data0_3 : Block := childBatch 16 0 3072 3778 [Edge16S078.data20_40, Edge16S078.data20_41]
noncomputable def data0_4 : Block := childBatch 16 0 3276 3777 [Edge16S078.data20_41, Edge16S078.data20_42, Edge16S078.data20_43]
noncomputable def data0_5 : Block := childBatch 16 0 333 3778 [Edge16S078.data20_43, Edge16S078.data20_44]
noncomputable def data0_6 : Block := childBatch 16 0 750 3777 [Edge16S078.data20_44, Edge16S078.data20_45]
noncomputable def data0_7 : Block := childBatch 16 0 986 3778 [Edge16S078.data20_45, Edge16S078.data20_46]
noncomputable def data0_8 : Block := childBatch 16 0 1142 3777 [Edge16S078.data20_46, Edge16S078.data20_47]
noncomputable def data0_9 : Block := childBatch 16 0 1363 3778 [Edge16S078.data20_47, Edge16S078.data20_48]
noncomputable def data0_10 : Block := childBatch 16 0 1687 3777 [Edge16S078.data20_48, Edge16S078.data20_49]
noncomputable def data0_11 : Block := childBatch 16 0 1935 3778 [Edge16S078.data20_49, Edge16S078.data20_50]
noncomputable def data0_12 : Block := childBatch 16 0 2109 3778 [Edge16S078.data20_50, Edge16S078.data20_51]

noncomputable def data1_0 : Block := childBatch 16 0 0 3977 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 357 3978 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 820 3978 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1238 3978 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1871 3978 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2766 3977 [data0_5, data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 317 3978 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 872 3978 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 1486 3978 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 2149 3978 [data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 2858 3978 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3672 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3672 3673 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3497 3673 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3367 3672 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3410 3673 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3381 3673 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 3479 3673 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 3552 3672 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 3573 3673 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 3503 3673 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 3566 3673 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3747 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 109 3748 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 219 3748 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 463 3747 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 779 3748 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 1208 3748 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 1645 3747 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 1826 3748 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 2051 3748 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 2465 3748 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 3724 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 187 3724 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 561 3725 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1039 3724 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1463 3725 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 1989 3724 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 2436 3725 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 2804 3724 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 3122 3725 [data3_8, data3_9]

noncomputable def data5_0 : Block := childBatch 16 0 0 3831 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1262 3831 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 113 3831 [data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 1351 3831 [data4_4, data4_5, data4_6]
noncomputable def data5_4 : Block := childBatch 16 0 293 3831 [data4_6, data4_7]
noncomputable def data5_5 : Block := childBatch 16 0 1692 3832 [data4_7, data4_8]

noncomputable def data6_0 : Block := childBatch 16 0 0 3414 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1110 3415 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 2145 3415 [data5_2, data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 1157 3415 [data5_4, data5_5]

noncomputable def data7_0 : Block := childBatch 16 0 0 2516 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 215 2516 [data6_2, data6_3]

noncomputable def data8_0 : Block := childBatch 16 0 0 752 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 148 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 38 [data9_0]

