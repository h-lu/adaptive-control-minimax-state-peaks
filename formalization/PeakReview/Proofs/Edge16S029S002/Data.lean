module

public import PeakReview.Proofs.Edge16S029.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4823 3951 [Edge16S029.data24_23, Edge16S029.data24_24]
noncomputable def data0_1 : Block := childBatch 16 0 3581 3951 [Edge16S029.data24_24, Edge16S029.data24_25]
noncomputable def data0_2 : Block := childBatch 16 0 2396 3951 [Edge16S029.data24_25, Edge16S029.data24_26]
noncomputable def data0_3 : Block := childBatch 16 0 1210 3952 [Edge16S029.data24_26, Edge16S029.data24_27]
noncomputable def data0_4 : Block := childBatch 16 0 201 3951 [Edge16S029.data24_27]
noncomputable def data0_5 : Block := childBatch 16 0 4152 3951 [Edge16S029.data24_27, Edge16S029.data24_28]
noncomputable def data0_6 : Block := childBatch 16 0 3197 3952 [Edge16S029.data24_28, Edge16S029.data24_29]
noncomputable def data0_7 : Block := childBatch 16 0 2184 3951 [Edge16S029.data24_29, Edge16S029.data24_30]
noncomputable def data0_8 : Block := childBatch 16 0 1129 3951 [Edge16S029.data24_30, Edge16S029.data24_31]
noncomputable def data0_9 : Block := childBatch 16 0 31 3952 [Edge16S029.data24_31]
noncomputable def data0_10 : Block := childBatch 16 0 3983 3951 [Edge16S029.data24_31, Edge16S029.data24_32]
noncomputable def data0_11 : Block := childBatch 16 0 3127 3951 [Edge16S029.data24_32, Edge16S029.data24_33]
noncomputable def data0_12 : Block := childBatch 16 0 2081 3952 [Edge16S029.data24_33, Edge16S029.data24_34]

noncomputable def data1_0 : Block := childBatch 16 0 0 4011 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 4011 4012 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3082 4011 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2135 4012 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1166 4012 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 242 4011 [data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 4253 4012 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 3268 4012 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 2368 4011 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 1420 4012 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 515 4011 [data0_8]
noncomputable def data1_11 : Block := childBatch 16 0 4526 4012 [data0_8, data0_9]
noncomputable def data1_12 : Block := childBatch 16 0 3449 4012 [data0_9, data0_10]
noncomputable def data1_13 : Block := childBatch 16 0 2575 4011 [data0_10, data0_11]
noncomputable def data1_14 : Block := childBatch 16 0 1572 4012 [data0_11, data0_12]
noncomputable def data1_15 : Block := childBatch 16 0 830 4012 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3938 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3938 3938 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3395 3938 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3006 3938 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2707 3938 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2579 3939 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2746 3938 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2675 3938 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 2867 3938 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 2630 3938 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 2250 3938 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 1903 3939 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 1387 3938 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 1148 3938 [data1_12, data1_13]
noncomputable def data2_14 : Block := childBatch 16 0 770 3938 [data1_13, data1_14]
noncomputable def data2_15 : Block := childBatch 16 0 428 3938 [data1_14, data1_15]
noncomputable def data2_16 : Block := childBatch 16 0 322 3939 [data1_15]

noncomputable def data3_0 : Block := childBatch 16 0 0 3967 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3967 3967 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3731 3967 [data2_1, data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 44 3968 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 326 3967 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 799 3967 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 1333 3967 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 1911 3968 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 2603 3967 [data2_8, data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 10 3967 [data2_10, data2_11]
noncomputable def data3_10 : Block := childBatch 16 0 664 3967 [data2_11, data2_12]
noncomputable def data3_11 : Block := childBatch 16 0 1166 3968 [data2_12, data2_13]
noncomputable def data3_12 : Block := childBatch 16 0 1658 3967 [data2_13, data2_14]
noncomputable def data3_13 : Block := childBatch 16 0 2070 3967 [data2_14, data2_15]
noncomputable def data3_14 : Block := childBatch 16 0 2562 3968 [data2_15, data2_16]

noncomputable def data4_0 : Block := childBatch 16 0 0 3803 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 759 3803 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1464 3803 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2229 3803 [data3_3, data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 98 3803 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 1171 3803 [data3_6, data3_7, data3_8]
noncomputable def data4_6 : Block := childBatch 16 0 240 3803 [data3_8, data3_9]
noncomputable def data4_7 : Block := childBatch 16 0 1808 3803 [data3_9, data3_10, data3_11]
noncomputable def data4_8 : Block := childBatch 16 0 1126 3803 [data3_11, data3_12, data3_13]
noncomputable def data4_9 : Block := childBatch 16 0 363 3804 [data3_13, data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3290 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1575 3290 [data4_1, data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 130 3290 [data4_4, data4_5, data4_6]
noncomputable def data5_3 : Block := childBatch 16 0 545 3290 [data4_6, data4_7, data4_8, data4_9]

noncomputable def data6_0 : Block := childBatch 16 0 0 2835 [data5_0, data5_1, data5_2, data5_3]

noncomputable def data7_0 : Block := childBatch 16 0 0 354 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 3 [data7_0]

