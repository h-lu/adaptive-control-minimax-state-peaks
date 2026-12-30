module

public import PeakReview.Proofs.Edge20S016.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 2782 3918 [Edge20S016.data19_23, Edge20S016.data19_24]
noncomputable def data0_1 : Block := childBatch 20 0 2979 3919 [Edge20S016.data19_24, Edge20S016.data19_25]
noncomputable def data0_2 : Block := childBatch 20 0 3238 3919 [Edge20S016.data19_25, Edge20S016.data19_26]
noncomputable def data0_3 : Block := childBatch 20 0 3539 3919 [Edge20S016.data19_26, Edge20S016.data19_27, Edge20S016.data19_28]
noncomputable def data0_4 : Block := childBatch 20 0 36 3919 [Edge20S016.data19_28, Edge20S016.data19_29]
noncomputable def data0_5 : Block := childBatch 20 0 322 3919 [Edge20S016.data19_29, Edge20S016.data19_30]
noncomputable def data0_6 : Block := childBatch 20 0 621 3919 [Edge20S016.data19_30, Edge20S016.data19_31]
noncomputable def data0_7 : Block := childBatch 20 0 844 3919 [Edge20S016.data19_31, Edge20S016.data19_32]
noncomputable def data0_8 : Block := childBatch 20 0 1287 3919 [Edge20S016.data19_32, Edge20S016.data19_33]
noncomputable def data0_9 : Block := childBatch 20 0 1774 3919 [Edge20S016.data19_33, Edge20S016.data19_34]
noncomputable def data0_10 : Block := childBatch 20 0 2154 3919 [Edge20S016.data19_34, Edge20S016.data19_35]

noncomputable def data1_0 : Block := childBatch 20 0 0 3892 [data0_0]
noncomputable def data1_1 : Block := childBatch 20 0 3892 3892 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 20 0 3578 3892 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 20 0 3456 3892 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 20 0 3434 3892 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 20 0 3359 3893 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 20 0 3221 3892 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 20 0 3123 3892 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 20 0 3045 3892 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 20 0 3149 3892 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 20 0 3439 3893 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 20 0 0 3991 [data1_0]
noncomputable def data2_1 : Block := childBatch 20 0 3991 3992 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 20 0 3749 3992 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 20 0 3570 3992 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 20 0 3527 3992 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 20 0 3663 3991 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 20 0 3653 3992 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 20 0 3664 3992 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 20 0 3707 3992 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 20 0 3762 3992 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 20 0 3826 3992 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 20 0 0 3725 [data2_0]
noncomputable def data3_1 : Block := childBatch 20 0 3725 3726 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 20 0 2969 3726 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 20 0 2529 3726 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 20 0 2166 3725 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 20 0 1835 3726 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 20 0 1430 3726 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 20 0 1054 3726 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 20 0 819 3725 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 20 0 656 3726 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 20 0 561 3726 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 20 0 248 3726 [data2_10]

noncomputable def data4_0 : Block := childBatch 20 0 0 3778 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 20 0 45 3778 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 20 0 123 3778 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 20 0 130 3778 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 20 0 132 3778 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 20 0 365 3779 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 20 0 591 3778 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 20 0 900 3778 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 20 0 1321 3778 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 20 0 1950 3778 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 20 0 2609 3779 [data3_10, data3_11]

noncomputable def data5_0 : Block := childBatch 20 0 0 3760 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 113 3760 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 20 0 69 3760 [data4_2]
noncomputable def data5_3 : Block := childBatch 20 0 3829 3760 [data4_2, data4_3]
noncomputable def data5_4 : Block := childBatch 20 0 3526 3760 [data4_3, data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 20 0 105 3760 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 20 0 468 3760 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 20 0 1085 3760 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 20 0 1765 3760 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 20 0 2434 3760 [data4_9, data4_10]

noncomputable def data6_0 : Block := childBatch 20 0 0 3949 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 20 0 841 3950 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 20 0 1463 3949 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 20 0 2055 3950 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 20 0 2375 3950 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 20 0 2575 3949 [data5_5, data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 20 0 91 3950 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 20 0 1171 3950 [data5_8, data5_9]

noncomputable def data7_0 : Block := childBatch 20 0 0 3581 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 20 0 1262 3581 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 20 0 2201 3581 [data6_2, data6_3]
noncomputable def data7_3 : Block := childBatch 20 0 2519 3581 [data6_3, data6_4]
noncomputable def data7_4 : Block := childBatch 20 0 2374 3581 [data6_4, data6_5]
noncomputable def data7_5 : Block := childBatch 20 0 2186 3581 [data6_5, data6_6]
noncomputable def data7_6 : Block := childBatch 20 0 2285 3581 [data6_6, data6_7]

noncomputable def data8_0 : Block := childBatch 20 0 0 3228 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 20 0 1311 3229 [data7_1, data7_2, data7_3]
noncomputable def data8_2 : Block := childBatch 20 0 17 3229 [data7_3, data7_4]
noncomputable def data8_3 : Block := childBatch 20 0 390 3229 [data7_4, data7_5]
noncomputable def data8_4 : Block := childBatch 20 0 938 3229 [data7_5, data7_6]

noncomputable def data9_0 : Block := childBatch 20 0 0 2400 [data8_0, data8_1, data8_2]
noncomputable def data9_1 : Block := childBatch 20 0 506 2400 [data8_2, data8_3, data8_4]

noncomputable def data10_0 : Block := childBatch 20 0 0 1462 [data9_0, data9_1]

noncomputable def data11_0 : Block := childBatch 20 0 0 540 [data10_0]

noncomputable def data12_0 : Block := childBatch 20 0 0 205 [data11_0]

noncomputable def data13_0 : Block := childBatch 20 0 0 62 [data12_0]

noncomputable def data14_0 : Block := childBatch 20 0 0 27 [data13_0]

