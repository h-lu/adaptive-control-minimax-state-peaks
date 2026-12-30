module

public import PeakReview.Proofs.Edge20S016.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 0 3918 [Edge20S016.data19_0, Edge20S016.data19_1]
noncomputable def data0_1 : Block := childBatch 20 0 482 3919 [Edge20S016.data19_1, Edge20S016.data19_2]
noncomputable def data0_2 : Block := childBatch 20 0 881 3919 [Edge20S016.data19_2, Edge20S016.data19_3]
noncomputable def data0_3 : Block := childBatch 20 0 1121 3919 [Edge20S016.data19_3, Edge20S016.data19_4]
noncomputable def data0_4 : Block := childBatch 20 0 1459 3919 [Edge20S016.data19_4, Edge20S016.data19_5]
noncomputable def data0_5 : Block := childBatch 20 0 1710 3919 [Edge20S016.data19_5, Edge20S016.data19_6]
noncomputable def data0_6 : Block := childBatch 20 0 2169 3919 [Edge20S016.data19_6, Edge20S016.data19_7]
noncomputable def data0_7 : Block := childBatch 20 0 2372 3919 [Edge20S016.data19_7, Edge20S016.data19_8]
noncomputable def data0_8 : Block := childBatch 20 0 2512 3919 [Edge20S016.data19_8, Edge20S016.data19_9]
noncomputable def data0_9 : Block := childBatch 20 0 2877 3919 [Edge20S016.data19_9, Edge20S016.data19_10]
noncomputable def data0_10 : Block := childBatch 20 0 3452 3919 [Edge20S016.data19_10, Edge20S016.data19_11, Edge20S016.data19_12]

noncomputable def data1_0 : Block := childBatch 20 0 0 3979 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 990 3980 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 1545 3980 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 20 0 1945 3980 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 20 0 2299 3980 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 20 0 2497 3980 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 20 0 2867 3980 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 20 0 3097 3980 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 20 0 3229 3980 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 20 0 3552 3980 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 20 0 0 3971 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 1087 3972 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 1786 3972 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 20 0 2167 3972 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 20 0 2295 3972 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 20 0 2579 3972 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 20 0 2959 3972 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 20 0 3306 3972 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 20 0 3456 3972 [data1_8, data1_9]

noncomputable def data3_0 : Block := childBatch 20 0 0 3885 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 432 3886 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 494 3886 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 20 0 424 3885 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 20 0 311 3886 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 20 0 406 3886 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 20 0 594 3885 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 20 0 287 3886 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 20 0 208 3886 [data2_8]

noncomputable def data4_0 : Block := childBatch 20 0 0 3995 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 20 0 721 3995 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 20 0 1348 3995 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 20 0 1979 3995 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 20 0 2584 3995 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 20 0 3320 3995 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 20 0 3765 3995 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 20 0 3773 3996 [data3_7, data3_8]

noncomputable def data5_0 : Block := childBatch 20 0 0 3492 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 1017 3493 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 20 0 1658 3493 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 20 0 2390 3492 [data4_3, data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 20 0 270 3493 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 20 0 213 3493 [data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 20 0 136 3493 [data4_7]

noncomputable def data6_0 : Block := childBatch 20 0 0 3582 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 20 0 1765 3582 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 20 0 1114 3582 [data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 20 0 2312 3582 [data5_4, data5_5]
noncomputable def data6_4 : Block := childBatch 20 0 2970 3582 [data5_5, data5_6]

noncomputable def data7_0 : Block := childBatch 20 0 0 3716 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 20 0 949 3716 [data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 20 0 2599 3717 [data6_3, data6_4]

noncomputable def data8_0 : Block := childBatch 20 0 0 3606 [data7_0, data7_1, data7_2]
noncomputable def data8_1 : Block := childBatch 20 0 53 3606 [data7_2]

noncomputable def data9_0 : Block := childBatch 20 0 0 3157 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 20 0 0 1438 [data9_0]

noncomputable def data11_0 : Block := childBatch 20 0 0 706 [data10_0]

noncomputable def data12_0 : Block := childBatch 20 0 0 367 [data11_0]

noncomputable def data13_0 : Block := childBatch 20 0 0 143 [data12_0]

noncomputable def data14_0 : Block := childBatch 20 0 0 66 [data13_0]

noncomputable def data15_0 : Block := childBatch 20 0 0 17 [data14_0]

