module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4 1042 [Edge16.data19_1]

noncomputable def data1_0 : Block := childBatch 16 0 0 1530 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2154 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2679 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3177 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2120 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2120 2120 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3222 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 9 3223 [data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3225 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3225 3225 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1617 3225 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3394 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3394 3395 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2346 3395 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1213 3395 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3380 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3380 3380 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2649 3380 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1754 3380 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 880 3381 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3615 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 101 3616 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 224 3615 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 188 3616 [data9_3, data9_4]
noncomputable def data10_4 : Block := childBatch 16 0 92 3616 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3473 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 89 3473 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 137 3474 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 33 3473 [data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3506 3474 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3482 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3482 3482 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3475 3482 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3402 3482 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3308 3483 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3544 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3544 3545 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3020 3545 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2315 3545 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1562 3545 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 806 3545 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3777 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3777 3777 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3281 3777 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2712 3777 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 2101 3777 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1417 3777 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 643 3777 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3592 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3592 3592 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2664 3593 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1910 3592 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 1031 3593 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 44 3592 [data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 3636 3593 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 2309 3592 [data14_5, data14_6]
noncomputable def data15_8 : Block := childBatch 16 0 1231 3593 [data14_6]

noncomputable def data16_0 : Block := childBatch 16 0 0 3866 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3866 3867 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3722 3867 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3593 3866 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 3336 3867 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 3048 3867 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 2691 3866 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 2147 3867 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 1551 3867 [data15_7, data15_8]
noncomputable def data16_9 : Block := childBatch 16 0 892 3867 [data15_8]

noncomputable def data17_0 : Block := childBatch 16 0 0 3782 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3782 3783 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3607 3782 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3468 3783 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 3250 3782 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 2986 3783 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 2652 3782 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 2230 3783 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 1737 3782 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 1303 3783 [data16_8, data16_9]
noncomputable def data17_10 : Block := childBatch 16 0 639 3783 [data16_9]

noncomputable def data18_0 : Block := childBatch 16 0 0 3796 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 594 3796 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1006 3797 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 1503 3796 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 1641 3797 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 1771 3796 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 1549 3797 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 1357 3796 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 1141 3797 [data17_8, data17_9]
noncomputable def data18_9 : Block := childBatch 16 0 860 3796 [data17_9, data17_10]
noncomputable def data18_10 : Block := childBatch 16 0 462 3797 [data17_10]

noncomputable def data19_0 : Block := childBatch 16 0 0 3689 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1392 3689 [data18_1, data18_2, data18_3]
noncomputable def data19_2 : Block := childBatch 16 0 377 3689 [data18_3, data18_4]
noncomputable def data19_3 : Block := childBatch 16 0 1395 3689 [data18_4, data18_5]
noncomputable def data19_4 : Block := childBatch 16 0 2104 3690 [data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 16 0 2679 3689 [data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 3080 3689 [data18_7, data18_8]
noncomputable def data19_7 : Block := childBatch 16 0 3245 3689 [data18_8, data18_9]
noncomputable def data19_8 : Block := childBatch 16 0 3368 3690 [data18_9, data18_10]

noncomputable def data20_0 : Block := childBatch 16 0 0 3379 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1298 3380 [data19_1, data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 381 3379 [data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 1480 3380 [data19_4, data19_5, data19_6]
noncomputable def data20_4 : Block := childBatch 16 0 435 3379 [data19_6, data19_7]
noncomputable def data20_5 : Block := childBatch 16 0 1440 3380 [data19_7, data19_8]

noncomputable def data21_0 : Block := childBatch 16 0 0 3128 [data20_0, data20_1, data20_2]
noncomputable def data21_1 : Block := childBatch 16 0 16 3129 [data20_2, data20_3, data20_4]
noncomputable def data21_2 : Block := childBatch 16 0 109 3129 [data20_4, data20_5]

noncomputable def data22_0 : Block := childBatch 16 0 0 2414 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1131 2415 [data21_1, data21_2]

noncomputable def data23_0 : Block := childBatch 16 0 0 2442 [data22_0, data22_1]

noncomputable def data24_0 : Block := childBatch 16 0 0 1004 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 414 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 168 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 17 [data26_0]

