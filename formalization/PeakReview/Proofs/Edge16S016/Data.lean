module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4280 1041 [Edge16.data19_2]

noncomputable def data1_0 : Block := childBatch 16 0 0 1413 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1943 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2403 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2771 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3725 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2834 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2834 2834 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2966 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2966 2966 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1489 2966 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3232 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3232 3232 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2148 3232 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1016 3232 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3294 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3294 3294 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2418 3294 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1558 3294 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 743 3295 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3752 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 52 3752 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 74 3752 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 30 3752 [data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 3782 3753 [data9_3, data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3621 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 12 3621 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 53 3621 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 39 3621 [data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3660 3622 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3352 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 34 3352 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 54 3353 [data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3407 3352 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3346 3353 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3774 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3774 3774 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3768 3774 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 3727 3774 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 3649 3775 [data12_3, data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3776 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3776 3776 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3258 3776 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2551 3776 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1648 3776 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 806 3776 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 3822 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3822 3822 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3374 3822 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2865 3822 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2247 3822 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1558 3822 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 824 3823 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3605 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3605 3606 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3455 3606 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3215 3606 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2736 3605 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2199 3606 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1543 3606 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 895 3606 [data15_6]

noncomputable def data17_0 : Block := childBatch 16 0 0 4031 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 839 4031 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 1571 4031 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 2027 4032 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 2433 4031 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 2779 4031 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 3120 4032 [data16_6, data16_7]

noncomputable def data18_0 : Block := childBatch 16 0 0 3885 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 352 3885 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 480 3885 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 454 3886 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 367 3885 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 203 3885 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 322 3886 [data17_6]

noncomputable def data19_0 : Block := childBatch 16 0 0 3433 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 800 3434 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1210 3434 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 1556 3434 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 1997 3434 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 2394 3434 [data18_5, data18_6]

noncomputable def data20_0 : Block := childBatch 16 0 0 3106 [data19_0, data19_1, data19_2]
noncomputable def data20_1 : Block := childBatch 16 0 33 3107 [data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 1548 3107 [data19_3, data19_4, data19_5]

noncomputable def data21_0 : Block := childBatch 16 0 0 3056 [data20_0, data20_1, data20_2]

noncomputable def data22_0 : Block := childBatch 16 0 0 1119 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 307 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 107 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 24 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 1 [data25_0]

