module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S030
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 6255 1041 [Edge16.data19_4, Edge16.data19_5]

noncomputable def data1_0 : Block := childBatch 16 0 0 1638 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2341 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2831 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3371 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2047 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2047 2048 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2879 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2879 2880 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 2807 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2807 2808 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1359 2808 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 4013 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 32 4013 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 16 0 12 4013 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3927 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3927 3927 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2624 3927 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1238 3927 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3663 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3663 3663 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2994 3664 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 2091 3663 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 1086 3664 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3450 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3450 3450 [data10_0, data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 143 3451 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 147 3450 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 16 0 67 3451 [data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3804 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 558 3804 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 1123 3804 [data11_2, data11_3]
noncomputable def data12_3 : Block := childBatch 16 0 1822 3805 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3239 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3239 3240 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2471 3240 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 1672 3240 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 815 3240 [data12_3]

noncomputable def data14_0 : Block := childBatch 16 0 0 3765 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 143 3765 [data13_1, data13_2]
noncomputable def data14_2 : Block := childBatch 16 0 90 3765 [data13_2, data13_3]
noncomputable def data14_3 : Block := childBatch 16 0 109 3765 [data13_3, data13_4]
noncomputable def data14_4 : Block := childBatch 16 0 44 3766 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 3693 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3693 3693 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3294 3693 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2775 3693 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2057 3693 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 952 3694 [data14_4]

noncomputable def data16_0 : Block := childBatch 16 0 0 3527 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3527 3528 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3503 3528 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3185 3528 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2783 3528 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 1997 3528 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1020 3528 [data15_5]

noncomputable def data17_0 : Block := childBatch 16 0 0 3770 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 730 3770 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 1212 3770 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 1389 3770 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 1330 3770 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 1138 3770 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 767 3770 [data16_6]

noncomputable def data18_0 : Block := childBatch 16 0 0 3529 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 1487 3529 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 2393 3529 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2670 3529 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2462 3529 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 1985 3529 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 1097 3530 [data17_6]

noncomputable def data19_0 : Block := childBatch 16 0 0 3956 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1930 3957 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 3205 3957 [data18_2, data18_3, data18_4]
noncomputable def data19_3 : Block := childBatch 16 0 371 3956 [data18_4, data18_5]
noncomputable def data19_4 : Block := childBatch 16 0 511 3957 [data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 16 0 330 3957 [data18_6]

noncomputable def data20_0 : Block := childBatch 16 0 0 3802 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1149 3802 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 1482 3803 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 1480 3802 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 1196 3802 [data19_4, data19_5]
noncomputable def data20_5 : Block := childBatch 16 0 621 3803 [data19_5]

noncomputable def data21_0 : Block := childBatch 16 0 0 3658 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1176 3659 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1895 3659 [data20_2, data20_3]
noncomputable def data21_3 : Block := childBatch 16 0 2432 3659 [data20_3, data20_4]
noncomputable def data21_4 : Block := childBatch 16 0 2952 3659 [data20_4, data20_5]

noncomputable def data22_0 : Block := childBatch 16 0 0 3881 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1822 3881 [data21_1, data21_2, data21_3]
noncomputable def data22_2 : Block := childBatch 16 0 1077 3881 [data21_3, data21_4]

noncomputable def data23_0 : Block := childBatch 16 0 0 3376 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1133 3376 [data22_1, data22_2]

noncomputable def data24_0 : Block := childBatch 16 0 0 3839 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 2730 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 1497 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 467 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 19 [data27_0]

