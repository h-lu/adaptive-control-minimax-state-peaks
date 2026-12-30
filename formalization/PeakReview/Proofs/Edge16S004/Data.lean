module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4165 1042 [Edge16.data19_0]

noncomputable def data1_0 : Block := childBatch 16 0 0 1551 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1985 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2371 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2783 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2044 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2044 2045 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3217 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 19 3217 [data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3239 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3239 3239 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1586 3239 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3374 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3374 3375 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2166 3374 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1081 3375 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3273 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3273 3273 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2500 3273 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1701 3273 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 842 3274 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3485 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 34 3485 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 77 3486 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 55 3485 [data9_3, data9_4]
noncomputable def data10_4 : Block := childBatch 16 0 9 3486 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3263 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3263 3263 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3223 3264 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3133 3263 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 2962 3264 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3257 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3257 3257 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3134 3258 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3184 3257 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3148 3258 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3451 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3451 3451 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2827 3451 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2255 3451 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1566 3451 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 779 3452 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3717 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3717 3718 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3320 3718 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2719 3717 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 2068 3718 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1314 3718 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 625 3718 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3998 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3998 3998 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3547 3998 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 3038 3998 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2479 3998 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1875 3998 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 1209 3998 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 454 3999 [data14_6]

noncomputable def data16_0 : Block := childBatch 16 0 0 4009 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 69 4009 [data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 4078 4009 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3878 4009 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 3444 4010 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2943 4009 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 2341 4009 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 1638 4009 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 872 4010 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3632 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 65 3632 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 45 3632 [data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3677 3633 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 3487 3632 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 3224 3632 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 2770 3633 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 2308 3632 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 1634 3632 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 906 3633 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3994 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 1125 3994 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1958 3994 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2336 3994 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2702 3995 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 3064 3994 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 3367 3994 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 3572 3994 [data17_7, data17_8, data17_9]
noncomputable def data18_8 : Block := childBatch 16 0 62 3995 [data17_9]

noncomputable def data19_0 : Block := childBatch 16 0 0 3663 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1578 3663 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 2459 3663 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 2975 3663 [data18_3, data18_4, data18_5]
noncomputable def data19_4 : Block := childBatch 16 0 196 3663 [data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 16 0 327 3663 [data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 412 3663 [data18_7, data18_8]
noncomputable def data19_7 : Block := childBatch 16 0 292 3664 [data18_8]

noncomputable def data20_0 : Block := childBatch 16 0 0 3933 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1755 3933 [data19_1, data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 503 3933 [data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 1852 3933 [data19_4, data19_5, data19_6]
noncomputable def data20_4 : Block := childBatch 16 0 944 3933 [data19_6, data19_7]

noncomputable def data21_0 : Block := childBatch 16 0 0 3992 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1532 3992 [data20_1, data20_2, data20_3]
noncomputable def data21_2 : Block := childBatch 16 0 570 3993 [data20_3, data20_4]

noncomputable def data22_0 : Block := childBatch 16 0 0 2783 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 338 2783 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 16 0 331 2783 [data21_2]

noncomputable def data23_0 : Block := childBatch 16 0 0 3280 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1282 3280 [data22_1, data22_2]

noncomputable def data24_0 : Block := childBatch 16 0 0 2836 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 277 2837 [data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 2397 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 16 0 428 2398 [data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 3495 [data25_0, data25_1]

noncomputable def data27_0 : Block := childBatch 16 0 0 1874 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 921 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 189 [data28_0]

noncomputable def data30_0 : Block := childBatch 16 0 0 9 [data29_0]

