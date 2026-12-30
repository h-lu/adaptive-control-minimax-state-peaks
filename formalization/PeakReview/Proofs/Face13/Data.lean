module

public import PeakReview.Proofs.LaneSweep
import PeakInputs

/-! Candidate integer cells for terminal root 13. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face13
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := contractedRoot 13

noncomputable def data1_0 : Block := childBatch 13 1 0 2 [data0_0]

noncomputable def data2_0 : Block := childBatch 13 1 0 4 [data1_0]

noncomputable def data3_0 : Block := childBatch 13 1 0 8 [data2_0]

noncomputable def data4_0 : Block := childBatch 13 1 0 16 [data3_0]

noncomputable def data5_0 : Block := childBatch 13 1 0 32 [data4_0]

noncomputable def data6_0 : Block := childBatch 13 1 0 55 [data5_0]

noncomputable def data7_0 : Block := childBatch 13 1 0 99 [data6_0]

noncomputable def data8_0 : Block := childBatch 13 1 0 171 [data7_0]

noncomputable def data9_0 : Block := childBatch 13 1 0 306 [data8_0]

noncomputable def data10_0 : Block := childBatch 13 1 0 529 [data9_0]

noncomputable def data11_0 : Block := childBatch 13 1 0 963 [data10_0]

noncomputable def data12_0 : Block := childBatch 13 1 0 1734 [data11_0]

noncomputable def data13_0 : Block := childBatch 13 1 0 2958 [data12_0]

noncomputable def data14_0 : Block := childBatch 13 1 0 2143 [data13_0]
noncomputable def data14_1 : Block := childBatch 13 1 2143 2143 [data13_0]

noncomputable def data15_0 : Block := childBatch 13 1 0 2299 [data14_0]
noncomputable def data15_1 : Block := childBatch 13 1 2299 2299 [data14_0, data14_1]

noncomputable def data16_0 : Block := childBatch 13 1 0 2328 [data15_0]
noncomputable def data16_1 : Block := childBatch 13 1 2328 2328 [data15_0, data15_1]

noncomputable def data17_0 : Block := childBatch 13 1 0 3502 [data16_0]
noncomputable def data17_1 : Block := childBatch 13 1 3502 3503 [data16_0, data16_1]

noncomputable def data18_0 : Block := childBatch 13 1 0 3448 [data17_0]
noncomputable def data18_1 : Block := childBatch 13 1 3448 3449 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 13 1 1677 3449 [data17_1]

noncomputable def data19_0 : Block := childBatch 13 1 0 3020 [data18_0]
noncomputable def data19_1 : Block := childBatch 13 1 3020 3021 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 13 1 884 3021 [data18_1]
noncomputable def data19_3 : Block := childBatch 13 1 3905 3021 [data18_1, data18_2]
noncomputable def data19_4 : Block := childBatch 13 1 1939 3021 [data18_2]

noncomputable def data20_0 : Block := childBatch 13 1 0 3196 [data19_0]
noncomputable def data20_1 : Block := childBatch 13 1 3196 3196 [data19_0, data19_1]
noncomputable def data20_2 : Block := childBatch 13 1 2505 3196 [data19_1, data19_2]
noncomputable def data20_3 : Block := childBatch 13 1 1789 3196 [data19_2, data19_3]
noncomputable def data20_4 : Block := childBatch 13 1 1174 3196 [data19_3, data19_4]
noncomputable def data20_5 : Block := childBatch 13 1 551 3197 [data19_4]

noncomputable def data21_0 : Block := childBatch 13 1 0 3507 [data20_0]
noncomputable def data21_1 : Block := childBatch 13 1 3507 3507 [data20_0, data20_1]
noncomputable def data21_2 : Block := childBatch 13 1 3434 3508 [data20_1, data20_2]
noncomputable def data21_3 : Block := childBatch 13 1 3217 3507 [data20_2, data20_3]
noncomputable def data21_4 : Block := childBatch 13 1 3163 3507 [data20_3, data20_4]
noncomputable def data21_5 : Block := childBatch 13 1 3233 3508 [data20_4, data20_5]

noncomputable def data22_0 : Block := childBatch 13 1 0 3428 [data21_0]
noncomputable def data22_1 : Block := childBatch 13 1 3428 3428 [data21_0, data21_1]
noncomputable def data22_2 : Block := childBatch 13 1 3356 3428 [data21_1, data21_2, data21_3]
noncomputable def data22_3 : Block := childBatch 13 1 22 3428 [data21_3, data21_4]
noncomputable def data22_4 : Block := childBatch 13 1 110 3428 [data21_4]
noncomputable def data22_5 : Block := childBatch 13 1 3538 3428 [data21_4, data21_5]

noncomputable def data23_0 : Block := childBatch 13 1 0 3448 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 13 1 416 3448 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 13 1 941 3448 [data22_2, data22_3]
noncomputable def data23_3 : Block := childBatch 13 1 1457 3448 [data22_3, data22_4]
noncomputable def data23_4 : Block := childBatch 13 1 2025 3448 [data22_4, data22_5]

noncomputable def data24_0 : Block := childBatch 13 1 0 2942 [data23_0]
noncomputable def data24_1 : Block := childBatch 13 1 2942 2943 [data23_0, data23_1, data23_2]
noncomputable def data24_2 : Block := childBatch 13 1 30 2942 [data23_2]
noncomputable def data24_3 : Block := childBatch 13 1 2972 2943 [data23_2, data23_3]
noncomputable def data24_4 : Block := childBatch 13 1 2899 2943 [data23_3, data23_4]

noncomputable def data25_0 : Block := childBatch 13 1 0 3225 [data24_0]
noncomputable def data25_1 : Block := childBatch 13 1 3225 3225 [data24_0, data24_1]
noncomputable def data25_2 : Block := childBatch 13 1 3075 3226 [data24_1, data24_2]
noncomputable def data25_3 : Block := childBatch 13 1 2941 3225 [data24_2, data24_3]
noncomputable def data25_4 : Block := childBatch 13 1 3014 3226 [data24_3, data24_4]

noncomputable def data26_0 : Block := childBatch 13 1 0 3090 [data25_0]
noncomputable def data26_1 : Block := childBatch 13 1 3090 3090 [data25_0, data25_1]
noncomputable def data26_2 : Block := childBatch 13 1 2230 3090 [data25_1, data25_2]
noncomputable def data26_3 : Block := childBatch 13 1 1528 3090 [data25_2, data25_3]
noncomputable def data26_4 : Block := childBatch 13 1 1029 3090 [data25_3, data25_4]
noncomputable def data26_5 : Block := childBatch 13 1 544 3090 [data25_4]

noncomputable def data27_0 : Block := childBatch 13 1 0 3346 [data26_0]
noncomputable def data27_1 : Block := childBatch 13 1 3346 3346 [data26_0, data26_1]
noncomputable def data27_2 : Block := childBatch 13 1 3324 3346 [data26_1, data26_2]
noncomputable def data27_3 : Block := childBatch 13 1 3337 3346 [data26_2, data26_3]
noncomputable def data27_4 : Block := childBatch 13 1 3320 3346 [data26_3, data26_4]
noncomputable def data27_5 : Block := childBatch 13 1 3281 3346 [data26_4, data26_5]

noncomputable def data28_0 : Block := childBatch 13 1 0 3233 [data27_0]
noncomputable def data28_1 : Block := childBatch 13 1 3233 3234 [data27_0, data27_1]
noncomputable def data28_2 : Block := childBatch 13 1 3183 3234 [data27_1, data27_2]
noncomputable def data28_3 : Block := childBatch 13 1 3077 3233 [data27_2, data27_3]
noncomputable def data28_4 : Block := childBatch 13 1 2947 3234 [data27_3, data27_4]
noncomputable def data28_5 : Block := childBatch 13 1 2921 3234 [data27_4, data27_5]

noncomputable def data29_0 : Block := childBatch 13 1 0 3164 [data28_0, data28_1]
noncomputable def data29_1 : Block := childBatch 13 1 458 3164 [data28_1, data28_2]
noncomputable def data29_2 : Block := childBatch 13 1 1063 3164 [data28_2, data28_3]
noncomputable def data29_3 : Block := childBatch 13 1 1653 3164 [data28_3, data28_4]
noncomputable def data29_4 : Block := childBatch 13 1 2134 3165 [data28_4, data28_5]

noncomputable def data30_0 : Block := childBatch 13 1 0 2773 [data29_0, data29_1]
noncomputable def data30_1 : Block := childBatch 13 1 579 2773 [data29_1, data29_2]
noncomputable def data30_2 : Block := childBatch 13 1 1401 2773 [data29_2, data29_3]
noncomputable def data30_3 : Block := childBatch 13 1 1932 2773 [data29_3, data29_4]

noncomputable def data31_0 : Block := childBatch 13 1 0 2643 [data30_0, data30_1]
noncomputable def data31_1 : Block := childBatch 13 1 621 2643 [data30_1, data30_2]
noncomputable def data31_2 : Block := childBatch 13 1 1219 2644 [data30_2, data30_3]

noncomputable def data32_0 : Block := childBatch 13 1 0 3000 [data31_0, data31_1]
noncomputable def data32_1 : Block := childBatch 13 1 902 3000 [data31_1, data31_2]

noncomputable def data33_0 : Block := childBatch 13 1 0 2389 [data32_0]
noncomputable def data33_1 : Block := childBatch 13 1 2389 2389 [data32_0, data32_1]

noncomputable def data34_0 : Block := childBatch 13 1 0 2002 [data33_0]
noncomputable def data34_1 : Block := childBatch 13 1 2002 2002 [data33_0, data33_1]

noncomputable def data35_0 : Block := childBatch 13 1 0 3573 [data34_0, data34_1]

noncomputable def data36_0 : Block := childBatch 13 1 0 2818 [data35_0]

noncomputable def data37_0 : Block := childBatch 13 1 0 1619 [data36_0]

noncomputable def data38_0 : Block := childBatch 13 1 0 791 [data37_0]

noncomputable def data39_0 : Block := childBatch 13 1 0 267 [data38_0]

noncomputable def data40_0 : Block := childBatch 13 1 0 89 [data39_0]

noncomputable def data41_0 : Block := childBatch 13 1 0 27 [data40_0]

noncomputable def data42_0 : Block := childBatch 13 1 0 7 [data41_0]

