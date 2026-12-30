module

public import PeakReview.Proofs.LaneSweep
import PeakInputs

/-! Candidate integer cells for terminal root 9. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face9
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := contractedRoot 9

noncomputable def data1_0 : Block := childBatch 9 1 0 2 [data0_0]

noncomputable def data2_0 : Block := childBatch 9 1 0 4 [data1_0]

noncomputable def data3_0 : Block := childBatch 9 1 0 8 [data2_0]

noncomputable def data4_0 : Block := childBatch 9 1 0 16 [data3_0]

noncomputable def data5_0 : Block := childBatch 9 1 0 32 [data4_0]

noncomputable def data6_0 : Block := childBatch 9 1 0 55 [data5_0]

noncomputable def data7_0 : Block := childBatch 9 1 0 99 [data6_0]

noncomputable def data8_0 : Block := childBatch 9 1 0 171 [data7_0]

noncomputable def data9_0 : Block := childBatch 9 1 0 306 [data8_0]

noncomputable def data10_0 : Block := childBatch 9 1 0 529 [data9_0]

noncomputable def data11_0 : Block := childBatch 9 1 0 963 [data10_0]

noncomputable def data12_0 : Block := childBatch 9 1 0 1734 [data11_0]

noncomputable def data13_0 : Block := childBatch 9 1 0 2936 [data12_0]

noncomputable def data14_0 : Block := childBatch 9 1 0 2077 [data13_0]
noncomputable def data14_1 : Block := childBatch 9 1 2077 2077 [data13_0]

noncomputable def data15_0 : Block := childBatch 9 1 0 2409 [data14_0, data14_1]
noncomputable def data15_1 : Block := childBatch 9 1 104 2410 [data14_1]

noncomputable def data16_0 : Block := childBatch 9 1 0 2528 [data15_0]
noncomputable def data16_1 : Block := childBatch 9 1 2528 2528 [data15_0, data15_1]

noncomputable def data17_0 : Block := childBatch 9 1 0 2768 [data16_0]
noncomputable def data17_1 : Block := childBatch 9 1 2768 2768 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 9 1 1418 2768 [data16_1]

noncomputable def data18_0 : Block := childBatch 9 1 0 3142 [data17_0]
noncomputable def data18_1 : Block := childBatch 9 1 3142 3142 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 9 1 2059 3142 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 9 1 967 3143 [data17_2]

noncomputable def data19_0 : Block := childBatch 9 1 0 3075 [data18_0]
noncomputable def data19_1 : Block := childBatch 9 1 3075 3075 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 9 1 1537 3075 [data18_1]
noncomputable def data19_3 : Block := childBatch 9 1 4612 3075 [data18_1, data18_2]
noncomputable def data19_4 : Block := childBatch 9 1 2960 3075 [data18_2, data18_3]
noncomputable def data19_5 : Block := childBatch 9 1 1453 3076 [data18_3]

noncomputable def data20_0 : Block := childBatch 9 1 0 3479 [data19_0]
noncomputable def data20_1 : Block := childBatch 9 1 3479 3479 [data19_0, data19_1]
noncomputable def data20_2 : Block := childBatch 9 1 2899 3480 [data19_1, data19_2]
noncomputable def data20_3 : Block := childBatch 9 1 2321 3479 [data19_2, data19_3]
noncomputable def data20_4 : Block := childBatch 9 1 1655 3480 [data19_3, data19_4]
noncomputable def data20_5 : Block := childBatch 9 1 1129 3479 [data19_4, data19_5]
noncomputable def data20_6 : Block := childBatch 9 1 456 3480 [data19_5]

noncomputable def data21_0 : Block := childBatch 9 1 0 3503 [data20_0]
noncomputable def data21_1 : Block := childBatch 9 1 3503 3504 [data20_0, data20_1]
noncomputable def data21_2 : Block := childBatch 9 1 2941 3503 [data20_1, data20_2]
noncomputable def data21_3 : Block := childBatch 9 1 2359 3504 [data20_2, data20_3]
noncomputable def data21_4 : Block := childBatch 9 1 1809 3503 [data20_3, data20_4]
noncomputable def data21_5 : Block := childBatch 9 1 1321 3504 [data20_4, data20_5]
noncomputable def data21_6 : Block := childBatch 9 1 851 3503 [data20_5, data20_6]
noncomputable def data21_7 : Block := childBatch 9 1 391 3504 [data20_6]

noncomputable def data22_0 : Block := childBatch 9 1 0 3550 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 9 1 10 3551 [data21_1]
noncomputable def data22_2 : Block := childBatch 9 1 3561 3550 [data21_1, data21_2, data21_3]
noncomputable def data22_3 : Block := childBatch 9 1 67 3551 [data21_3, data21_4]
noncomputable def data22_4 : Block := childBatch 9 1 42 3551 [data21_4, data21_5]
noncomputable def data22_5 : Block := childBatch 9 1 22 3550 [data21_5, data21_6]
noncomputable def data22_6 : Block := childBatch 9 1 80 3551 [data21_6]
noncomputable def data22_7 : Block := childBatch 9 1 3631 3551 [data21_6, data21_7]

noncomputable def data23_0 : Block := childBatch 9 1 0 3283 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 9 1 92 3283 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 9 1 46 3283 [data22_2, data22_3]
noncomputable def data23_3 : Block := childBatch 9 1 52 3283 [data22_3, data22_4]
noncomputable def data23_4 : Block := childBatch 9 1 101 3283 [data22_4, data22_5]
noncomputable def data23_5 : Block := childBatch 9 1 208 3283 [data22_5, data22_6]
noncomputable def data23_6 : Block := childBatch 9 1 251 3283 [data22_6, data22_7]
noncomputable def data23_7 : Block := childBatch 9 1 46 3284 [data22_7]

noncomputable def data24_0 : Block := childBatch 9 1 0 3126 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 9 1 628 3127 [data23_1, data23_2]
noncomputable def data24_2 : Block := childBatch 9 1 1134 3127 [data23_2, data23_3]
noncomputable def data24_3 : Block := childBatch 9 1 1539 3127 [data23_3, data23_4]
noncomputable def data24_4 : Block := childBatch 9 1 1898 3127 [data23_4, data23_5]
noncomputable def data24_5 : Block := childBatch 9 1 2301 3127 [data23_5, data23_6]
noncomputable def data24_6 : Block := childBatch 9 1 2687 3127 [data23_6, data23_7]

noncomputable def data25_0 : Block := childBatch 9 1 0 3094 [data24_0]
noncomputable def data25_1 : Block := childBatch 9 1 3094 3094 [data24_0, data24_1]
noncomputable def data25_2 : Block := childBatch 9 1 2898 3094 [data24_1, data24_2]
noncomputable def data25_3 : Block := childBatch 9 1 2864 3094 [data24_2, data24_3]
noncomputable def data25_4 : Block := childBatch 9 1 2844 3094 [data24_3, data24_4]
noncomputable def data25_5 : Block := childBatch 9 1 2904 3094 [data24_4, data24_5]
noncomputable def data25_6 : Block := childBatch 9 1 2950 3095 [data24_5, data24_6]

noncomputable def data26_0 : Block := childBatch 9 1 0 3263 [data25_0]
noncomputable def data26_1 : Block := childBatch 9 1 3263 3264 [data25_0, data25_1]
noncomputable def data26_2 : Block := childBatch 9 1 3213 3263 [data25_1, data25_2]
noncomputable def data26_3 : Block := childBatch 9 1 3168 3264 [data25_2, data25_3]
noncomputable def data26_4 : Block := childBatch 9 1 3153 3263 [data25_3, data25_4]
noncomputable def data26_5 : Block := childBatch 9 1 3088 3264 [data25_4, data25_5]
noncomputable def data26_6 : Block := childBatch 9 1 3028 3264 [data25_5, data25_6]

noncomputable def data27_0 : Block := childBatch 9 1 0 3441 [data26_0, data26_1]
noncomputable def data27_1 : Block := childBatch 9 1 114 3442 [data26_1, data26_2]
noncomputable def data27_2 : Block := childBatch 9 1 129 3442 [data26_2, data26_3]
noncomputable def data27_3 : Block := childBatch 9 1 27 3441 [data26_3]
noncomputable def data27_4 : Block := childBatch 9 1 3468 3442 [data26_3, data26_4]
noncomputable def data27_5 : Block := childBatch 9 1 3420 3442 [data26_4, data26_5]
noncomputable def data27_6 : Block := childBatch 9 1 3386 3442 [data26_5, data26_6]

noncomputable def data28_0 : Block := childBatch 9 1 0 3171 [data27_0]
noncomputable def data28_1 : Block := childBatch 9 1 3171 3172 [data27_0, data27_1]
noncomputable def data28_2 : Block := childBatch 9 1 3110 3171 [data27_1, data27_2]
noncomputable def data28_3 : Block := childBatch 9 1 2734 3172 [data27_2, data27_3]
noncomputable def data28_4 : Block := childBatch 9 1 2183 3171 [data27_3, data27_4]
noncomputable def data28_5 : Block := childBatch 9 1 1649 3172 [data27_4, data27_5]
noncomputable def data28_6 : Block := childBatch 9 1 1015 3171 [data27_5, data27_6]
noncomputable def data28_7 : Block := childBatch 9 1 350 3172 [data27_6]

noncomputable def data29_0 : Block := childBatch 9 1 0 3175 [data28_0]
noncomputable def data29_1 : Block := childBatch 9 1 3175 3175 [data28_0, data28_1, data28_2]
noncomputable def data29_2 : Block := childBatch 9 1 173 3175 [data28_2, data28_3]
noncomputable def data29_3 : Block := childBatch 9 1 121 3175 [data28_3, data28_4]
noncomputable def data29_4 : Block := childBatch 9 1 162 3175 [data28_4, data28_5]
noncomputable def data29_5 : Block := childBatch 9 1 218 3175 [data28_5, data28_6]
noncomputable def data29_6 : Block := childBatch 9 1 100 3175 [data28_6]
noncomputable def data29_7 : Block := childBatch 9 1 3275 3175 [data28_6, data28_7]

noncomputable def data30_0 : Block := childBatch 9 1 0 3359 [data29_0, data29_1]
noncomputable def data30_1 : Block := childBatch 9 1 474 3360 [data29_1, data29_2]
noncomputable def data30_2 : Block := childBatch 9 1 905 3360 [data29_2, data29_3]
noncomputable def data30_3 : Block := childBatch 9 1 1241 3359 [data29_3, data29_4]
noncomputable def data30_4 : Block := childBatch 9 1 1742 3360 [data29_4, data29_5]
noncomputable def data30_5 : Block := childBatch 9 1 2199 3360 [data29_5, data29_6]
noncomputable def data30_6 : Block := childBatch 9 1 2454 3360 [data29_6, data29_7]

noncomputable def data31_0 : Block := childBatch 9 1 0 3205 [data30_0, data30_1]
noncomputable def data31_1 : Block := childBatch 9 1 706 3205 [data30_1, data30_2]
noncomputable def data31_2 : Block := childBatch 9 1 938 3206 [data30_2, data30_3]
noncomputable def data31_3 : Block := childBatch 9 1 1385 3205 [data30_3, data30_4]
noncomputable def data31_4 : Block := childBatch 9 1 1988 3205 [data30_4, data30_5]
noncomputable def data31_5 : Block := childBatch 9 1 2403 3206 [data30_5, data30_6]

noncomputable def data32_0 : Block := childBatch 9 1 0 2918 [data31_0, data31_1]
noncomputable def data32_1 : Block := childBatch 9 1 191 2919 [data31_1, data31_2]
noncomputable def data32_2 : Block := childBatch 9 1 351 2918 [data31_2, data31_3]
noncomputable def data32_3 : Block := childBatch 9 1 979 2919 [data31_3, data31_4]
noncomputable def data32_4 : Block := childBatch 9 1 1748 2919 [data31_4, data31_5]

noncomputable def data33_0 : Block := childBatch 9 1 0 3315 [data32_0, data32_1]
noncomputable def data33_1 : Block := childBatch 9 1 1230 3315 [data32_1, data32_2, data32_3]
noncomputable def data33_2 : Block := childBatch 9 1 504 3315 [data32_3, data32_4]

noncomputable def data34_0 : Block := childBatch 9 1 0 3238 [data33_0, data33_1]
noncomputable def data34_1 : Block := childBatch 9 1 824 3239 [data33_1, data33_2]

noncomputable def data35_0 : Block := childBatch 9 1 0 2039 [data34_0]
noncomputable def data35_1 : Block := childBatch 9 1 2039 2040 [data34_0, data34_1]

noncomputable def data36_0 : Block := childBatch 9 1 0 2309 [data35_0, data35_1]

noncomputable def data37_0 : Block := childBatch 9 1 0 1126 [data36_0]

noncomputable def data38_0 : Block := childBatch 9 1 0 352 [data37_0]

noncomputable def data39_0 : Block := childBatch 9 1 0 96 [data38_0]

noncomputable def data40_0 : Block := childBatch 9 1 0 39 [data39_0]

noncomputable def data41_0 : Block := childBatch 9 1 0 18 [data40_0]

noncomputable def data42_0 : Block := childBatch 9 1 0 2 [data41_0]

