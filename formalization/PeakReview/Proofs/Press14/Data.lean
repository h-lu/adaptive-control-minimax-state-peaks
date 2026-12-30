module

public import PeakReview.Proofs.LaneSweep
import PeakInputs

/-! Candidate integer cells for terminal root 14. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press14
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := contractedRoot 14

noncomputable def data1_0 : Block := childBatch 14 0 0 2 [data0_0]

noncomputable def data2_0 : Block := childBatch 14 0 0 4 [data1_0]

noncomputable def data3_0 : Block := childBatch 14 0 0 8 [data2_0]

noncomputable def data4_0 : Block := childBatch 14 0 0 16 [data3_0]

noncomputable def data5_0 : Block := childBatch 14 0 0 16 [data4_0]

noncomputable def data6_0 : Block := childBatch 14 0 0 9 [data5_0]

noncomputable def data7_0 : Block := childBatch 14 0 0 17 [data6_0]

noncomputable def data8_0 : Block := childBatch 14 0 0 25 [data7_0]

noncomputable def data9_0 : Block := childBatch 14 0 0 40 [data8_0]

noncomputable def data10_0 : Block := childBatch 14 0 0 54 [data9_0]

noncomputable def data11_0 : Block := childBatch 14 0 0 80 [data10_0]

noncomputable def data12_0 : Block := childBatch 14 0 0 135 [data11_0]

noncomputable def data13_0 : Block := childBatch 14 0 0 166 [data12_0]

noncomputable def data14_0 : Block := childBatch 14 0 0 249 [data13_0]

noncomputable def data15_0 : Block := childBatch 14 0 0 459 [data14_0]

noncomputable def data16_0 : Block := childBatch 14 0 0 753 [data15_0]

noncomputable def data17_0 : Block := childBatch 14 0 0 1198 [data16_0]

noncomputable def data18_0 : Block := childBatch 14 0 0 1989 [data17_0]

noncomputable def data19_0 : Block := childBatch 14 0 0 3243 [data18_0]

noncomputable def data20_0 : Block := childBatch 14 0 0 2249 [data19_0]
noncomputable def data20_1 : Block := childBatch 14 0 2249 2250 [data19_0]

noncomputable def data21_0 : Block := childBatch 14 0 0 3011 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 14 0 32 3012 [data20_1]

noncomputable def data22_0 : Block := childBatch 14 0 0 3806 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 14 0 20 3806 [data21_1]

noncomputable def data23_0 : Block := childBatch 14 0 0 2885 [data22_0]
noncomputable def data23_1 : Block := childBatch 14 0 2885 2885 [data22_0, data22_1]
noncomputable def data23_2 : Block := childBatch 14 0 1458 2886 [data22_1]

noncomputable def data24_0 : Block := childBatch 14 0 0 3234 [data23_0]
noncomputable def data24_1 : Block := childBatch 14 0 3234 3234 [data23_0, data23_1]
noncomputable def data24_2 : Block := childBatch 14 0 3176 3235 [data23_1, data23_2]

noncomputable def data25_0 : Block := childBatch 14 0 0 3969 [data24_0]
noncomputable def data25_1 : Block := childBatch 14 0 3969 3969 [data24_0, data24_1]
noncomputable def data25_2 : Block := childBatch 14 0 3922 3969 [data24_1, data24_2]

noncomputable def data26_0 : Block := childBatch 14 0 0 3962 [data25_0]
noncomputable def data26_1 : Block := childBatch 14 0 3962 3963 [data25_0, data25_1]
noncomputable def data26_2 : Block := childBatch 14 0 2475 3963 [data25_1, data25_2]
noncomputable def data26_3 : Block := childBatch 14 0 1219 3963 [data25_2]

noncomputable def data27_0 : Block := childBatch 14 0 0 3424 [data26_0]
noncomputable def data27_1 : Block := childBatch 14 0 3424 3425 [data26_0, data26_1]
noncomputable def data27_2 : Block := childBatch 14 0 1624 3425 [data26_1]
noncomputable def data27_3 : Block := childBatch 14 0 5049 3424 [data26_1, data26_2]
noncomputable def data27_4 : Block := childBatch 14 0 3364 3425 [data26_2, data26_3]
noncomputable def data27_5 : Block := childBatch 14 0 1628 3425 [data26_3]

noncomputable def data28_0 : Block := childBatch 14 0 0 4014 [data27_0]
noncomputable def data28_1 : Block := childBatch 14 0 4014 4015 [data27_0, data27_1]
noncomputable def data28_2 : Block := childBatch 14 0 3986 4015 [data27_1, data27_2]
noncomputable def data28_3 : Block := childBatch 14 0 3923 4015 [data27_2, data27_3]
noncomputable def data28_4 : Block := childBatch 14 0 3950 4015 [data27_3, data27_4]
noncomputable def data28_5 : Block := childBatch 14 0 3931 4015 [data27_4, data27_5]

noncomputable def data29_0 : Block := childBatch 14 0 0 3752 [data28_0]
noncomputable def data29_1 : Block := childBatch 14 0 3752 3753 [data28_0, data28_1]
noncomputable def data29_2 : Block := childBatch 14 0 2846 3752 [data28_1, data28_2]
noncomputable def data29_3 : Block := childBatch 14 0 2103 3753 [data28_2, data28_3]
noncomputable def data29_4 : Block := childBatch 14 0 1658 3752 [data28_3, data28_4]
noncomputable def data29_5 : Block := childBatch 14 0 997 3753 [data28_4, data28_5]
noncomputable def data29_6 : Block := childBatch 14 0 407 3753 [data28_5]

noncomputable def data30_0 : Block := childBatch 14 0 0 3804 [data29_0]
noncomputable def data30_1 : Block := childBatch 14 0 3804 3804 [data29_0, data29_1]
noncomputable def data30_2 : Block := childBatch 14 0 3444 3804 [data29_1, data29_2]
noncomputable def data30_3 : Block := childBatch 14 0 3296 3805 [data29_2, data29_3]
noncomputable def data30_4 : Block := childBatch 14 0 3253 3804 [data29_3, data29_4]
noncomputable def data30_5 : Block := childBatch 14 0 3360 3804 [data29_4, data29_5]
noncomputable def data30_6 : Block := childBatch 14 0 3475 3805 [data29_5, data29_6]

noncomputable def data31_0 : Block := childBatch 14 0 0 4012 [data30_0, data30_1]
noncomputable def data31_1 : Block := childBatch 14 0 330 4012 [data30_1, data30_2]
noncomputable def data31_2 : Block := childBatch 14 0 827 4012 [data30_2, data30_3]
noncomputable def data31_3 : Block := childBatch 14 0 1438 4012 [data30_3, data30_4]
noncomputable def data31_4 : Block := childBatch 14 0 2091 4012 [data30_4, data30_5]
noncomputable def data31_5 : Block := childBatch 14 0 2661 4012 [data30_5, data30_6]

noncomputable def data32_0 : Block := childBatch 14 0 0 3995 [data31_0, data31_1]
noncomputable def data32_1 : Block := childBatch 14 0 449 3995 [data31_1, data31_2]
noncomputable def data32_2 : Block := childBatch 14 0 1053 3996 [data31_2, data31_3]
noncomputable def data32_3 : Block := childBatch 14 0 1539 3995 [data31_3, data31_4]
noncomputable def data32_4 : Block := childBatch 14 0 2066 3996 [data31_4, data31_5]

noncomputable def data33_0 : Block := childBatch 14 0 0 3532 [data32_0]
noncomputable def data33_1 : Block := childBatch 14 0 3532 3533 [data32_0, data32_1]
noncomputable def data33_2 : Block := childBatch 14 0 3345 3533 [data32_1, data32_2]
noncomputable def data33_3 : Block := childBatch 14 0 3085 3533 [data32_2, data32_3]
noncomputable def data33_4 : Block := childBatch 14 0 2852 3533 [data32_3, data32_4]

noncomputable def data34_0 : Block := childBatch 14 0 0 3422 [data33_0]
noncomputable def data34_1 : Block := childBatch 14 0 3422 3422 [data33_0, data33_1]
noncomputable def data34_2 : Block := childBatch 14 0 3367 3423 [data33_1, data33_2]
noncomputable def data34_3 : Block := childBatch 14 0 3052 3422 [data33_2, data33_3]
noncomputable def data34_4 : Block := childBatch 14 0 2775 3423 [data33_3, data33_4]

noncomputable def data35_0 : Block := childBatch 14 0 0 4084 [data34_0, data34_1]
noncomputable def data35_1 : Block := childBatch 14 0 700 4084 [data34_1, data34_2]
noncomputable def data35_2 : Block := childBatch 14 0 1313 4084 [data34_2, data34_3]
noncomputable def data35_3 : Block := childBatch 14 0 1975 4084 [data34_3, data34_4]

noncomputable def data36_0 : Block := childBatch 14 0 0 3203 [data35_0, data35_1]
noncomputable def data36_1 : Block := childBatch 14 0 175 3203 [data35_1]
noncomputable def data36_2 : Block := childBatch 14 0 3378 3203 [data35_1, data35_2]
noncomputable def data36_3 : Block := childBatch 14 0 3140 3203 [data35_2, data35_3]

noncomputable def data37_0 : Block := childBatch 14 0 0 3029 [data36_0, data36_1]
noncomputable def data37_1 : Block := childBatch 14 0 782 3029 [data36_1, data36_2]
noncomputable def data37_2 : Block := childBatch 14 0 1265 3029 [data36_2, data36_3]

noncomputable def data38_0 : Block := childBatch 14 0 0 2279 [data37_0, data37_1]
noncomputable def data38_1 : Block := childBatch 14 0 878 2279 [data37_1, data37_2]

noncomputable def data39_0 : Block := childBatch 14 0 0 1125 [data38_0, data38_1]

noncomputable def data40_0 : Block := childBatch 14 0 0 24 [data39_0]

