module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S066
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 5382 1041 [Edge16.data19_10]

noncomputable def data1_0 : Block := childBatch 16 0 0 1475 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1879 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2415 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3043 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2126 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2126 2126 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3125 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3125 3125 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3159 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3159 3159 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1650 3160 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3457 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3457 3457 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2340 3457 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1224 3457 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3768 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3768 3768 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2852 3769 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1911 3768 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 951 3769 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3695 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3695 3695 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 3196 3695 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 2660 3695 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 1916 3695 [data9_3, data9_4]
noncomputable def data10_5 : Block := childBatch 16 0 1077 3696 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3761 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3761 3761 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3633 3761 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3598 3761 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3588 3761 [data10_3, data10_4]
noncomputable def data11_5 : Block := childBatch 16 0 3514 3762 [data10_4, data10_5]

noncomputable def data12_0 : Block := childBatch 16 0 0 3513 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 98 3513 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 86 3513 [data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3599 3513 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3509 3513 [data11_3, data11_4]
noncomputable def data12_5 : Block := childBatch 16 0 3499 3513 [data11_4, data11_5]

noncomputable def data13_0 : Block := childBatch 16 0 0 3619 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 261 3619 [data12_1, data12_2]
noncomputable def data13_2 : Block := childBatch 16 0 386 3620 [data12_2, data12_3]
noncomputable def data13_3 : Block := childBatch 16 0 288 3619 [data12_3, data12_4]
noncomputable def data13_4 : Block := childBatch 16 0 165 3619 [data12_4, data12_5]
noncomputable def data13_5 : Block := childBatch 16 0 77 3620 [data12_5]

noncomputable def data14_0 : Block := childBatch 16 0 0 4022 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 4022 4023 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3888 4022 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 3714 4023 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 3660 4022 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 3657 4023 [data13_4, data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3627 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3627 3628 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2305 3628 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1029 3628 [data14_2]
noncomputable def data15_4 : Block := childBatch 16 0 4657 3627 [data14_2, data14_3]
noncomputable def data15_5 : Block := childBatch 16 0 3332 3628 [data14_3, data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 2121 3628 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 995 3628 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3741 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3741 3741 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3453 3741 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3069 3741 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2756 3742 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2254 3741 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1684 3741 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 1103 3741 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 593 3742 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3651 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3651 3652 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3591 3652 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3488 3651 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 3207 3652 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 2758 3652 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 2249 3651 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 1737 3652 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 1124 3652 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 546 3652 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3807 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 913 3808 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1505 3808 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 1943 3807 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2204 3808 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 2381 3808 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 2543 3807 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 2787 3808 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 3118 3808 [data17_8, data17_9]

noncomputable def data19_0 : Block := childBatch 16 0 0 3817 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1044 3817 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1856 3818 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 2544 3817 [data18_3, data18_4, data18_5]
noncomputable def data19_4 : Block := childBatch 16 0 423 3818 [data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 16 0 1269 3817 [data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 1992 3818 [data18_7, data18_8]

noncomputable def data20_0 : Block := childBatch 16 0 0 3321 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 748 3321 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 1416 3321 [data19_2, data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 120 3321 [data19_4, data19_5]
noncomputable def data20_4 : Block := childBatch 16 0 1183 3322 [data19_5, data19_6]

noncomputable def data21_0 : Block := childBatch 16 0 0 3513 [data20_0, data20_1, data20_2]
noncomputable def data21_1 : Block := childBatch 16 0 615 3513 [data20_2, data20_3, data20_4]

noncomputable def data22_0 : Block := childBatch 16 0 0 2848 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 853 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 351 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 170 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 59 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 30 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 4 [data27_0]

