module

public import PeakReview.Proofs.LaneSweep
import PeakInputs

/-! Candidate integer cells for terminal root 10. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press10
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := contractedRoot 10

noncomputable def data1_0 : Block := childBatch 10 0 0 2 [data0_0]

noncomputable def data2_0 : Block := childBatch 10 0 0 4 [data1_0]

noncomputable def data3_0 : Block := childBatch 10 0 0 8 [data2_0]

noncomputable def data4_0 : Block := childBatch 10 0 0 16 [data3_0]

noncomputable def data5_0 : Block := childBatch 10 0 0 32 [data4_0]

noncomputable def data6_0 : Block := childBatch 10 0 0 57 [data5_0]

noncomputable def data7_0 : Block := childBatch 10 0 0 104 [data6_0]

noncomputable def data8_0 : Block := childBatch 10 0 0 172 [data7_0]

noncomputable def data9_0 : Block := childBatch 10 0 0 299 [data8_0]

noncomputable def data10_0 : Block := childBatch 10 0 0 529 [data9_0]

noncomputable def data11_0 : Block := childBatch 10 0 0 965 [data10_0]

noncomputable def data12_0 : Block := childBatch 10 0 0 1699 [data11_0]

noncomputable def data13_0 : Block := childBatch 10 0 0 2962 [data12_0]

noncomputable def data14_0 : Block := childBatch 10 0 0 2514 [data13_0]
noncomputable def data14_1 : Block := childBatch 10 0 2514 2514 [data13_0]

noncomputable def data15_0 : Block := childBatch 10 0 0 2830 [data14_0]
noncomputable def data15_1 : Block := childBatch 10 0 2830 2830 [data14_0, data14_1]

noncomputable def data16_0 : Block := childBatch 10 0 0 2312 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 10 0 59 2313 [data15_1]

noncomputable def data17_0 : Block := childBatch 10 0 0 3308 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 10 0 1 3308 [data16_1]

noncomputable def data18_0 : Block := childBatch 10 0 0 3393 [data17_0]
noncomputable def data18_1 : Block := childBatch 10 0 3393 3393 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 10 0 1632 3393 [data17_1]

noncomputable def data19_0 : Block := childBatch 10 0 0 3633 [data18_0]
noncomputable def data19_1 : Block := childBatch 10 0 3633 3633 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 10 0 2317 3633 [data18_1, data18_2]
noncomputable def data19_3 : Block := childBatch 10 0 1032 3634 [data18_2]

noncomputable def data20_0 : Block := childBatch 10 0 0 3884 [data19_0]
noncomputable def data20_1 : Block := childBatch 10 0 3884 3884 [data19_0, data19_1]
noncomputable def data20_2 : Block := childBatch 10 0 2963 3884 [data19_1, data19_2]
noncomputable def data20_3 : Block := childBatch 10 0 1977 3884 [data19_2, data19_3]
noncomputable def data20_4 : Block := childBatch 10 0 989 3884 [data19_3]

noncomputable def data21_0 : Block := childBatch 10 0 0 3783 [data20_0]
noncomputable def data21_1 : Block := childBatch 10 0 3783 3783 [data20_0, data20_1]
noncomputable def data21_2 : Block := childBatch 10 0 3473 3783 [data20_1, data20_2]
noncomputable def data21_3 : Block := childBatch 10 0 3409 3783 [data20_2, data20_3]
noncomputable def data21_4 : Block := childBatch 10 0 3419 3783 [data20_3, data20_4]

noncomputable def data22_0 : Block := childBatch 10 0 0 3630 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 10 0 712 3630 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 10 0 1417 3630 [data21_2, data21_3]
noncomputable def data22_3 : Block := childBatch 10 0 2160 3630 [data21_3, data21_4]

noncomputable def data23_0 : Block := childBatch 10 0 0 3756 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 10 0 1046 3757 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 10 0 1972 3757 [data22_2, data22_3]

noncomputable def data24_0 : Block := childBatch 10 0 0 3310 [data23_0]
noncomputable def data24_1 : Block := childBatch 10 0 3310 3311 [data23_0, data23_1]
noncomputable def data24_2 : Block := childBatch 10 0 3199 3311 [data23_1, data23_2]

noncomputable def data25_0 : Block := childBatch 10 0 0 3708 [data24_0]
noncomputable def data25_1 : Block := childBatch 10 0 3708 3708 [data24_0, data24_1]
noncomputable def data25_2 : Block := childBatch 10 0 3459 3708 [data24_1, data24_2]

noncomputable def data26_0 : Block := childBatch 10 0 0 3604 [data25_0]
noncomputable def data26_1 : Block := childBatch 10 0 3604 3605 [data25_0, data25_1]
noncomputable def data26_2 : Block := childBatch 10 0 2054 3605 [data25_1, data25_2]
noncomputable def data26_3 : Block := childBatch 10 0 788 3605 [data25_2]

noncomputable def data27_0 : Block := childBatch 10 0 0 3618 [data26_0]
noncomputable def data27_1 : Block := childBatch 10 0 3618 3618 [data26_0, data26_1]
noncomputable def data27_2 : Block := childBatch 10 0 2614 3618 [data26_1, data26_2]
noncomputable def data27_3 : Block := childBatch 10 0 1599 3618 [data26_2, data26_3]
noncomputable def data27_4 : Block := childBatch 10 0 738 3619 [data26_3]

noncomputable def data28_0 : Block := childBatch 10 0 0 4012 [data27_0]
noncomputable def data28_1 : Block := childBatch 10 0 4012 4012 [data27_0, data27_1]
noncomputable def data28_2 : Block := childBatch 10 0 3834 4013 [data27_1, data27_2]
noncomputable def data28_3 : Block := childBatch 10 0 3618 4012 [data27_2, data27_3]
noncomputable def data28_4 : Block := childBatch 10 0 3599 4013 [data27_3, data27_4]

noncomputable def data29_0 : Block := childBatch 10 0 0 3842 [data28_0]
noncomputable def data29_1 : Block := childBatch 10 0 3842 3843 [data28_0, data28_1]
noncomputable def data29_2 : Block := childBatch 10 0 3402 3843 [data28_1, data28_2]
noncomputable def data29_3 : Block := childBatch 10 0 3039 3843 [data28_2, data28_3]
noncomputable def data29_4 : Block := childBatch 10 0 2985 3843 [data28_3, data28_4]

noncomputable def data30_0 : Block := childBatch 10 0 0 3322 [data29_0]
noncomputable def data30_1 : Block := childBatch 10 0 3322 3322 [data29_0, data29_1]
noncomputable def data30_2 : Block := childBatch 10 0 2834 3322 [data29_1, data29_2]
noncomputable def data30_3 : Block := childBatch 10 0 2516 3322 [data29_2, data29_3]
noncomputable def data30_4 : Block := childBatch 10 0 2411 3323 [data29_3, data29_4]

noncomputable def data31_0 : Block := childBatch 10 0 0 3150 [data30_0, data30_1]
noncomputable def data31_1 : Block := childBatch 10 0 502 3151 [data30_1, data30_2]
noncomputable def data31_2 : Block := childBatch 10 0 889 3151 [data30_2, data30_3]
noncomputable def data31_3 : Block := childBatch 10 0 1418 3151 [data30_3, data30_4]

noncomputable def data32_0 : Block := childBatch 10 0 0 3007 [data31_0, data31_1]
noncomputable def data32_1 : Block := childBatch 10 0 580 3007 [data31_1, data31_2]
noncomputable def data32_2 : Block := childBatch 10 0 1167 3007 [data31_2, data31_3]

noncomputable def data33_0 : Block := childBatch 10 0 0 3424 [data32_0, data32_1]
noncomputable def data33_1 : Block := childBatch 10 0 900 3424 [data32_1, data32_2]

noncomputable def data34_0 : Block := childBatch 10 0 0 3062 [data33_0]
noncomputable def data34_1 : Block := childBatch 10 0 3062 3062 [data33_0, data33_1]

noncomputable def data35_0 : Block := childBatch 10 0 0 2768 [data34_0]
noncomputable def data35_1 : Block := childBatch 10 0 2768 2769 [data34_0, data34_1]

noncomputable def data36_0 : Block := childBatch 10 0 0 3773 [data35_0, data35_1]

noncomputable def data37_0 : Block := childBatch 10 0 0 1547 [data36_0]

noncomputable def data38_0 : Block := childBatch 10 0 0 258 [data37_0]

noncomputable def data39_0 : Block := childBatch 10 0 0 7 [data38_0]

