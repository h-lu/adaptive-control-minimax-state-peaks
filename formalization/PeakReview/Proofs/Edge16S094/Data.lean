module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S094
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1515 1042 [Edge16.data19_15]

noncomputable def data1_0 : Block := childBatch 16 0 0 1525 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2123 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2710 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3070 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3552 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2311 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2311 2312 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3183 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3183 3184 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 2790 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 2790 2790 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1364 2790 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3410 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 20 3410 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 97 3410 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3631 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 107 3631 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 89 3632 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3300 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 106 3300 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 87 3300 [data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 2997 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 101 2997 [data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3098 2998 [data11_1, data11_2]

noncomputable def data13_0 : Block := childBatch 16 0 0 3035 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 127 3036 [data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3163 3036 [data12_1, data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3377 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 129 3377 [data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3506 3378 [data13_1, data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 3987 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3987 3988 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3818 3988 [data14_1, data14_2]

noncomputable def data16_0 : Block := childBatch 16 0 0 3783 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3783 3784 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2235 3784 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 703 3784 [data15_2]

noncomputable def data17_0 : Block := childBatch 16 0 0 3854 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3854 3855 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 2614 3854 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 1465 3855 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 497 3855 [data16_3]

noncomputable def data18_0 : Block := childBatch 16 0 0 3961 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3961 3962 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 16 0 2836 3962 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 16 0 1898 3961 [data17_2, data17_3]
noncomputable def data18_4 : Block := childBatch 16 0 931 3962 [data17_3, data17_4]
noncomputable def data18_5 : Block := childBatch 16 0 313 3962 [data17_4]

noncomputable def data19_0 : Block := childBatch 16 0 0 3679 [data18_0]
noncomputable def data19_1 : Block := childBatch 16 0 3679 3679 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 16 0 2896 3680 [data18_1, data18_2]
noncomputable def data19_3 : Block := childBatch 16 0 2054 3679 [data18_2, data18_3]
noncomputable def data19_4 : Block := childBatch 16 0 1331 3680 [data18_3, data18_4]
noncomputable def data19_5 : Block := childBatch 16 0 553 3679 [data18_4]
noncomputable def data19_6 : Block := childBatch 16 0 4232 3680 [data18_4, data18_5]

noncomputable def data20_0 : Block := childBatch 16 0 0 3785 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 614 3785 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 1047 3786 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 1518 3785 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 2020 3785 [data19_4, data19_5]
noncomputable def data20_5 : Block := childBatch 16 0 2526 3786 [data19_5, data19_6]

noncomputable def data21_0 : Block := childBatch 16 0 0 3848 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1182 3848 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 2371 3848 [data20_2, data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 16 0 1034 3848 [data20_4, data20_5]

noncomputable def data22_0 : Block := childBatch 16 0 0 2809 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 737 2809 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 16 0 1416 2810 [data21_2, data21_3]

noncomputable def data23_0 : Block := childBatch 16 0 0 3083 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1220 3083 [data22_1, data22_2]

noncomputable def data24_0 : Block := childBatch 16 0 0 3053 [data23_0]
noncomputable def data24_1 : Block := childBatch 16 0 3053 3053 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 3026 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 16 0 146 3026 [data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 2508 [data25_0, data25_1]
noncomputable def data26_1 : Block := childBatch 16 0 361 2509 [data25_1]

noncomputable def data27_0 : Block := childBatch 16 0 0 3952 [data26_0, data26_1]

noncomputable def data28_0 : Block := childBatch 16 0 0 2616 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 1332 [data28_0]

noncomputable def data30_0 : Block := childBatch 16 0 0 351 [data29_0]

noncomputable def data31_0 : Block := childBatch 16 0 0 49 [data30_0]

noncomputable def data32_0 : Block := childBatch 16 0 0 1 [data31_0]

