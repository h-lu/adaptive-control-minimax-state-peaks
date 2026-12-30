module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S079
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 5912 1041 [Edge16.data19_12, Edge16.data19_13]

noncomputable def data1_0 : Block := childBatch 16 0 0 1558 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2114 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2388 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2815 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3361 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2500 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2500 2500 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3718 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 74 3718 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3536 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3536 3536 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1887 3536 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3320 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3320 3320 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2402 3320 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1285 3321 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3526 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 353 3526 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 425 3526 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 305 3527 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3362 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 387 3362 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 503 3362 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 293 3362 [data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 4028 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 864 4028 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 1859 4028 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3222 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3222 3222 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2029 3222 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 975 3223 [data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3853 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 211 3853 [data13_1, data13_2]
noncomputable def data14_2 : Block := childBatch 16 0 162 3853 [data13_2, data13_3]
noncomputable def data14_3 : Block := childBatch 16 0 97 3854 [data13_3]

noncomputable def data15_0 : Block := childBatch 16 0 0 3491 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3491 3492 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2871 3491 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2039 3492 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 988 3492 [data14_3]

noncomputable def data16_0 : Block := childBatch 16 0 0 3741 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 211 3742 [data15_1, data15_2]
noncomputable def data16_2 : Block := childBatch 16 0 251 3742 [data15_2, data15_3]
noncomputable def data16_3 : Block := childBatch 16 0 159 3742 [data15_3, data15_4]
noncomputable def data16_4 : Block := childBatch 16 0 56 3742 [data15_4]

noncomputable def data17_0 : Block := childBatch 16 0 0 3674 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 401 3674 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 504 3674 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 316 3674 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 277 3675 [data16_4]

noncomputable def data18_0 : Block := childBatch 16 0 0 3896 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 1086 3896 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1929 3896 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2491 3896 [data17_3, data17_4]

noncomputable def data19_0 : Block := childBatch 16 0 0 3678 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1798 3678 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 2535 3679 [data18_2, data18_3]

noncomputable def data20_0 : Block := childBatch 16 0 0 3899 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1537 3899 [data19_1, data19_2]

noncomputable def data21_0 : Block := childBatch 16 0 0 2578 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 133 2579 [data20_1]

noncomputable def data22_0 : Block := childBatch 16 0 0 2108 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 899 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 390 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 124 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 46 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 12 [data26_0]

