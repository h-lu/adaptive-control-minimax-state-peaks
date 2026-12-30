module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S085
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 5412 1042 [Edge16.data19_13]

noncomputable def data1_0 : Block := childBatch 16 0 0 1669 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2212 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2588 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2865 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3359 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2357 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2357 2358 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3463 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 37 3463 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3280 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3280 3281 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1656 3281 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3312 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3312 3313 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2308 3313 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1277 3313 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3448 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 177 3449 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 252 3448 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 183 3449 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3999 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 1168 3999 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 2216 3999 [data10_2, data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3481 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3481 3481 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3255 3481 [data11_1, data11_2]

noncomputable def data13_0 : Block := childBatch 16 0 0 3686 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 3 3687 [data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3690 3687 [data12_1, data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3213 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3213 3214 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2111 3214 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1104 3214 [data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 3799 [data14_0, data14_1]
noncomputable def data15_1 : Block := childBatch 16 0 188 3800 [data14_1, data14_2]
noncomputable def data15_2 : Block := childBatch 16 0 227 3799 [data14_2, data14_3]
noncomputable def data15_3 : Block := childBatch 16 0 142 3800 [data14_3]

noncomputable def data16_0 : Block := childBatch 16 0 0 3275 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3275 3275 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2829 3276 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2141 3275 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 1148 3276 [data15_3]

noncomputable def data17_0 : Block := childBatch 16 0 0 3365 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 229 3365 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 538 3365 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 486 3365 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 260 3365 [data16_4]

noncomputable def data18_0 : Block := childBatch 16 0 0 3899 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 1239 3900 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 2220 3899 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2816 3900 [data17_3, data17_4]

noncomputable def data19_0 : Block := childBatch 16 0 0 4026 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1346 4027 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 2410 4027 [data18_2, data18_3]

noncomputable def data20_0 : Block := childBatch 16 0 0 3234 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1254 3234 [data19_1, data19_2]

noncomputable def data21_0 : Block := childBatch 16 0 0 2192 [data20_0, data20_1]

noncomputable def data22_0 : Block := childBatch 16 0 0 713 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 239 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 56 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 4 [data24_0]

