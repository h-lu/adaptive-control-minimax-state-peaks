module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S036
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 6038 1041 [Edge16.data19_5, Edge16.data19_6]

noncomputable def data1_0 : Block := childBatch 16 0 0 1438 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1990 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2383 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2809 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3624 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2651 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2651 2651 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3890 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 25 3890 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3579 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3579 3579 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1815 3580 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3359 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3359 3359 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2403 3359 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1283 3360 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3743 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 198 3744 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 253 3744 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 214 3744 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3591 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 177 3591 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 323 3591 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 198 3592 [data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3889 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 907 3889 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 1768 3890 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3439 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3439 3440 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3311 3440 [data12_1, data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3686 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 77 3686 [data13_1, data13_2]
noncomputable def data14_2 : Block := childBatch 16 0 100 3687 [data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 4011 [data14_0, data14_1]
noncomputable def data15_1 : Block := childBatch 16 0 133 4011 [data14_1, data14_2]
noncomputable def data15_2 : Block := childBatch 16 0 75 4011 [data14_2]

noncomputable def data16_0 : Block := childBatch 16 0 0 3181 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3181 3182 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2415 3181 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 1218 3182 [data15_2]

noncomputable def data17_0 : Block := childBatch 16 0 0 3347 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 310 3347 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 378 3347 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 269 3347 [data16_3]

noncomputable def data18_0 : Block := childBatch 16 0 0 3803 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 1066 3804 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 2165 3804 [data17_2, data17_3]

noncomputable def data19_0 : Block := childBatch 16 0 0 3833 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1580 3834 [data18_1, data18_2]

noncomputable def data20_0 : Block := childBatch 16 0 0 2867 [data19_0, data19_1]

noncomputable def data21_0 : Block := childBatch 16 0 0 1186 [data20_0]

noncomputable def data22_0 : Block := childBatch 16 0 0 866 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 917 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 990 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 1068 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 905 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 467 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 33 [data27_0]

