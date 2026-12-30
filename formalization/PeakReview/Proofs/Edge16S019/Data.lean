module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S019
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1295 1041 [Edge16.data19_3]

noncomputable def data1_0 : Block := childBatch 16 0 0 1629 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2317 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2780 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3182 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3917 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2813 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2813 2813 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3991 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 7 3991 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3506 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3506 3506 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1803 3506 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3112 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3112 3112 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2163 3112 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1071 3112 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3143 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 224 3143 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 286 3143 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 190 3144 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3693 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 999 3694 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 1962 3694 [data10_2, data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3348 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3348 3348 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3161 3349 [data11_1, data11_2]

noncomputable def data13_0 : Block := childBatch 16 0 0 3764 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3764 3764 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3763 3764 [data12_1, data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3336 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3336 3336 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2447 3336 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1245 3336 [data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 3865 [data14_0, data14_1]
noncomputable def data15_1 : Block := childBatch 16 0 310 3865 [data14_1, data14_2]
noncomputable def data15_2 : Block := childBatch 16 0 342 3865 [data14_2, data14_3]
noncomputable def data15_3 : Block := childBatch 16 0 269 3866 [data14_3]

noncomputable def data16_0 : Block := childBatch 16 0 0 3576 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3576 3577 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2889 3576 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2122 3577 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 1148 3577 [data15_3]

noncomputable def data17_0 : Block := childBatch 16 0 0 3406 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 136 3407 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 406 3406 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 441 3407 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 316 3407 [data16_4]

noncomputable def data18_0 : Block := childBatch 16 0 0 3707 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 1082 3707 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1995 3707 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2679 3708 [data17_3, data17_4]

noncomputable def data19_0 : Block := childBatch 16 0 0 3821 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1057 3821 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1962 3821 [data18_2, data18_3]

noncomputable def data20_0 : Block := childBatch 16 0 0 3929 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1114 3930 [data19_1, data19_2]

noncomputable def data21_0 : Block := childBatch 16 0 0 2242 [data20_0]
noncomputable def data21_1 : Block := childBatch 16 0 2242 2242 [data20_0, data20_1]

noncomputable def data22_0 : Block := childBatch 16 0 0 2826 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 1538 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 383 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 100 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 37 [data25_0]

