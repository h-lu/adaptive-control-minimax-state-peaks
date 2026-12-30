module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S091
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4978 1042 [Edge16.data19_14]

noncomputable def data1_0 : Block := childBatch 16 0 0 1597 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2140 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2551 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2803 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3353 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2342 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2342 2342 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3384 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 17 3384 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3063 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3063 3064 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1643 3064 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3880 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 67 3881 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 98 3881 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3155 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3155 3155 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2473 3155 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 1347 3155 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3024 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 258 3025 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 286 3024 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 180 3025 [data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3553 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 695 3553 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 1438 3554 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 4003 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 4003 4004 [data12_0, data12_1, data12_2]
noncomputable def data13_2 : Block := childBatch 16 0 1 4004 [data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3548 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3548 3548 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2320 3548 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1215 3548 [data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 3360 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3360 3360 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2603 3361 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1740 3360 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 853 3361 [data14_3]

noncomputable def data16_0 : Block := childBatch 16 0 0 3692 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 296 3693 [data15_1, data15_2]
noncomputable def data16_2 : Block := childBatch 16 0 459 3693 [data15_2, data15_3]
noncomputable def data16_3 : Block := childBatch 16 0 406 3693 [data15_3, data15_4]
noncomputable def data16_4 : Block := childBatch 16 0 330 3693 [data15_4]

noncomputable def data17_0 : Block := childBatch 16 0 0 3935 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 422 3936 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 608 3935 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 460 3936 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 268 3936 [data16_4]

noncomputable def data18_0 : Block := childBatch 16 0 0 3831 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 469 3832 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 554 3831 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 327 3832 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 242 3832 [data17_4]

noncomputable def data19_0 : Block := childBatch 16 0 0 3406 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 363 3407 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 241 3406 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 8 3407 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 53 3407 [data18_4]

noncomputable def data20_0 : Block := childBatch 16 0 0 3275 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 580 3275 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 1019 3275 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 1634 3275 [data19_3, data19_4]

noncomputable def data21_0 : Block := childBatch 16 0 0 3366 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 764 3366 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1514 3367 [data20_2, data20_3]

noncomputable def data22_0 : Block := childBatch 16 0 0 3749 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1225 3749 [data21_1, data21_2]

noncomputable def data23_0 : Block := childBatch 16 0 0 2606 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 138 2607 [data22_1]

noncomputable def data24_0 : Block := childBatch 16 0 0 3509 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 2298 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 1094 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 169 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 3 [data27_0]

