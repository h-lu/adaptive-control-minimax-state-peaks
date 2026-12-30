module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S073
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 6098 1042 [Edge16.data19_11, Edge16.data19_12]

noncomputable def data1_0 : Block := childBatch 16 0 0 1561 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2238 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2537 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2810 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3348 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2489 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2489 2489 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3826 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 73 3826 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3776 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3776 3776 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1964 3777 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3880 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3880 3880 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2755 3880 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1425 3880 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3630 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3630 3631 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 3063 3630 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 2256 3631 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 1272 3631 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3751 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 267 3751 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 410 3751 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 381 3751 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 16 0 261 3752 [data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3408 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3408 3408 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3227 3409 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3059 3408 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3006 3409 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3402 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3402 3402 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3275 3402 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 3173 3402 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 3164 3402 [data12_3, data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3442 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3442 3442 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2768 3442 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2065 3442 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1374 3442 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 716 3442 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 3554 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3554 3554 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3045 3554 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2495 3555 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 1972 3554 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1388 3554 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 661 3555 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 4007 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 103 4007 [data15_1, data15_2]
noncomputable def data16_2 : Block := childBatch 16 0 295 4008 [data15_2, data15_3]
noncomputable def data16_3 : Block := childBatch 16 0 377 4007 [data15_3, data15_4]
noncomputable def data16_4 : Block := childBatch 16 0 396 4008 [data15_4, data15_5]
noncomputable def data16_5 : Block := childBatch 16 0 269 4007 [data15_5, data15_6]
noncomputable def data16_6 : Block := childBatch 16 0 220 4008 [data15_6]

noncomputable def data17_0 : Block := childBatch 16 0 0 3905 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3905 3905 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3442 3905 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3107 3906 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 2684 3905 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 2184 3905 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 1594 3905 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 947 3906 [data16_6]

noncomputable def data18_0 : Block := childBatch 16 0 0 3830 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3830 3831 [data17_0, data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 135 3831 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 279 3831 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 300 3831 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 407 3831 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 374 3831 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 301 3831 [data17_7]

noncomputable def data19_0 : Block := childBatch 16 0 0 3544 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 99 3545 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 512 3544 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 1143 3545 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 1852 3544 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 2506 3545 [data18_5, data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 11 3545 [data18_7]

noncomputable def data20_0 : Block := childBatch 16 0 0 3285 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 769 3286 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 1656 3285 [data19_2, data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 528 3286 [data19_4, data19_5]
noncomputable def data20_4 : Block := childBatch 16 0 1564 3286 [data19_5, data19_6]

noncomputable def data21_0 : Block := childBatch 16 0 0 2692 [data20_0, data20_1, data20_2]
noncomputable def data21_1 : Block := childBatch 16 0 427 2692 [data20_2, data20_3, data20_4]

noncomputable def data22_0 : Block := childBatch 16 0 0 826 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 396 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 12 [data23_0]

