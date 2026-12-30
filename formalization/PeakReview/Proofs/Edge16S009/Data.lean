module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3129 1041 [Edge16.data19_1]

noncomputable def data1_0 : Block := childBatch 16 0 0 1468 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1885 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2303 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2688 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3926 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3082 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3082 3083 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3107 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3107 3107 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1531 3108 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3293 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3293 3294 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2175 3293 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1063 3294 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3261 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3261 3261 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2440 3261 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1572 3261 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 759 3261 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3412 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 64 3413 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 89 3412 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 82 3413 [data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 3495 3413 [data9_3, data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3948 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 927 3949 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 1865 3948 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 2544 3949 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3877 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 97 3878 [data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3975 3878 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3867 3878 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3806 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3806 3806 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2934 3806 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 1922 3806 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 869 3806 [data12_3]

noncomputable def data14_0 : Block := childBatch 16 0 0 3979 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3979 3979 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3322 3979 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2556 3979 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1673 3979 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 754 3980 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 3627 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3627 3628 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2617 3627 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1550 3628 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 246 3628 [data14_3]
noncomputable def data15_5 : Block := childBatch 16 0 3874 3627 [data14_3, data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 2582 3628 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 1238 3628 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3738 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3738 3738 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3458 3739 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3029 3738 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2587 3738 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2175 3739 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1659 3738 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 1213 3738 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 549 3739 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3651 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 425 3651 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 681 3652 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 864 3651 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 926 3651 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 871 3652 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 819 3651 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 16 0 717 3651 [data16_7, data16_8]
noncomputable def data17_8 : Block := childBatch 16 0 479 3652 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3982 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 921 3983 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1558 3983 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2143 3983 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2732 3982 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 3112 3983 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 3394 3983 [data17_6, data17_7, data17_8]
noncomputable def data18_7 : Block := childBatch 16 0 5 3983 [data17_8]

noncomputable def data19_0 : Block := childBatch 16 0 0 3521 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 800 3522 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1387 3522 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 2081 3521 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 2689 3522 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 3153 3522 [data18_5, data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 180 3522 [data18_7]

noncomputable def data20_0 : Block := childBatch 16 0 0 3704 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1580 3705 [data19_1, data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 1374 3704 [data19_3, data19_4, data19_5]
noncomputable def data20_3 : Block := childBatch 16 0 952 3705 [data19_5, data19_6]

noncomputable def data21_0 : Block := childBatch 16 0 0 3948 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1646 3949 [data20_1, data20_2, data20_3]

noncomputable def data22_0 : Block := childBatch 16 0 0 2256 [data21_0]
noncomputable def data22_1 : Block := childBatch 16 0 2256 2257 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 2691 [data22_0, data22_1]

noncomputable def data24_0 : Block := childBatch 16 0 0 1501 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 1105 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 533 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 114 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 13 [data27_0]

