module

public import PeakReview.Proofs.Edge20S014.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 0 3999 [Edge20S014.data18_0, Edge20S014.data18_1]
noncomputable def data0_1 : Block := childBatch 20 0 660 4000 [Edge20S014.data18_1, Edge20S014.data18_2]
noncomputable def data0_2 : Block := childBatch 20 0 1196 4000 [Edge20S014.data18_2, Edge20S014.data18_3]
noncomputable def data0_3 : Block := childBatch 20 0 1669 4000 [Edge20S014.data18_3, Edge20S014.data18_4]
noncomputable def data0_4 : Block := childBatch 20 0 2153 4000 [Edge20S014.data18_4, Edge20S014.data18_5]
noncomputable def data0_5 : Block := childBatch 20 0 2638 4000 [Edge20S014.data18_5, Edge20S014.data18_6]
noncomputable def data0_6 : Block := childBatch 20 0 3205 3999 [Edge20S014.data18_6, Edge20S014.data18_7, Edge20S014.data18_8]
noncomputable def data0_7 : Block := childBatch 20 0 239 4000 [Edge20S014.data18_8, Edge20S014.data18_9]
noncomputable def data0_8 : Block := childBatch 20 0 749 4000 [Edge20S014.data18_9, Edge20S014.data18_10]
noncomputable def data0_9 : Block := childBatch 20 0 1200 4000 [Edge20S014.data18_10, Edge20S014.data18_11]
noncomputable def data0_10 : Block := childBatch 20 0 1594 4000 [Edge20S014.data18_11, Edge20S014.data18_12]
noncomputable def data0_11 : Block := childBatch 20 0 2043 4000 [Edge20S014.data18_12, Edge20S014.data18_13]

noncomputable def data1_0 : Block := childBatch 20 0 0 3713 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 866 3713 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 1624 3713 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 20 0 2287 3713 [data0_3, data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 20 0 85 3714 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 20 0 738 3713 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 20 0 1446 3713 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 20 0 1996 3713 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 20 0 2540 3713 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 20 0 3036 3714 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 20 0 0 3841 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 991 3841 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 1893 3842 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 20 0 2811 3841 [data1_3, data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 20 0 745 3841 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 20 0 1541 3842 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 20 0 2211 3841 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 20 0 2635 3842 [data1_8, data1_9]

noncomputable def data3_0 : Block := childBatch 20 0 0 3960 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 744 3961 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 1356 3961 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 20 0 1926 3961 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 20 0 2523 3961 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 20 0 3112 3961 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 20 0 3476 3961 [data2_6, data2_7]

noncomputable def data4_0 : Block := childBatch 20 0 0 3470 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 20 0 461 3470 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 20 0 945 3470 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 20 0 912 3470 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 20 0 603 3470 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 20 0 452 3470 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 20 0 244 3471 [data3_6]

noncomputable def data5_0 : Block := childBatch 20 0 0 3979 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 1813 3979 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 20 0 824 3979 [data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 20 0 1664 3979 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 20 0 2508 3980 [data4_5, data4_6]

noncomputable def data6_0 : Block := childBatch 20 0 0 3549 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 20 0 1177 3549 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 20 0 2213 3549 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 20 0 2828 3549 [data5_3, data5_4]

noncomputable def data7_0 : Block := childBatch 20 0 0 2975 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 20 0 1092 2975 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 20 0 2090 2975 [data6_2, data6_3]

noncomputable def data8_0 : Block := childBatch 20 0 0 3444 [data7_0, data7_1, data7_2]

noncomputable def data9_0 : Block := childBatch 20 0 0 648 [data8_0]

noncomputable def data10_0 : Block := childBatch 20 0 0 175 [data9_0]

noncomputable def data11_0 : Block := childBatch 20 0 0 64 [data10_0]

noncomputable def data12_0 : Block := childBatch 20 0 0 11 [data11_0]

noncomputable def data13_0 : Block := childBatch 20 0 0 3 [data12_0]

