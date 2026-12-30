module

public import PeakReview.Proofs.Edge20S014.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 3361 3999 [Edge20S014.data18_40, Edge20S014.data18_41, Edge20S014.data18_42]
noncomputable def data0_1 : Block := childBatch 20 0 296 4000 [Edge20S014.data18_42, Edge20S014.data18_43]
noncomputable def data0_2 : Block := childBatch 20 0 697 4000 [Edge20S014.data18_43, Edge20S014.data18_44]
noncomputable def data0_3 : Block := childBatch 20 0 1115 4000 [Edge20S014.data18_44, Edge20S014.data18_45]
noncomputable def data0_4 : Block := childBatch 20 0 1296 4000 [Edge20S014.data18_45, Edge20S014.data18_46]
noncomputable def data0_5 : Block := childBatch 20 0 1383 4000 [Edge20S014.data18_46, Edge20S014.data18_47]
noncomputable def data0_6 : Block := childBatch 20 0 1515 4000 [Edge20S014.data18_47, Edge20S014.data18_48]
noncomputable def data0_7 : Block := childBatch 20 0 1749 4000 [Edge20S014.data18_48, Edge20S014.data18_49]
noncomputable def data0_8 : Block := childBatch 20 0 2094 4000 [Edge20S014.data18_49, Edge20S014.data18_50]
noncomputable def data0_9 : Block := childBatch 20 0 2364 4000 [Edge20S014.data18_50, Edge20S014.data18_51]
noncomputable def data0_10 : Block := childBatch 20 0 2597 4000 [Edge20S014.data18_51, Edge20S014.data18_52]
noncomputable def data0_11 : Block := childBatch 20 0 2698 4000 [Edge20S014.data18_52, Edge20S014.data18_53]

noncomputable def data1_0 : Block := childBatch 20 0 0 3959 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 514 3959 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 950 3959 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 20 0 1341 3959 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 20 0 1744 3959 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 20 0 2109 3959 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 20 0 2540 3959 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 20 0 2837 3959 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 20 0 3144 3959 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 20 0 3471 3959 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 20 0 3831 3959 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 20 0 0 3795 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 274 3796 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 466 3796 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 20 0 492 3796 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 20 0 408 3796 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 20 0 229 3795 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 20 0 98 3796 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 20 0 100 3796 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 20 0 262 3796 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 20 0 315 3796 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 20 0 244 3796 [data1_10]

noncomputable def data3_0 : Block := childBatch 20 0 0 3886 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 700 3887 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 1319 3886 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 20 0 1819 3887 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 20 0 2195 3886 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 20 0 2302 3887 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 20 0 2551 3886 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 20 0 2826 3887 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 20 0 3208 3886 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 20 0 3551 3887 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 20 0 0 3737 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 20 0 540 3737 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 20 0 623 3737 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 20 0 754 3737 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 20 0 801 3737 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 20 0 786 3737 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 20 0 849 3737 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 20 0 778 3737 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 20 0 443 3737 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 20 0 93 3738 [data3_9]

noncomputable def data5_0 : Block := childBatch 20 0 0 3917 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 744 3918 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 20 0 1367 3918 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 20 0 1853 3917 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 20 0 2127 3918 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 20 0 2369 3918 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 20 0 2691 3917 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 20 0 2984 3918 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 20 0 3443 3918 [data4_8, data4_9]

noncomputable def data6_0 : Block := childBatch 20 0 0 3579 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 20 0 951 3579 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 20 0 1875 3579 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 20 0 2440 3579 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 20 0 2986 3579 [data5_4, data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 20 0 239 3579 [data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 20 0 293 3579 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 20 0 174 3579 [data5_8]

noncomputable def data7_0 : Block := childBatch 20 0 0 3733 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 20 0 172 3733 [data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 20 0 1586 3733 [data6_3, data6_4]
noncomputable def data7_3 : Block := childBatch 20 0 2596 3733 [data6_4, data6_5, data6_6]
noncomputable def data7_4 : Block := childBatch 20 0 146 3733 [data6_6, data6_7]
noncomputable def data7_5 : Block := childBatch 20 0 76 3734 [data6_7]

noncomputable def data8_0 : Block := childBatch 20 0 0 3416 [data7_0, data7_1, data7_2]
noncomputable def data8_1 : Block := childBatch 20 0 597 3416 [data7_2, data7_3]
noncomputable def data8_2 : Block := childBatch 20 0 1945 3416 [data7_3, data7_4]
noncomputable def data8_3 : Block := childBatch 20 0 2763 3416 [data7_4, data7_5]

noncomputable def data9_0 : Block := childBatch 20 0 0 2949 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 20 0 1457 2949 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 20 0 2442 2949 [data8_2, data8_3]

noncomputable def data10_0 : Block := childBatch 20 0 0 3834 [data9_0, data9_1, data9_2]

noncomputable def data11_0 : Block := childBatch 20 0 0 1874 [data10_0]

noncomputable def data12_0 : Block := childBatch 20 0 0 852 [data11_0]

noncomputable def data13_0 : Block := childBatch 20 0 0 542 [data12_0]

noncomputable def data14_0 : Block := childBatch 20 0 0 219 [data13_0]

noncomputable def data15_0 : Block := childBatch 20 0 0 74 [data14_0]

noncomputable def data16_0 : Block := childBatch 20 0 0 24 [data15_0]

