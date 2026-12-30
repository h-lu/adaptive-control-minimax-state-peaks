module

public import PeakReview.Proofs.Edge20S014.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 957 3999 [Edge20S014.data18_66, Edge20S014.data18_67]
noncomputable def data0_1 : Block := childBatch 20 0 1440 4000 [Edge20S014.data18_67, Edge20S014.data18_68]
noncomputable def data0_2 : Block := childBatch 20 0 2054 4000 [Edge20S014.data18_68, Edge20S014.data18_69]
noncomputable def data0_3 : Block := childBatch 20 0 2569 4000 [Edge20S014.data18_69, Edge20S014.data18_70]
noncomputable def data0_4 : Block := childBatch 20 0 2998 4000 [Edge20S014.data18_70, Edge20S014.data18_71]
noncomputable def data0_5 : Block := childBatch 20 0 3367 4000 [Edge20S014.data18_71, Edge20S014.data18_72]
noncomputable def data0_6 : Block := childBatch 20 0 3573 4000 [Edge20S014.data18_72, Edge20S014.data18_73, Edge20S014.data18_74]
noncomputable def data0_7 : Block := childBatch 20 0 341 4000 [Edge20S014.data18_74, Edge20S014.data18_75]
noncomputable def data0_8 : Block := childBatch 20 0 695 4000 [Edge20S014.data18_75, Edge20S014.data18_76]
noncomputable def data0_9 : Block := childBatch 20 0 1105 4000 [Edge20S014.data18_76, Edge20S014.data18_77]
noncomputable def data0_10 : Block := childBatch 20 0 1655 4000 [Edge20S014.data18_77, Edge20S014.data18_78]
noncomputable def data0_11 : Block := childBatch 20 0 2477 4000 [Edge20S014.data18_78, Edge20S014.data18_79]

noncomputable def data1_0 : Block := childBatch 20 0 0 3677 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 357 3678 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 674 3678 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 20 0 1028 3678 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 20 0 1213 3678 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 20 0 1460 3677 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 20 0 1730 3678 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 20 0 1840 3678 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 20 0 1850 3678 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 20 0 2042 3678 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 20 0 2468 3678 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 20 0 0 3851 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 559 3852 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 1287 3851 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 20 0 1700 3852 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 20 0 2028 3852 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 20 0 2311 3851 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 20 0 2568 3852 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 20 0 2691 3851 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 20 0 2863 3852 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 20 0 3194 3852 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 20 0 0 3841 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 220 3841 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 342 3842 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 20 0 523 3841 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 20 0 505 3842 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 20 0 562 3841 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 20 0 569 3841 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 20 0 433 3842 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 20 0 192 3841 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 20 0 145 3842 [data2_9]

noncomputable def data4_0 : Block := childBatch 20 0 0 3727 [data3_0]
noncomputable def data4_1 : Block := childBatch 20 0 3727 3728 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 20 0 3643 3727 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 20 0 3590 3728 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 20 0 3463 3728 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 20 0 3072 3727 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 20 0 2826 3728 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 20 0 2449 3728 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 20 0 1894 3727 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 20 0 1253 3728 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 20 0 888 3728 [data3_9]

noncomputable def data5_0 : Block := childBatch 20 0 0 3679 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 500 3679 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 20 0 911 3680 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 20 0 1124 3679 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 20 0 1092 3680 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 20 0 1074 3679 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 20 0 1149 3680 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 20 0 1013 3679 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 20 0 763 3680 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 20 0 702 3679 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 20 0 528 3680 [data4_10]

noncomputable def data6_0 : Block := childBatch 20 0 0 3678 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 20 0 771 3678 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 20 0 1054 3679 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 20 0 1133 3678 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 20 0 1024 3679 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 20 0 976 3678 [data5_5, data5_6]
noncomputable def data6_6 : Block := childBatch 20 0 1285 3679 [data5_6, data5_7]
noncomputable def data6_7 : Block := childBatch 20 0 1483 3678 [data5_7, data5_8]
noncomputable def data6_8 : Block := childBatch 20 0 1376 3679 [data5_8, data5_9]
noncomputable def data6_9 : Block := childBatch 20 0 1087 3678 [data5_9, data5_10]
noncomputable def data6_10 : Block := childBatch 20 0 580 3679 [data5_10]

noncomputable def data7_0 : Block := childBatch 20 0 0 3842 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 20 0 798 3842 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 20 0 952 3843 [data6_2, data6_3]
noncomputable def data7_3 : Block := childBatch 20 0 839 3842 [data6_3, data6_4]
noncomputable def data7_4 : Block := childBatch 20 0 612 3842 [data6_4, data6_5]
noncomputable def data7_5 : Block := childBatch 20 0 687 3843 [data6_5, data6_6]
noncomputable def data7_6 : Block := childBatch 20 0 1164 3842 [data6_6, data6_7]
noncomputable def data7_7 : Block := childBatch 20 0 1358 3842 [data6_7, data6_8]
noncomputable def data7_8 : Block := childBatch 20 0 1187 3843 [data6_8, data6_9]
noncomputable def data7_9 : Block := childBatch 20 0 817 3842 [data6_9, data6_10]
noncomputable def data7_10 : Block := childBatch 20 0 468 3843 [data6_10]

noncomputable def data8_0 : Block := childBatch 20 0 0 3864 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 20 0 1324 3864 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 20 0 2130 3864 [data7_2, data7_3]
noncomputable def data8_3 : Block := childBatch 20 0 2300 3865 [data7_3, data7_4]
noncomputable def data8_4 : Block := childBatch 20 0 2132 3864 [data7_4, data7_5]
noncomputable def data8_5 : Block := childBatch 20 0 2431 3864 [data7_5, data7_6, data7_7]
noncomputable def data8_6 : Block := childBatch 20 0 132 3865 [data7_7, data7_8]
noncomputable def data8_7 : Block := childBatch 20 0 227 3864 [data7_8, data7_9]
noncomputable def data8_8 : Block := childBatch 20 0 146 3864 [data7_9, data7_10]
noncomputable def data8_9 : Block := childBatch 20 0 268 3865 [data7_10]

noncomputable def data9_0 : Block := childBatch 20 0 0 3586 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 20 0 1109 3587 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 20 0 1562 3586 [data8_2, data8_3]
noncomputable def data9_3 : Block := childBatch 20 0 1536 3587 [data8_3, data8_4]
noncomputable def data9_4 : Block := childBatch 20 0 1462 3586 [data8_4, data8_5]
noncomputable def data9_5 : Block := childBatch 20 0 2325 3587 [data8_5, data8_6]
noncomputable def data9_6 : Block := childBatch 20 0 3202 3586 [data8_6, data8_7]
noncomputable def data9_7 : Block := childBatch 20 0 3156 3587 [data8_7, data8_8]
noncomputable def data9_8 : Block := childBatch 20 0 2851 3587 [data8_8, data8_9]

noncomputable def data10_0 : Block := childBatch 20 0 0 3986 [data9_0, data9_1, data9_2]
noncomputable def data10_1 : Block := childBatch 20 0 932 3987 [data9_2, data9_3, data9_4]
noncomputable def data10_2 : Block := childBatch 20 0 966 3987 [data9_4, data9_5, data9_6]
noncomputable def data10_3 : Block := childBatch 20 0 1607 3987 [data9_6, data9_7, data9_8]

noncomputable def data11_0 : Block := childBatch 20 0 0 3876 [data10_0, data10_1, data10_2]
noncomputable def data11_1 : Block := childBatch 20 0 305 3877 [data10_2, data10_3]

noncomputable def data12_0 : Block := childBatch 20 0 0 2150 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 20 0 173 2151 [data11_1]

noncomputable def data13_0 : Block := childBatch 20 0 0 2758 [data12_0, data12_1]

noncomputable def data14_0 : Block := childBatch 20 0 0 1682 [data13_0]

noncomputable def data15_0 : Block := childBatch 20 0 0 1318 [data14_0]

noncomputable def data16_0 : Block := childBatch 20 0 0 722 [data15_0]

noncomputable def data17_0 : Block := childBatch 20 0 0 147 [data16_0]

