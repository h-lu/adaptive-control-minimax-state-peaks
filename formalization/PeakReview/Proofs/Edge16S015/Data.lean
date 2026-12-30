module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3238 1042 [Edge16.data19_2]

noncomputable def data1_0 : Block := childBatch 16 0 0 1516 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1957 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2354 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2944 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2031 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2031 2031 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3034 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3034 3035 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 2990 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2990 2990 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1568 2991 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3118 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3118 3119 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2128 3118 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1070 3119 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3853 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 191 3853 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 173 3853 [data8_2, data8_3]
noncomputable def data9_3 : Block := childBatch 16 0 121 3854 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3329 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3329 3330 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2662 3329 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 1786 3330 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 818 3330 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3482 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3482 3483 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3179 3482 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 2970 3483 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 2914 3483 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3580 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3580 3581 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3422 3580 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3233 3581 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3201 3581 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3681 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3681 3682 [data12_0, data12_1, data12_2]
noncomputable def data13_2 : Block := childBatch 16 0 24 3681 [data12_2, data12_3]
noncomputable def data13_3 : Block := childBatch 16 0 164 3682 [data12_3, data12_4]
noncomputable def data13_4 : Block := childBatch 16 0 163 3682 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3768 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3768 3769 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3201 3769 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2464 3769 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1587 3769 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 789 3769 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 4002 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 4002 4003 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3311 4003 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2778 4002 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2051 4003 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1292 4003 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 568 4003 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3716 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3716 3716 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2840 3717 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 1780 3716 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 615 3716 [data15_3]
noncomputable def data16_5 : Block := childBatch 16 0 4331 3717 [data15_3, data15_4]
noncomputable def data16_6 : Block := childBatch 16 0 3182 3716 [data15_4, data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 2054 3716 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 1118 3717 [data15_6]

noncomputable def data17_0 : Block := childBatch 16 0 0 3645 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3645 3646 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3561 3645 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3241 3646 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 2864 3645 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 2382 3646 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 1884 3645 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 1396 3646 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 988 3645 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 568 3646 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3972 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 758 3972 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1539 3972 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2061 3972 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2517 3972 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 2905 3972 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 3240 3972 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 3432 3972 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 3622 3972 [data17_8, data17_9]

noncomputable def data19_0 : Block := childBatch 16 0 0 3835 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 304 3835 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 426 3835 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 522 3835 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 423 3835 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 438 3835 [data18_5, data18_6]
noncomputable def data19_6 : Block := childBatch 16 0 416 3835 [data18_6, data18_7]
noncomputable def data19_7 : Block := childBatch 16 0 323 3835 [data18_7, data18_8]
noncomputable def data19_8 : Block := childBatch 16 0 174 3835 [data18_8]

noncomputable def data20_0 : Block := childBatch 16 0 0 3975 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 470 3976 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 945 3976 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 1289 3976 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 1801 3975 [data19_4, data19_5]
noncomputable def data20_5 : Block := childBatch 16 0 2191 3976 [data19_5, data19_6]
noncomputable def data20_6 : Block := childBatch 16 0 2528 3976 [data19_6, data19_7]
noncomputable def data20_7 : Block := childBatch 16 0 2954 3976 [data19_7, data19_8]

noncomputable def data21_0 : Block := childBatch 16 0 0 3831 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 740 3832 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1790 3832 [data20_2, data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 16 0 11 3831 [data20_4, data20_5]
noncomputable def data21_4 : Block := childBatch 16 0 1048 3832 [data20_5, data20_6]
noncomputable def data21_5 : Block := childBatch 16 0 2054 3832 [data20_6, data20_7]

noncomputable def data22_0 : Block := childBatch 16 0 0 3759 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1077 3759 [data21_1, data21_2, data21_3]
noncomputable def data22_2 : Block := childBatch 16 0 23 3759 [data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 16 0 1332 3760 [data21_4, data21_5]

noncomputable def data23_0 : Block := childBatch 16 0 0 3550 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 827 3550 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 16 0 1827 3551 [data22_2, data22_3]

noncomputable def data24_0 : Block := childBatch 16 0 0 3654 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 904 3654 [data23_1, data23_2]

noncomputable def data25_0 : Block := childBatch 16 0 0 2175 [data24_0]
noncomputable def data25_1 : Block := childBatch 16 0 2175 2175 [data24_0, data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 2051 [data25_0, data25_1]

noncomputable def data27_0 : Block := childBatch 16 0 0 683 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 102 [data27_0]

