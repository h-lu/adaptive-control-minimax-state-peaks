module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S061
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 175 1041 [Edge16.data19_10]

noncomputable def data1_0 : Block := childBatch 16 0 0 1614 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2155 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2680 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3063 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3913 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2848 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2848 2848 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2748 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2748 2748 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1396 2748 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3892 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 59 3893 [data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 3952 3893 [data7_1, data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3906 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3906 3907 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2592 3907 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1338 3907 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3549 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3549 3550 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2812 3549 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 1950 3550 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 1049 3550 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3315 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 103 3316 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 201 3316 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 88 3316 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 16 0 59 3316 [data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3226 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3226 3227 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3101 3227 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3044 3227 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3071 3227 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3729 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 17 3729 [data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3746 3729 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 3660 3729 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 3590 3730 [data12_3, data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3767 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3767 3767 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2956 3768 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2180 3767 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1364 3767 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 643 3768 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 3984 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3984 3985 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3468 3985 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2800 3984 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2001 3985 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1279 3985 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 598 3985 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3769 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3769 3770 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2929 3770 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2088 3770 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 1066 3769 [data15_3]
noncomputable def data16_5 : Block := childBatch 16 0 4835 3770 [data15_3, data15_4]
noncomputable def data16_6 : Block := childBatch 16 0 3633 3770 [data15_4, data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 2382 3770 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 1243 3770 [data15_6]

noncomputable def data17_0 : Block := childBatch 16 0 0 3984 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 127 3984 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 138 3985 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 166 3984 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 86 3985 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 49 3984 [data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 4033 3985 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 3859 3984 [data16_6, data16_7, data16_8]
noncomputable def data17_8 : Block := childBatch 16 0 9 3985 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3866 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 908 3867 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1604 3866 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2160 3867 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2558 3866 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 2733 3867 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 2882 3866 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 3140 3867 [data17_7, data17_8]

noncomputable def data19_0 : Block := childBatch 16 0 0 3762 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1556 3762 [data18_1, data18_2, data18_3]
noncomputable def data19_2 : Block := childBatch 16 0 68 3762 [data18_3, data18_4]
noncomputable def data19_3 : Block := childBatch 16 0 933 3762 [data18_4, data18_5]
noncomputable def data19_4 : Block := childBatch 16 0 1670 3762 [data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 16 0 2424 3762 [data18_6, data18_7]

noncomputable def data20_0 : Block := childBatch 16 0 0 3971 [data19_0, data19_1, data19_2]
noncomputable def data20_1 : Block := childBatch 16 0 537 3971 [data19_2, data19_3, data19_4]
noncomputable def data20_2 : Block := childBatch 16 0 234 3971 [data19_4, data19_5]

noncomputable def data21_0 : Block := childBatch 16 0 0 3190 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1186 3191 [data20_1, data20_2]

noncomputable def data22_0 : Block := childBatch 16 0 0 2178 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 44 2178 [data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 2607 [data22_0, data22_1]

noncomputable def data24_0 : Block := childBatch 16 0 0 1454 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 752 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 234 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 12 [data26_0]

