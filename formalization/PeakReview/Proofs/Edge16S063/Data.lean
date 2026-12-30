module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S063
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2258 1041 [Edge16.data19_10]

noncomputable def data1_0 : Block := childBatch 16 0 0 1507 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2015 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2563 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3264 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2283 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2283 2284 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3478 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3478 3479 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3513 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3513 3514 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1728 3514 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3752 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3752 3752 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2480 3752 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1222 3753 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 4024 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 4024 4024 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 3029 4024 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 2007 4024 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 1058 4025 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 4001 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 4001 4001 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 3411 4001 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 2791 4001 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 1977 4001 [data9_3, data9_4]
noncomputable def data10_5 : Block := childBatch 16 0 1073 4001 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 4004 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 4004 4005 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3929 4004 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3829 4005 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3719 4004 [data10_3, data10_4]
noncomputable def data11_5 : Block := childBatch 16 0 3725 4005 [data10_4, data10_5]

noncomputable def data12_0 : Block := childBatch 16 0 0 3732 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 108 3733 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 176 3733 [data11_2, data11_3]
noncomputable def data12_3 : Block := childBatch 16 0 107 3732 [data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3839 3733 [data11_3, data11_4]
noncomputable def data12_5 : Block := childBatch 16 0 3727 3733 [data11_4, data11_5]

noncomputable def data13_0 : Block := childBatch 16 0 0 3692 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 300 3693 [data12_1, data12_2]
noncomputable def data13_2 : Block := childBatch 16 0 480 3692 [data12_2, data12_3]
noncomputable def data13_3 : Block := childBatch 16 0 327 3693 [data12_3, data12_4]
noncomputable def data13_4 : Block := childBatch 16 0 236 3692 [data12_4, data12_5]
noncomputable def data13_5 : Block := childBatch 16 0 129 3693 [data12_5]

noncomputable def data14_0 : Block := childBatch 16 0 0 4019 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 4019 4020 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3838 4019 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 3809 4020 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 3856 4019 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 3820 4020 [data13_4, data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3585 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3585 3586 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2359 3586 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1210 3586 [data14_2]
noncomputable def data15_4 : Block := childBatch 16 0 4796 3585 [data14_2, data14_3]
noncomputable def data15_5 : Block := childBatch 16 0 3490 3586 [data14_3, data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 2312 3586 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 1131 3586 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3609 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3609 3609 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3106 3610 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2584 3609 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2128 3609 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 1666 3610 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1200 3609 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 659 3609 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 228 3610 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3794 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 304 3795 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 335 3795 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 350 3794 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 271 3795 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 153 3795 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 119 3794 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 16 0 24 3795 [data16_7, data16_8]
noncomputable def data17_8 : Block := childBatch 16 0 10 3795 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3865 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 764 3865 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1315 3865 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 1795 3865 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2099 3865 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 2371 3865 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 2645 3865 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 2898 3866 [data17_7, data17_8]

noncomputable def data19_0 : Block := childBatch 16 0 0 3510 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 842 3510 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1388 3511 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 1727 3510 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 2111 3511 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 2473 3510 [data18_5, data18_6]
noncomputable def data19_6 : Block := childBatch 16 0 2802 3511 [data18_6, data18_7]

noncomputable def data20_0 : Block := childBatch 16 0 0 3400 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1261 3400 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 2301 3401 [data19_2, data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 506 3400 [data19_4, data19_5]
noncomputable def data20_4 : Block := childBatch 16 0 1430 3401 [data19_5, data19_6]

noncomputable def data21_0 : Block := childBatch 16 0 0 3971 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1850 3971 [data20_1, data20_2, data20_3]
noncomputable def data21_2 : Block := childBatch 16 0 1140 3972 [data20_3, data20_4]

noncomputable def data22_0 : Block := childBatch 16 0 0 3245 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 297 3245 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 16 0 309 3246 [data21_2]

noncomputable def data23_0 : Block := childBatch 16 0 0 3967 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1513 3968 [data22_1, data22_2]

noncomputable def data24_0 : Block := childBatch 16 0 0 3152 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 188 3153 [data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 2427 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 16 0 361 2428 [data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 3151 [data25_0, data25_1]

noncomputable def data27_0 : Block := childBatch 16 0 0 1285 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 370 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 82 [data28_0]

noncomputable def data30_0 : Block := childBatch 16 0 0 1 [data29_0]

