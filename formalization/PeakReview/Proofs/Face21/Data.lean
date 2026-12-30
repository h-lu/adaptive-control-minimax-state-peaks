module

public import PeakReview.Proofs.LaneSweep
import PeakInputs

/-! Candidate integer cells for terminal root 21. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face21
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := contractedRoot 21

noncomputable def data1_0 : Block := childBatch 21 1 0 2 [data0_0]

noncomputable def data2_0 : Block := childBatch 21 1 0 4 [data1_0]

noncomputable def data3_0 : Block := childBatch 21 1 0 8 [data2_0]

noncomputable def data4_0 : Block := childBatch 21 1 0 16 [data3_0]

noncomputable def data5_0 : Block := childBatch 21 1 0 32 [data4_0]

noncomputable def data6_0 : Block := childBatch 21 1 0 56 [data5_0]

noncomputable def data7_0 : Block := childBatch 21 1 0 101 [data6_0]

noncomputable def data8_0 : Block := childBatch 21 1 0 171 [data7_0]

noncomputable def data9_0 : Block := childBatch 21 1 0 310 [data8_0]

noncomputable def data10_0 : Block := childBatch 21 1 0 541 [data9_0]

noncomputable def data11_0 : Block := childBatch 21 1 0 978 [data10_0]

noncomputable def data12_0 : Block := childBatch 21 1 0 1725 [data11_0]

noncomputable def data13_0 : Block := childBatch 21 1 0 2961 [data12_0]

noncomputable def data14_0 : Block := childBatch 21 1 0 2040 [data13_0]
noncomputable def data14_1 : Block := childBatch 21 1 2040 2040 [data13_0]

noncomputable def data15_0 : Block := childBatch 21 1 0 2543 [data14_0]
noncomputable def data15_1 : Block := childBatch 21 1 2543 2544 [data14_0, data14_1]

noncomputable def data16_0 : Block := childBatch 21 1 0 3551 [data15_0]
noncomputable def data16_1 : Block := childBatch 21 1 3551 3552 [data15_0, data15_1]

noncomputable def data17_0 : Block := childBatch 21 1 0 2725 [data16_0]
noncomputable def data17_1 : Block := childBatch 21 1 2725 2725 [data16_0]
noncomputable def data17_2 : Block := childBatch 21 1 5450 2725 [data16_0, data16_1]
noncomputable def data17_3 : Block := childBatch 21 1 2582 2726 [data16_1]

noncomputable def data18_0 : Block := childBatch 21 1 0 3349 [data17_0]
noncomputable def data18_1 : Block := childBatch 21 1 3349 3350 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 21 1 2441 3349 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 21 1 1560 3350 [data17_2, data17_3]
noncomputable def data18_4 : Block := childBatch 21 1 759 3350 [data17_3]

noncomputable def data19_0 : Block := childBatch 21 1 0 3489 [data18_0]
noncomputable def data19_1 : Block := childBatch 21 1 3489 3489 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 21 1 2172 3490 [data18_1, data18_2]
noncomputable def data19_3 : Block := childBatch 21 1 1048 3489 [data18_2]
noncomputable def data19_4 : Block := childBatch 21 1 4537 3490 [data18_2, data18_3]
noncomputable def data19_5 : Block := childBatch 21 1 3119 3489 [data18_3, data18_4]
noncomputable def data19_6 : Block := childBatch 21 1 1511 3490 [data18_4]

noncomputable def data20_0 : Block := childBatch 21 1 0 3544 [data19_0]
noncomputable def data20_1 : Block := childBatch 21 1 3544 3545 [data19_0, data19_1]
noncomputable def data20_2 : Block := childBatch 21 1 2380 3545 [data19_1, data19_2]
noncomputable def data20_3 : Block := childBatch 21 1 1318 3544 [data19_2, data19_3]
noncomputable def data20_4 : Block := childBatch 21 1 457 3545 [data19_3]
noncomputable def data20_5 : Block := childBatch 21 1 4002 3545 [data19_3, data19_4]
noncomputable def data20_6 : Block := childBatch 21 1 2932 3544 [data19_4, data19_5]
noncomputable def data20_7 : Block := childBatch 21 1 1884 3545 [data19_5, data19_6]
noncomputable def data20_8 : Block := childBatch 21 1 818 3545 [data19_6]

noncomputable def data21_0 : Block := childBatch 21 1 0 3311 [data20_0]
noncomputable def data21_1 : Block := childBatch 21 1 3311 3311 [data20_0, data20_1]
noncomputable def data21_2 : Block := childBatch 21 1 2520 3312 [data20_1, data20_2]
noncomputable def data21_3 : Block := childBatch 21 1 1737 3311 [data20_2, data20_3]
noncomputable def data21_4 : Block := childBatch 21 1 1129 3311 [data20_3, data20_4]
noncomputable def data21_5 : Block := childBatch 21 1 567 3312 [data20_4]
noncomputable def data21_6 : Block := childBatch 21 1 3879 3311 [data20_4, data20_5]
noncomputable def data21_7 : Block := childBatch 21 1 3001 3311 [data20_5, data20_6]
noncomputable def data21_8 : Block := childBatch 21 1 2185 3312 [data20_6, data20_7]
noncomputable def data21_9 : Block := childBatch 21 1 1372 3311 [data20_7, data20_8]
noncomputable def data21_10 : Block := childBatch 21 1 656 3312 [data20_8]

noncomputable def data22_0 : Block := childBatch 21 1 0 3350 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 21 1 424 3351 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 21 1 641 3350 [data21_2, data21_3]
noncomputable def data22_3 : Block := childBatch 21 1 886 3351 [data21_3, data21_4]
noncomputable def data22_4 : Block := childBatch 21 1 1278 3351 [data21_4, data21_5]
noncomputable def data22_5 : Block := childBatch 21 1 1558 3350 [data21_5, data21_6]
noncomputable def data22_6 : Block := childBatch 21 1 1859 3351 [data21_6, data21_7]
noncomputable def data22_7 : Block := childBatch 21 1 1999 3350 [data21_7, data21_8]
noncomputable def data22_8 : Block := childBatch 21 1 2249 3351 [data21_8, data21_9]
noncomputable def data22_9 : Block := childBatch 21 1 2670 3351 [data21_9, data21_10]

noncomputable def data23_0 : Block := childBatch 21 1 0 3454 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 21 1 525 3455 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 21 1 996 3454 [data22_2, data22_3]
noncomputable def data23_3 : Block := childBatch 21 1 1524 3455 [data22_3, data22_4]
noncomputable def data23_4 : Block := childBatch 21 1 2031 3455 [data22_4, data22_5, data22_6]
noncomputable def data23_5 : Block := childBatch 21 1 123 3454 [data22_6, data22_7]
noncomputable def data23_6 : Block := childBatch 21 1 1028 3455 [data22_7, data22_8]
noncomputable def data23_7 : Block := childBatch 21 1 1851 3455 [data22_8, data22_9]

noncomputable def data24_0 : Block := childBatch 21 1 0 3567 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 21 1 188 3567 [data23_1, data23_2]
noncomputable def data24_2 : Block := childBatch 21 1 548 3568 [data23_2, data23_3]
noncomputable def data24_3 : Block := childBatch 21 1 719 3567 [data23_3, data23_4]
noncomputable def data24_4 : Block := childBatch 21 1 1090 3568 [data23_4, data23_5]
noncomputable def data24_5 : Block := childBatch 21 1 1728 3567 [data23_5, data23_6]
noncomputable def data24_6 : Block := childBatch 21 1 2271 3568 [data23_6, data23_7]

noncomputable def data25_0 : Block := childBatch 21 1 0 3294 [data24_0]
noncomputable def data25_1 : Block := childBatch 21 1 3294 3294 [data24_0, data24_1]
noncomputable def data25_2 : Block := childBatch 21 1 2792 3294 [data24_1, data24_2]
noncomputable def data25_3 : Block := childBatch 21 1 2276 3294 [data24_2, data24_3]
noncomputable def data25_4 : Block := childBatch 21 1 1752 3294 [data24_3, data24_4]
noncomputable def data25_5 : Block := childBatch 21 1 1139 3294 [data24_4, data24_5]
noncomputable def data25_6 : Block := childBatch 21 1 812 3294 [data24_5, data24_6]
noncomputable def data25_7 : Block := childBatch 21 1 414 3295 [data24_6]

noncomputable def data26_0 : Block := childBatch 21 1 0 3243 [data25_0]
noncomputable def data26_1 : Block := childBatch 21 1 3243 3244 [data25_0, data25_1]
noncomputable def data26_2 : Block := childBatch 21 1 3026 3244 [data25_1, data25_2]
noncomputable def data26_3 : Block := childBatch 21 1 2809 3244 [data25_2, data25_3]
noncomputable def data26_4 : Block := childBatch 21 1 2333 3243 [data25_3, data25_4]
noncomputable def data26_5 : Block := childBatch 21 1 1731 3244 [data25_4, data25_5]
noncomputable def data26_6 : Block := childBatch 21 1 1248 3244 [data25_5, data25_6]
noncomputable def data26_7 : Block := childBatch 21 1 843 3244 [data25_6, data25_7]
noncomputable def data26_8 : Block := childBatch 21 1 416 3244 [data25_7]

noncomputable def data27_0 : Block := childBatch 21 1 0 3268 [data26_0]
noncomputable def data27_1 : Block := childBatch 21 1 3268 3269 [data26_0, data26_1]
noncomputable def data27_2 : Block := childBatch 21 1 3180 3268 [data26_1, data26_2]
noncomputable def data27_3 : Block := childBatch 21 1 3002 3269 [data26_2, data26_3]
noncomputable def data27_4 : Block := childBatch 21 1 2732 3269 [data26_3, data26_4]
noncomputable def data27_5 : Block := childBatch 21 1 2303 3268 [data26_4, data26_5]
noncomputable def data27_6 : Block := childBatch 21 1 1896 3269 [data26_5, data26_6]
noncomputable def data27_7 : Block := childBatch 21 1 1595 3268 [data26_6, data26_7]
noncomputable def data27_8 : Block := childBatch 21 1 1118 3269 [data26_7, data26_8]
noncomputable def data27_9 : Block := childBatch 21 1 513 3269 [data26_8]

noncomputable def data28_0 : Block := childBatch 21 1 0 3472 [data27_0, data27_1]
noncomputable def data28_1 : Block := childBatch 21 1 624 3473 [data27_1, data27_2]
noncomputable def data28_2 : Block := childBatch 21 1 1063 3472 [data27_2, data27_3]
noncomputable def data28_3 : Block := childBatch 21 1 1153 3473 [data27_3, data27_4]
noncomputable def data28_4 : Block := childBatch 21 1 1189 3473 [data27_4, data27_5]
noncomputable def data28_5 : Block := childBatch 21 1 1039 3472 [data27_5, data27_6]
noncomputable def data28_6 : Block := childBatch 21 1 953 3473 [data27_6, data27_7]
noncomputable def data28_7 : Block := childBatch 21 1 932 3472 [data27_7, data27_8]
noncomputable def data28_8 : Block := childBatch 21 1 830 3473 [data27_8, data27_9]
noncomputable def data28_9 : Block := childBatch 21 1 507 3473 [data27_9]

noncomputable def data29_0 : Block := childBatch 21 1 0 3245 [data28_0, data28_1]
noncomputable def data29_1 : Block := childBatch 21 1 1041 3245 [data28_1, data28_2]
noncomputable def data29_2 : Block := childBatch 21 1 1134 3246 [data28_2, data28_3]
noncomputable def data29_3 : Block := childBatch 21 1 1103 3245 [data28_3, data28_4]
noncomputable def data29_4 : Block := childBatch 21 1 1030 3246 [data28_4, data28_5]
noncomputable def data29_5 : Block := childBatch 21 1 1132 3245 [data28_5, data28_6]
noncomputable def data29_6 : Block := childBatch 21 1 1258 3245 [data28_6, data28_7]
noncomputable def data29_7 : Block := childBatch 21 1 1258 3246 [data28_7, data28_8]
noncomputable def data29_8 : Block := childBatch 21 1 862 3245 [data28_8, data28_9]
noncomputable def data29_9 : Block := childBatch 21 1 455 3246 [data28_9]

noncomputable def data30_0 : Block := childBatch 21 1 0 3226 [data29_0, data29_1]
noncomputable def data30_1 : Block := childBatch 21 1 857 3227 [data29_1, data29_2]
noncomputable def data30_2 : Block := childBatch 21 1 1219 3227 [data29_2, data29_3]
noncomputable def data30_3 : Block := childBatch 21 1 1609 3227 [data29_3, data29_4]
noncomputable def data30_4 : Block := childBatch 21 1 2142 3227 [data29_4, data29_5, data29_6]
noncomputable def data30_5 : Block := childBatch 21 1 420 3227 [data29_6, data29_7]
noncomputable def data30_6 : Block := childBatch 21 1 991 3227 [data29_7, data29_8]
noncomputable def data30_7 : Block := childBatch 21 1 1562 3227 [data29_8, data29_9]

noncomputable def data31_0 : Block := childBatch 21 1 0 3108 [data30_0, data30_1]
noncomputable def data31_1 : Block := childBatch 21 1 315 3109 [data30_1, data30_2]
noncomputable def data31_2 : Block := childBatch 21 1 508 3109 [data30_2, data30_3]
noncomputable def data31_3 : Block := childBatch 21 1 906 3109 [data30_3, data30_4]
noncomputable def data31_4 : Block := childBatch 21 1 1602 3109 [data30_4, data30_5, data30_6]
noncomputable def data31_5 : Block := childBatch 21 1 275 3109 [data30_6, data30_7]

noncomputable def data32_0 : Block := childBatch 21 1 0 3211 [data31_0, data31_1]
noncomputable def data32_1 : Block := childBatch 21 1 304 3211 [data31_1, data31_2]
noncomputable def data32_2 : Block := childBatch 21 1 382 3211 [data31_2, data31_3]
noncomputable def data32_3 : Block := childBatch 21 1 530 3211 [data31_3, data31_4]
noncomputable def data32_4 : Block := childBatch 21 1 1141 3212 [data31_4, data31_5]

noncomputable def data33_0 : Block := childBatch 21 1 0 2977 [data32_0]
noncomputable def data33_1 : Block := childBatch 21 1 2977 2977 [data32_0, data32_1]
noncomputable def data33_2 : Block := childBatch 21 1 2902 2977 [data32_1, data32_2]
noncomputable def data33_3 : Block := childBatch 21 1 2569 2977 [data32_2, data32_3]
noncomputable def data33_4 : Block := childBatch 21 1 2256 2978 [data32_3, data32_4]

noncomputable def data34_0 : Block := childBatch 21 1 0 3535 [data33_0, data33_1]
noncomputable def data34_1 : Block := childBatch 21 1 684 3536 [data33_1, data33_2]
noncomputable def data34_2 : Block := childBatch 21 1 1195 3535 [data33_2, data33_3]
noncomputable def data34_3 : Block := childBatch 21 1 1716 3536 [data33_3, data33_4]

noncomputable def data35_0 : Block := childBatch 21 1 0 3286 [data34_0, data34_1]
noncomputable def data35_1 : Block := childBatch 21 1 144 3286 [data34_1]
noncomputable def data35_2 : Block := childBatch 21 1 3430 3286 [data34_1, data34_2]
noncomputable def data35_3 : Block := childBatch 21 1 3266 3286 [data34_2, data34_3]

noncomputable def data36_0 : Block := childBatch 21 1 0 2900 [data35_0, data35_1]
noncomputable def data36_1 : Block := childBatch 21 1 175 2901 [data35_1, data35_2]
noncomputable def data36_2 : Block := childBatch 21 1 129 2901 [data35_2]
noncomputable def data36_3 : Block := childBatch 21 1 3030 2901 [data35_2, data35_3]

noncomputable def data37_0 : Block := childBatch 21 1 0 3141 [data36_0, data36_1]
noncomputable def data37_1 : Block := childBatch 21 1 881 3141 [data36_1, data36_2]
noncomputable def data37_2 : Block := childBatch 21 1 1567 3142 [data36_2, data36_3]

noncomputable def data38_0 : Block := childBatch 21 1 0 2970 [data37_0, data37_1]
noncomputable def data38_1 : Block := childBatch 21 1 1020 2970 [data37_1, data37_2]

noncomputable def data39_0 : Block := childBatch 21 1 0 2125 [data38_0, data38_1]

noncomputable def data40_0 : Block := childBatch 21 1 0 575 [data39_0]

noncomputable def data41_0 : Block := childBatch 21 1 0 252 [data40_0]

noncomputable def data42_0 : Block := childBatch 21 1 0 75 [data41_0]

noncomputable def data43_0 : Block := childBatch 21 1 0 29 [data42_0]

noncomputable def data44_0 : Block := childBatch 21 1 0 11 [data43_0]

noncomputable def data45_0 : Block := childBatch 21 1 0 1 [data44_0]

