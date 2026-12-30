module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S028
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4172 1041 [Edge16.data19_4]

noncomputable def data1_0 : Block := childBatch 16 0 0 1490 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2057 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2522 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3019 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3809 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2708 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2708 2708 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3942 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3942 3943 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3638 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3638 3639 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1851 3639 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3312 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3312 3312 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2344 3312 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1182 3313 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3536 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 136 3536 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 202 3536 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 117 3536 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3424 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3424 3425 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3366 3425 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3331 3425 [data10_2, data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3493 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3493 3493 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3258 3493 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3165 3494 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3263 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3263 3264 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2245 3263 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 1362 3264 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 677 3264 [data12_3]

noncomputable def data14_0 : Block := childBatch 16 0 0 3443 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3443 3443 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2698 3443 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2001 3443 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1352 3443 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 685 3444 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 3680 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3680 3681 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2968 3681 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2429 3681 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 1866 3681 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1233 3681 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 572 3681 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3661 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3661 3661 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2374 3662 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 1368 3661 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 226 3662 [data15_3]
noncomputable def data16_5 : Block := childBatch 16 0 3888 3661 [data15_3, data15_4]
noncomputable def data16_6 : Block := childBatch 16 0 2864 3662 [data15_4, data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 1921 3661 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 929 3662 [data15_6]

noncomputable def data17_0 : Block := childBatch 16 0 0 3702 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3702 3703 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 2515 3703 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 1557 3703 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 688 3703 [data16_3]
noncomputable def data17_5 : Block := childBatch 16 0 4391 3703 [data16_3, data16_4]
noncomputable def data17_6 : Block := childBatch 16 0 3560 3703 [data16_4, data16_5]
noncomputable def data17_7 : Block := childBatch 16 0 2863 3703 [data16_5, data16_6]
noncomputable def data17_8 : Block := childBatch 16 0 2282 3703 [data16_6, data16_7]
noncomputable def data17_9 : Block := childBatch 16 0 1444 3703 [data16_7, data16_8]
noncomputable def data17_10 : Block := childBatch 16 0 645 3703 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3812 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3812 3812 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 16 0 3140 3812 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 16 0 2618 3812 [data17_2, data17_3]
noncomputable def data18_4 : Block := childBatch 16 0 2260 3812 [data17_3, data17_4]
noncomputable def data18_5 : Block := childBatch 16 0 1788 3812 [data17_4, data17_5]
noncomputable def data18_6 : Block := childBatch 16 0 1362 3812 [data17_5, data17_6]
noncomputable def data18_7 : Block := childBatch 16 0 1136 3812 [data17_6, data17_7]
noncomputable def data18_8 : Block := childBatch 16 0 991 3812 [data17_7, data17_8]
noncomputable def data18_9 : Block := childBatch 16 0 765 3812 [data17_8, data17_9]
noncomputable def data18_10 : Block := childBatch 16 0 419 3812 [data17_9, data17_10]
noncomputable def data18_11 : Block := childBatch 16 0 270 3813 [data17_10]

noncomputable def data19_0 : Block := childBatch 16 0 0 3894 [data18_0]
noncomputable def data19_1 : Block := childBatch 16 0 3894 3894 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 16 0 3482 3894 [data18_1, data18_2]
noncomputable def data19_3 : Block := childBatch 16 0 2917 3894 [data18_2, data18_3]
noncomputable def data19_4 : Block := childBatch 16 0 2517 3894 [data18_3, data18_4]
noncomputable def data19_5 : Block := childBatch 16 0 2237 3894 [data18_4, data18_5]
noncomputable def data19_6 : Block := childBatch 16 0 1917 3894 [data18_5, data18_6]
noncomputable def data19_7 : Block := childBatch 16 0 1572 3894 [data18_6, data18_7]
noncomputable def data19_8 : Block := childBatch 16 0 1308 3894 [data18_7, data18_8]
noncomputable def data19_9 : Block := childBatch 16 0 1146 3894 [data18_8, data18_9]
noncomputable def data19_10 : Block := childBatch 16 0 888 3894 [data18_9, data18_10]
noncomputable def data19_11 : Block := childBatch 16 0 530 3894 [data18_10, data18_11]
noncomputable def data19_12 : Block := childBatch 16 0 302 3895 [data18_11]

noncomputable def data20_0 : Block := childBatch 16 0 0 3903 [data19_0]
noncomputable def data20_1 : Block := childBatch 16 0 3903 3904 [data19_0, data19_1]
noncomputable def data20_2 : Block := childBatch 16 0 3694 3904 [data19_1, data19_2]
noncomputable def data20_3 : Block := childBatch 16 0 3558 3904 [data19_2, data19_3]
noncomputable def data20_4 : Block := childBatch 16 0 3438 3903 [data19_3, data19_4]
noncomputable def data20_5 : Block := childBatch 16 0 3301 3904 [data19_4, data19_5]
noncomputable def data20_6 : Block := childBatch 16 0 3191 3904 [data19_5, data19_6]
noncomputable def data20_7 : Block := childBatch 16 0 3076 3904 [data19_6, data19_7]
noncomputable def data20_8 : Block := childBatch 16 0 3058 3903 [data19_7, data19_8]
noncomputable def data20_9 : Block := childBatch 16 0 3299 3904 [data19_8, data19_9]
noncomputable def data20_10 : Block := childBatch 16 0 3477 3904 [data19_9, data19_10]
noncomputable def data20_11 : Block := childBatch 16 0 3395 3904 [data19_10, data19_11]
noncomputable def data20_12 : Block := childBatch 16 0 3398 3904 [data19_11, data19_12]

noncomputable def data21_0 : Block := childBatch 16 0 0 3724 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 63 3724 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 267 3724 [data20_2, data20_3]
noncomputable def data21_3 : Block := childBatch 16 0 478 3724 [data20_3, data20_4]
noncomputable def data21_4 : Block := childBatch 16 0 812 3724 [data20_4, data20_5]
noncomputable def data21_5 : Block := childBatch 16 0 1187 3724 [data20_5, data20_6]
noncomputable def data21_6 : Block := childBatch 16 0 1527 3724 [data20_6, data20_7]
noncomputable def data21_7 : Block := childBatch 16 0 1954 3724 [data20_7, data20_8]
noncomputable def data21_8 : Block := childBatch 16 0 2581 3724 [data20_8, data20_9, data20_10]
noncomputable def data21_9 : Block := childBatch 16 0 752 3724 [data20_10, data20_11]
noncomputable def data21_10 : Block := childBatch 16 0 1608 3725 [data20_11, data20_12]

noncomputable def data22_0 : Block := childBatch 16 0 0 3644 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 2 3645 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 16 0 248 3644 [data21_2, data21_3]
noncomputable def data22_3 : Block := childBatch 16 0 736 3645 [data21_3, data21_4]
noncomputable def data22_4 : Block := childBatch 16 0 1431 3644 [data21_4, data21_5]
noncomputable def data22_5 : Block := childBatch 16 0 2333 3645 [data21_5, data21_6, data21_7]
noncomputable def data22_6 : Block := childBatch 16 0 811 3644 [data21_7, data21_8]
noncomputable def data22_7 : Block := childBatch 16 0 1917 3645 [data21_8, data21_9, data21_10]

noncomputable def data23_0 : Block := childBatch 16 0 0 3733 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 555 3734 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 16 0 1157 3734 [data22_2, data22_3]
noncomputable def data23_3 : Block := childBatch 16 0 1777 3734 [data22_3, data22_4]
noncomputable def data23_4 : Block := childBatch 16 0 2494 3734 [data22_4, data22_5, data22_6]
noncomputable def data23_5 : Block := childBatch 16 0 709 3734 [data22_6, data22_7]

noncomputable def data24_0 : Block := childBatch 16 0 0 3642 [data23_0]
noncomputable def data24_1 : Block := childBatch 16 0 3642 3642 [data23_0, data23_1, data23_2]
noncomputable def data24_2 : Block := childBatch 16 0 109 3642 [data23_2, data23_3]
noncomputable def data24_3 : Block := childBatch 16 0 572 3642 [data23_3, data23_4]
noncomputable def data24_4 : Block := childBatch 16 0 1485 3643 [data23_4, data23_5]

noncomputable def data25_0 : Block := childBatch 16 0 0 3452 [data24_0]
noncomputable def data25_1 : Block := childBatch 16 0 3452 3452 [data24_0, data24_1]
noncomputable def data25_2 : Block := childBatch 16 0 3210 3452 [data24_1, data24_2]
noncomputable def data25_3 : Block := childBatch 16 0 2866 3452 [data24_2, data24_3]
noncomputable def data25_4 : Block := childBatch 16 0 2598 3453 [data24_3, data24_4]

noncomputable def data26_0 : Block := childBatch 16 0 0 3817 [data25_0, data25_1]
noncomputable def data26_1 : Block := childBatch 16 0 1082 3817 [data25_1, data25_2]
noncomputable def data26_2 : Block := childBatch 16 0 2118 3817 [data25_2, data25_3]
noncomputable def data26_3 : Block := childBatch 16 0 2856 3818 [data25_3, data25_4]

noncomputable def data27_0 : Block := childBatch 16 0 0 3069 [data26_0, data26_1]
noncomputable def data27_1 : Block := childBatch 16 0 453 3069 [data26_1, data26_2]
noncomputable def data27_2 : Block := childBatch 16 0 1440 3070 [data26_2, data26_3]

noncomputable def data28_0 : Block := childBatch 16 0 0 2021 [data27_0, data27_1, data27_2]
noncomputable def data28_1 : Block := childBatch 16 0 73 2021 [data27_2]

noncomputable def data29_0 : Block := childBatch 16 0 0 828 [data28_0, data28_1]

