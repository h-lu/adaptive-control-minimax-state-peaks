module

public import PeakReview.Proofs.Edge20.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S019
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 3918 2493 [Edge20.data19_15, Edge20.data19_16]
noncomputable def data0_1 : Block := childBatch 20 0 42 2493 [Edge20.data19_16]

noncomputable def data1_0 : Block := childBatch 20 0 0 3660 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 2 3661 [data0_1]

noncomputable def data2_0 : Block := childBatch 20 0 0 3262 [data1_0]
noncomputable def data2_1 : Block := childBatch 20 0 3262 3262 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 20 0 1689 3263 [data1_1]

noncomputable def data3_0 : Block := childBatch 20 0 0 3453 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 69 3454 [data2_1]
noncomputable def data3_2 : Block := childBatch 20 0 3523 3454 [data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 20 0 0 3077 [data3_0]
noncomputable def data4_1 : Block := childBatch 20 0 3077 3077 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 20 0 2963 3077 [data3_1, data3_2]

noncomputable def data5_0 : Block := childBatch 20 0 0 3821 [data4_0]
noncomputable def data5_1 : Block := childBatch 20 0 3821 3821 [data4_0, data4_1]
noncomputable def data5_2 : Block := childBatch 20 0 3711 3821 [data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 20 0 0 3265 [data5_0]
noncomputable def data6_1 : Block := childBatch 20 0 3265 3266 [data5_0, data5_1]
noncomputable def data6_2 : Block := childBatch 20 0 979 3265 [data5_1]
noncomputable def data6_3 : Block := childBatch 20 0 4244 3266 [data5_1, data5_2]
noncomputable def data6_4 : Block := childBatch 20 0 2119 3266 [data5_2]

noncomputable def data7_0 : Block := childBatch 20 0 0 3964 [data6_0]
noncomputable def data7_1 : Block := childBatch 20 0 3964 3965 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 20 0 3157 3965 [data6_1, data6_2]
noncomputable def data7_3 : Block := childBatch 20 0 2346 3964 [data6_2, data6_3]
noncomputable def data7_4 : Block := childBatch 20 0 1491 3965 [data6_3, data6_4]
noncomputable def data7_5 : Block := childBatch 20 0 727 3965 [data6_4]

noncomputable def data8_0 : Block := childBatch 20 0 0 3956 [data7_0]
noncomputable def data8_1 : Block := childBatch 20 0 3956 3956 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 20 0 2563 3956 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 20 0 1245 3957 [data7_2]
noncomputable def data8_4 : Block := childBatch 20 0 5202 3956 [data7_2, data7_3]
noncomputable def data8_5 : Block := childBatch 20 0 3927 3956 [data7_3, data7_4]
noncomputable def data8_6 : Block := childBatch 20 0 2665 3956 [data7_4, data7_5]
noncomputable def data8_7 : Block := childBatch 20 0 1286 3957 [data7_5]

noncomputable def data9_0 : Block := childBatch 20 0 0 3739 [data8_0]
noncomputable def data9_1 : Block := childBatch 20 0 3739 3739 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 20 0 3052 3740 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 20 0 2262 3739 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 20 0 1438 3740 [data8_3, data8_4]
noncomputable def data9_5 : Block := childBatch 20 0 321 3739 [data8_4]
noncomputable def data9_6 : Block := childBatch 20 0 4060 3739 [data8_4, data8_5]
noncomputable def data9_7 : Block := childBatch 20 0 2980 3740 [data8_5, data8_6]
noncomputable def data9_8 : Block := childBatch 20 0 1946 3739 [data8_6, data8_7]
noncomputable def data9_9 : Block := childBatch 20 0 1023 3740 [data8_7]

noncomputable def data10_0 : Block := childBatch 20 0 0 3795 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 20 0 176 3795 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 20 0 265 3795 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 20 0 386 3796 [data9_3, data9_4]
noncomputable def data10_4 : Block := childBatch 20 0 433 3795 [data9_4, data9_5]
noncomputable def data10_5 : Block := childBatch 20 0 471 3795 [data9_5, data9_6]
noncomputable def data10_6 : Block := childBatch 20 0 521 3796 [data9_6, data9_7]
noncomputable def data10_7 : Block := childBatch 20 0 434 3795 [data9_7, data9_8]
noncomputable def data10_8 : Block := childBatch 20 0 311 3795 [data9_8, data9_9]
noncomputable def data10_9 : Block := childBatch 20 0 134 3796 [data9_9]

noncomputable def data11_0 : Block := childBatch 20 0 0 3732 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 20 0 396 3733 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 20 0 772 3733 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 20 0 1082 3732 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 20 0 1487 3733 [data10_4, data10_5]
noncomputable def data11_5 : Block := childBatch 20 0 1958 3733 [data10_5, data10_6]
noncomputable def data11_6 : Block := childBatch 20 0 2322 3732 [data10_6, data10_7]
noncomputable def data11_7 : Block := childBatch 20 0 2609 3733 [data10_7, data10_8]
noncomputable def data11_8 : Block := childBatch 20 0 2977 3733 [data10_8, data10_9]

noncomputable def data12_0 : Block := childBatch 20 0 0 3928 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 20 0 209 3929 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 20 0 576 3928 [data11_2, data11_3]
noncomputable def data12_3 : Block := childBatch 20 0 1072 3929 [data11_3, data11_4]
noncomputable def data12_4 : Block := childBatch 20 0 1638 3928 [data11_4, data11_5]
noncomputable def data12_5 : Block := childBatch 20 0 2089 3929 [data11_5, data11_6]
noncomputable def data12_6 : Block := childBatch 20 0 2470 3928 [data11_6, data11_7]
noncomputable def data12_7 : Block := childBatch 20 0 3037 3929 [data11_7, data11_8]

noncomputable def data13_0 : Block := childBatch 20 0 0 3623 [data12_0]
noncomputable def data13_1 : Block := childBatch 20 0 3623 3623 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 20 0 2978 3624 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 20 0 2499 3623 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 20 0 2272 3624 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 20 0 1858 3623 [data12_4, data12_5]
noncomputable def data13_6 : Block := childBatch 20 0 1402 3624 [data12_5, data12_6]
noncomputable def data13_7 : Block := childBatch 20 0 909 3623 [data12_6, data12_7]
noncomputable def data13_8 : Block := childBatch 20 0 383 3624 [data12_7]

noncomputable def data14_0 : Block := childBatch 20 0 0 3915 [data13_0]
noncomputable def data14_1 : Block := childBatch 20 0 3915 3916 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 20 0 3585 3916 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 20 0 3427 3916 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 20 0 3335 3916 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 20 0 3109 3915 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 20 0 2667 3916 [data13_5, data13_6]
noncomputable def data14_7 : Block := childBatch 20 0 2059 3916 [data13_6, data13_7]
noncomputable def data14_8 : Block := childBatch 20 0 1429 3916 [data13_7, data13_8]
noncomputable def data14_9 : Block := childBatch 20 0 718 3916 [data13_8]

noncomputable def data15_0 : Block := childBatch 20 0 0 4031 [data14_0]
noncomputable def data15_1 : Block := childBatch 20 0 4031 4031 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 20 0 3508 4032 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 20 0 3146 4031 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 20 0 2643 4032 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 20 0 2055 4031 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 20 0 1241 4031 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 20 0 322 4032 [data14_6]
noncomputable def data15_8 : Block := childBatch 20 0 4354 4031 [data14_6, data14_7]
noncomputable def data15_9 : Block := childBatch 20 0 3313 4032 [data14_7, data14_8]
noncomputable def data15_10 : Block := childBatch 20 0 2171 4031 [data14_8, data14_9]
noncomputable def data15_11 : Block := childBatch 20 0 956 4032 [data14_9]

noncomputable def data16_0 : Block := childBatch 20 0 0 3801 [data15_0]
noncomputable def data16_1 : Block := childBatch 20 0 3801 3802 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 20 0 3386 3802 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 20 0 3017 3802 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 20 0 2670 3802 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 20 0 1921 3802 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 20 0 1026 3802 [data15_5]
noncomputable def data16_7 : Block := childBatch 20 0 4828 3801 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 20 0 3651 3802 [data15_6, data15_7]
noncomputable def data16_9 : Block := childBatch 20 0 2476 3802 [data15_7, data15_8]
noncomputable def data16_10 : Block := childBatch 20 0 1232 3802 [data15_8]
noncomputable def data16_11 : Block := childBatch 20 0 5034 3802 [data15_8, data15_9]
noncomputable def data16_12 : Block := childBatch 20 0 3752 3802 [data15_9, data15_10]
noncomputable def data16_13 : Block := childBatch 20 0 2427 3802 [data15_10, data15_11]
noncomputable def data16_14 : Block := childBatch 20 0 1209 3802 [data15_11]

noncomputable def data17_0 : Block := childBatch 20 0 0 3972 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 20 0 674 3973 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 20 0 1354 3973 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 20 0 2012 3972 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 20 0 2483 3973 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 20 0 2620 3973 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 20 0 2542 3973 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 20 0 2392 3972 [data16_7, data16_8]
noncomputable def data17_8 : Block := childBatch 20 0 2127 3973 [data16_8, data16_9]
noncomputable def data17_9 : Block := childBatch 20 0 1806 3973 [data16_9, data16_10]
noncomputable def data17_10 : Block := childBatch 20 0 1553 3973 [data16_10, data16_11]
noncomputable def data17_11 : Block := childBatch 20 0 1231 3972 [data16_11, data16_12]
noncomputable def data17_12 : Block := childBatch 20 0 943 3973 [data16_12, data16_13]
noncomputable def data17_13 : Block := childBatch 20 0 780 3973 [data16_13, data16_14]
noncomputable def data17_14 : Block := childBatch 20 0 460 3973 [data16_14]

noncomputable def data18_0 : Block := childBatch 20 0 0 3831 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 20 0 1257 3832 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 20 0 2426 3832 [data17_2, data17_3, data17_4]
noncomputable def data18_3 : Block := childBatch 20 0 213 3832 [data17_4, data17_5]
noncomputable def data18_4 : Block := childBatch 20 0 477 3832 [data17_5, data17_6]
noncomputable def data18_5 : Block := childBatch 20 0 302 3831 [data17_6]
noncomputable def data18_6 : Block := childBatch 20 0 4133 3832 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 20 0 3772 3832 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 20 0 3365 3832 [data17_8, data17_9]
noncomputable def data18_9 : Block := childBatch 20 0 2917 3832 [data17_9, data17_10]
noncomputable def data18_10 : Block := childBatch 20 0 2413 3831 [data17_10, data17_11]
noncomputable def data18_11 : Block := childBatch 20 0 1893 3832 [data17_11, data17_12]
noncomputable def data18_12 : Block := childBatch 20 0 1241 3832 [data17_12, data17_13]
noncomputable def data18_13 : Block := childBatch 20 0 786 3832 [data17_13, data17_14]
noncomputable def data18_14 : Block := childBatch 20 0 490 3832 [data17_14]

noncomputable def data19_0 : Block := childBatch 20 0 0 3763 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 20 0 1794 3763 [data18_1, data18_2, data18_3]
noncomputable def data19_2 : Block := childBatch 20 0 990 3763 [data18_3, data18_4]
noncomputable def data19_3 : Block := childBatch 20 0 1716 3763 [data18_4, data18_5]
noncomputable def data19_4 : Block := childBatch 20 0 2106 3764 [data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 20 0 2483 3763 [data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 20 0 2853 3763 [data18_7, data18_8]
noncomputable def data19_7 : Block := childBatch 20 0 3127 3763 [data18_8, data18_9]
noncomputable def data19_8 : Block := childBatch 20 0 3137 3764 [data18_9, data18_10]
noncomputable def data19_9 : Block := childBatch 20 0 3061 3763 [data18_10, data18_11]
noncomputable def data19_10 : Block := childBatch 20 0 3050 3763 [data18_11, data18_12]
noncomputable def data19_11 : Block := childBatch 20 0 3104 3763 [data18_12, data18_13]
noncomputable def data19_12 : Block := childBatch 20 0 3236 3764 [data18_13, data18_14]

noncomputable def data20_0 : Block := childBatch 20 0 0 3750 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 20 0 1879 3750 [data19_1, data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 20 0 523 3750 [data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 20 0 1360 3750 [data19_4, data19_5]
noncomputable def data20_4 : Block := childBatch 20 0 2136 3751 [data19_5, data19_6]
noncomputable def data20_5 : Block := childBatch 20 0 2988 3750 [data19_6, data19_7, data19_8]
noncomputable def data20_6 : Block := childBatch 20 0 127 3750 [data19_8, data19_9]
noncomputable def data20_7 : Block := childBatch 20 0 668 3750 [data19_9, data19_10]
noncomputable def data20_8 : Block := childBatch 20 0 1247 3750 [data19_10, data19_11]
noncomputable def data20_9 : Block := childBatch 20 0 1906 3751 [data19_11, data19_12]

noncomputable def data21_0 : Block := childBatch 20 0 0 3712 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 20 0 1938 3712 [data20_1, data20_2, data20_3]
noncomputable def data21_2 : Block := childBatch 20 0 488 3713 [data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 20 0 1837 3712 [data20_4, data20_5, data20_6]
noncomputable def data21_4 : Block := childBatch 20 0 924 3712 [data20_6, data20_7, data20_8]
noncomputable def data21_5 : Block := childBatch 20 0 121 3713 [data20_8, data20_9]

noncomputable def data22_0 : Block := childBatch 20 0 0 3234 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 20 0 833 3235 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 20 0 1531 3235 [data21_2, data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 20 0 766 3235 [data21_4, data21_5]

noncomputable def data23_0 : Block := childBatch 20 0 0 3739 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 20 0 1421 3739 [data22_1, data22_2, data22_3]

noncomputable def data24_0 : Block := childBatch 20 0 0 4025 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 20 0 0 2278 [data24_0]

noncomputable def data26_0 : Block := childBatch 20 0 0 969 [data25_0]

noncomputable def data27_0 : Block := childBatch 20 0 0 230 [data26_0]

noncomputable def data28_0 : Block := childBatch 20 0 0 28 [data27_0]

