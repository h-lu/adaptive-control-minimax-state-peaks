module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S067
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 6423 1042 [Edge16.data19_10, Edge16.data19_11]

noncomputable def data1_0 : Block := childBatch 16 0 0 1526 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2019 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2509 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3023 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2073 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2073 2074 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3164 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3164 3165 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3225 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3225 3226 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1549 3226 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3571 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3571 3571 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2312 3571 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1107 3572 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3883 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3883 3884 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2965 3884 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1948 3884 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 974 3884 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3738 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3738 3738 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 3155 3738 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 2416 3738 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 1680 3738 [data9_3, data9_4]
noncomputable def data10_5 : Block := childBatch 16 0 847 3738 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3746 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3746 3746 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3719 3746 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3700 3746 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3589 3746 [data10_3, data10_4]
noncomputable def data11_5 : Block := childBatch 16 0 3582 3747 [data10_4, data10_5]

noncomputable def data12_0 : Block := childBatch 16 0 0 3890 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 119 3891 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 206 3890 [data11_2, data11_3]
noncomputable def data12_3 : Block := childBatch 16 0 179 3891 [data11_3, data11_4]
noncomputable def data12_4 : Block := childBatch 16 0 151 3890 [data11_4, data11_5]
noncomputable def data12_5 : Block := childBatch 16 0 84 3891 [data11_5]

noncomputable def data13_0 : Block := childBatch 16 0 0 3812 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3812 3813 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3358 3813 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2707 3813 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 2023 3813 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 1360 3813 [data12_4, data12_5]
noncomputable def data13_6 : Block := childBatch 16 0 748 3813 [data12_5]

noncomputable def data14_0 : Block := childBatch 16 0 0 3621 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3621 3621 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2735 3621 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1711 3621 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 577 3621 [data13_3]
noncomputable def data14_5 : Block := childBatch 16 0 4198 3621 [data13_3, data13_4]
noncomputable def data14_6 : Block := childBatch 16 0 3189 3621 [data13_4, data13_5]
noncomputable def data14_7 : Block := childBatch 16 0 2041 3621 [data13_5, data13_6]
noncomputable def data14_8 : Block := childBatch 16 0 865 3621 [data13_6]

noncomputable def data15_0 : Block := childBatch 16 0 0 4002 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 4002 4002 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3703 4003 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 3428 4002 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 3094 4003 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 2477 4002 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 1971 4002 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 1460 4003 [data14_6, data14_7]
noncomputable def data15_8 : Block := childBatch 16 0 965 4002 [data14_7, data14_8]
noncomputable def data15_9 : Block := childBatch 16 0 517 4003 [data14_8]

noncomputable def data16_0 : Block := childBatch 16 0 0 4025 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 4025 4025 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3547 4025 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3103 4025 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2338 4025 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 1632 4025 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 732 4025 [data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 4757 4025 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 3909 4025 [data15_6, data15_7]
noncomputable def data16_9 : Block := childBatch 16 0 2910 4025 [data15_7, data15_8]
noncomputable def data16_10 : Block := childBatch 16 0 2067 4025 [data15_8, data15_9]
noncomputable def data16_11 : Block := childBatch 16 0 1137 4026 [data15_9]

noncomputable def data17_0 : Block := childBatch 16 0 0 3952 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3952 3953 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3414 3953 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3030 3952 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 2559 3953 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 2004 3953 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 1428 3953 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 781 3952 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 185 3953 [data16_7]
noncomputable def data17_9 : Block := childBatch 16 0 4138 3953 [data16_7, data16_8]
noncomputable def data17_10 : Block := childBatch 16 0 3343 3952 [data16_8, data16_9]
noncomputable def data17_11 : Block := childBatch 16 0 2687 3953 [data16_9, data16_10]
noncomputable def data17_12 : Block := childBatch 16 0 1846 3953 [data16_10, data16_11]
noncomputable def data17_13 : Block := childBatch 16 0 998 3953 [data16_11]

noncomputable def data18_0 : Block := childBatch 16 0 0 3842 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 424 3843 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 626 3843 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 645 3843 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 461 3843 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 162 3843 [data17_5]
noncomputable def data18_6 : Block := childBatch 16 0 4005 3843 [data17_5, data17_6]
noncomputable def data18_7 : Block := childBatch 16 0 3660 3842 [data17_6, data17_7]
noncomputable def data18_8 : Block := childBatch 16 0 3307 3843 [data17_7, data17_8]
noncomputable def data18_9 : Block := childBatch 16 0 3050 3843 [data17_8, data17_9]
noncomputable def data18_10 : Block := childBatch 16 0 2745 3843 [data17_9, data17_10]
noncomputable def data18_11 : Block := childBatch 16 0 2295 3843 [data17_10, data17_11]
noncomputable def data18_12 : Block := childBatch 16 0 1764 3843 [data17_11, data17_12]
noncomputable def data18_13 : Block := childBatch 16 0 1260 3843 [data17_12, data17_13]
noncomputable def data18_14 : Block := childBatch 16 0 648 3843 [data17_13]

noncomputable def data19_0 : Block := childBatch 16 0 0 3957 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1320 3957 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 2285 3958 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 3059 3957 [data18_3, data18_4, data18_5]
noncomputable def data19_4 : Block := childBatch 16 0 425 3958 [data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 16 0 1027 3957 [data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 1600 3958 [data18_7, data18_8]
noncomputable def data19_7 : Block := childBatch 16 0 2324 3957 [data18_8, data18_9]
noncomputable def data19_8 : Block := childBatch 16 0 2857 3958 [data18_9, data18_10]
noncomputable def data19_9 : Block := childBatch 16 0 3319 3957 [data18_10, data18_11]
noncomputable def data19_10 : Block := childBatch 16 0 3595 3958 [data18_11, data18_12, data18_13]
noncomputable def data19_11 : Block := childBatch 16 0 82 3957 [data18_13, data18_14]
noncomputable def data19_12 : Block := childBatch 16 0 57 3958 [data18_14]

noncomputable def data20_0 : Block := childBatch 16 0 0 3937 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1340 3937 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 2537 3938 [data19_2, data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 1114 3937 [data19_4, data19_5]
noncomputable def data20_4 : Block := childBatch 16 0 2297 3937 [data19_5, data19_6, data19_7]
noncomputable def data20_5 : Block := childBatch 16 0 845 3938 [data19_7, data19_8]
noncomputable def data20_6 : Block := childBatch 16 0 2112 3937 [data19_8, data19_9, data19_10]
noncomputable def data20_7 : Block := childBatch 16 0 550 3937 [data19_10, data19_11]
noncomputable def data20_8 : Block := childBatch 16 0 1676 3938 [data19_11, data19_12]

noncomputable def data21_0 : Block := childBatch 16 0 0 3715 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1303 3716 [data20_1, data20_2, data20_3]
noncomputable def data21_2 : Block := childBatch 16 0 412 3715 [data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 16 0 1448 3716 [data20_4, data20_5]
noncomputable def data21_4 : Block := childBatch 16 0 2514 3715 [data20_5, data20_6, data20_7]
noncomputable def data21_5 : Block := childBatch 16 0 1069 3716 [data20_7, data20_8]

noncomputable def data22_0 : Block := childBatch 16 0 0 3380 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1355 3380 [data21_1, data21_2, data21_3]
noncomputable def data22_2 : Block := childBatch 16 0 357 3380 [data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 16 0 1225 3381 [data21_4, data21_5]

noncomputable def data23_0 : Block := childBatch 16 0 0 3868 [data22_0, data22_1, data22_2]
noncomputable def data23_1 : Block := childBatch 16 0 153 3869 [data22_2, data22_3]

noncomputable def data24_0 : Block := childBatch 16 0 0 3958 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 1858 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 749 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 159 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 17 [data27_0]

