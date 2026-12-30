module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S038
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1805 1042 [Edge16.data19_6]

noncomputable def data1_0 : Block := childBatch 16 0 0 1586 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2158 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2656 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3180 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2113 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2113 2114 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3226 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 26 3226 [data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3344 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3344 3344 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1629 3345 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3755 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3755 3756 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2622 3756 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1258 3756 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3473 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3473 3473 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 1740 3473 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 24 3473 [data8_2]
noncomputable def data9_4 : Block := childBatch 16 0 3497 3473 [data8_2, data8_3]
noncomputable def data9_5 : Block := childBatch 16 0 1749 3474 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3545 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3545 3545 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2984 3545 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 2480 3545 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 1844 3545 [data9_3, data9_4]
noncomputable def data10_5 : Block := childBatch 16 0 1253 3545 [data9_4, data9_5]
noncomputable def data10_6 : Block := childBatch 16 0 615 3545 [data9_5]

noncomputable def data11_0 : Block := childBatch 16 0 0 3686 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3686 3687 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3549 3687 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3396 3686 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3346 3687 [data10_3, data10_4]
noncomputable def data11_5 : Block := childBatch 16 0 3246 3687 [data10_4, data10_5]
noncomputable def data11_6 : Block := childBatch 16 0 3312 3687 [data10_5, data10_6]

noncomputable def data12_0 : Block := childBatch 16 0 0 3576 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3576 3576 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3382 3576 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3193 3577 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3124 3576 [data11_3, data11_4]
noncomputable def data12_5 : Block := childBatch 16 0 3135 3576 [data11_4, data11_5]
noncomputable def data12_6 : Block := childBatch 16 0 3188 3577 [data11_5, data11_6]

noncomputable def data13_0 : Block := childBatch 16 0 0 3718 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3718 3718 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3631 3718 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 3344 3718 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 3252 3718 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 3347 3718 [data12_4, data12_5]
noncomputable def data13_6 : Block := childBatch 16 0 3483 3719 [data12_5, data12_6]

noncomputable def data14_0 : Block := childBatch 16 0 0 3966 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3966 3966 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3379 3966 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2780 3966 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 2101 3966 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1452 3966 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 923 3966 [data13_5, data13_6]
noncomputable def data14_7 : Block := childBatch 16 0 426 3966 [data13_6]

noncomputable def data15_0 : Block := childBatch 16 0 0 3855 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3855 3855 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2996 3855 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2006 3856 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 1075 3855 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 74 3855 [data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 3929 3856 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 2889 3855 [data14_5, data14_6]
noncomputable def data15_8 : Block := childBatch 16 0 1888 3855 [data14_6, data14_7]
noncomputable def data15_9 : Block := childBatch 16 0 1025 3856 [data14_7]

noncomputable def data16_0 : Block := childBatch 16 0 0 4032 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 4032 4032 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3800 4032 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3433 4032 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 3068 4032 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2784 4032 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 2409 4032 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 1927 4032 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 1697 4032 [data15_7, data15_8]
noncomputable def data16_9 : Block := childBatch 16 0 1273 4032 [data15_8, data15_9]
noncomputable def data16_10 : Block := childBatch 16 0 711 4032 [data15_9]

noncomputable def data17_0 : Block := childBatch 16 0 0 3724 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3724 3724 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 2961 3724 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 2285 3724 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 1538 3725 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 957 3724 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 325 3724 [data16_5]
noncomputable def data17_7 : Block := childBatch 16 0 4049 3724 [data16_5, data16_6]
noncomputable def data17_8 : Block := childBatch 16 0 3490 3725 [data16_6, data16_7]
noncomputable def data17_9 : Block := childBatch 16 0 2826 3724 [data16_7, data16_8]
noncomputable def data17_10 : Block := childBatch 16 0 2182 3724 [data16_8, data16_9]
noncomputable def data17_11 : Block := childBatch 16 0 1436 3724 [data16_9, data16_10]
noncomputable def data17_12 : Block := childBatch 16 0 812 3725 [data16_10]

noncomputable def data18_0 : Block := childBatch 16 0 0 3736 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 71 3737 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 180 3737 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 328 3736 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 523 3737 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 829 3737 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 965 3736 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 1045 3737 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 1099 3737 [data17_8, data17_9]
noncomputable def data18_9 : Block := childBatch 16 0 1033 3736 [data17_9, data17_10]
noncomputable def data18_10 : Block := childBatch 16 0 831 3737 [data17_10, data17_11]
noncomputable def data18_11 : Block := childBatch 16 0 622 3737 [data17_11, data17_12]
noncomputable def data18_12 : Block := childBatch 16 0 400 3737 [data17_12]

noncomputable def data19_0 : Block := childBatch 16 0 0 3958 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 480 3959 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1115 3958 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 1718 3959 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 2324 3958 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 2915 3959 [data18_5, data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 245 3958 [data18_7, data18_8]
noncomputable def data19_7 : Block := childBatch 16 0 908 3959 [data18_8, data18_9]
noncomputable def data19_8 : Block := childBatch 16 0 1724 3958 [data18_9, data18_10]
noncomputable def data19_9 : Block := childBatch 16 0 2471 3959 [data18_10, data18_11]
noncomputable def data19_10 : Block := childBatch 16 0 3123 3959 [data18_11, data18_12]

noncomputable def data20_0 : Block := childBatch 16 0 0 3752 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 769 3753 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 1510 3753 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 2110 3753 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 2753 3752 [data19_4, data19_5, data19_6]
noncomputable def data20_5 : Block := childBatch 16 0 450 3753 [data19_6, data19_7]
noncomputable def data20_6 : Block := childBatch 16 0 1281 3753 [data19_7, data19_8]
noncomputable def data20_7 : Block := childBatch 16 0 2097 3753 [data19_8, data19_9]
noncomputable def data20_8 : Block := childBatch 16 0 2838 3753 [data19_9, data19_10]

noncomputable def data21_0 : Block := childBatch 16 0 0 3479 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 671 3479 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1222 3480 [data20_2, data20_3]
noncomputable def data21_3 : Block := childBatch 16 0 1724 3479 [data20_3, data20_4]
noncomputable def data21_4 : Block := childBatch 16 0 2202 3480 [data20_4, data20_5]
noncomputable def data21_5 : Block := childBatch 16 0 2768 3479 [data20_5, data20_6, data20_7]
noncomputable def data21_6 : Block := childBatch 16 0 909 3480 [data20_7, data20_8]

noncomputable def data22_0 : Block := childBatch 16 0 0 3941 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1708 3942 [data21_1, data21_2, data21_3]
noncomputable def data22_2 : Block := childBatch 16 0 639 3941 [data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 16 0 2198 3942 [data21_4, data21_5, data21_6]

noncomputable def data23_0 : Block := childBatch 16 0 0 3444 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 922 3444 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 16 0 1564 3445 [data22_2, data22_3]

noncomputable def data24_0 : Block := childBatch 16 0 0 3205 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 1222 3205 [data23_1, data23_2]

noncomputable def data25_0 : Block := childBatch 16 0 0 3251 [data24_0, data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 1111 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 287 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 14 [data27_0]

