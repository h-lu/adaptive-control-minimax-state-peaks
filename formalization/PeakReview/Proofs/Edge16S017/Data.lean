module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 5321 1042 [Edge16.data19_2, Edge16.data19_3]

noncomputable def data1_0 : Block := childBatch 16 0 0 1486 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1854 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2201 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2789 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2021 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2021 2022 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3132 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3132 3133 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3212 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3212 3213 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1638 3213 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3466 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3466 3466 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2310 3466 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1206 3466 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3562 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3562 3562 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2669 3562 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1778 3562 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 850 3563 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3956 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 106 3957 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 232 3957 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 154 3957 [data9_3, data9_4]
noncomputable def data10_4 : Block := childBatch 16 0 74 3957 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3405 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3405 3406 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 2526 3406 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 1707 3405 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 938 3406 [data10_3, data10_4]
noncomputable def data11_5 : Block := childBatch 16 0 370 3406 [data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3541 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3541 3542 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3342 3542 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3193 3542 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3087 3542 [data11_3, data11_4]
noncomputable def data12_5 : Block := childBatch 16 0 3200 3542 [data11_4, data11_5]

noncomputable def data13_0 : Block := childBatch 16 0 0 3523 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3523 3523 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2781 3523 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2084 3523 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1585 3523 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 1062 3523 [data12_4, data12_5]
noncomputable def data13_6 : Block := childBatch 16 0 516 3524 [data12_5]

noncomputable def data14_0 : Block := childBatch 16 0 0 3611 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3611 3612 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2461 3612 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1400 3612 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 325 3612 [data13_3]
noncomputable def data14_5 : Block := childBatch 16 0 3937 3612 [data13_3, data13_4]
noncomputable def data14_6 : Block := childBatch 16 0 2856 3612 [data13_4, data13_5]
noncomputable def data14_7 : Block := childBatch 16 0 1882 3612 [data13_5, data13_6]
noncomputable def data14_8 : Block := childBatch 16 0 911 3612 [data13_6]

noncomputable def data15_0 : Block := childBatch 16 0 0 3982 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3982 3982 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3657 3982 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 3182 3982 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2672 3982 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 2247 3982 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 1842 3982 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 1421 3982 [data14_6, data14_7]
noncomputable def data15_8 : Block := childBatch 16 0 944 3982 [data14_7, data14_8]
noncomputable def data15_9 : Block := childBatch 16 0 507 3982 [data14_8]

noncomputable def data16_0 : Block := childBatch 16 0 0 3859 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3859 3859 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3453 3860 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2866 3859 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2165 3860 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 1506 3859 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 723 3859 [data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 4582 3860 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 3797 3859 [data15_6, data15_7]
noncomputable def data16_9 : Block := childBatch 16 0 2931 3860 [data15_7, data15_8]
noncomputable def data16_10 : Block := childBatch 16 0 1946 3859 [data15_8, data15_9]
noncomputable def data16_11 : Block := childBatch 16 0 964 3860 [data15_9]

noncomputable def data17_0 : Block := childBatch 16 0 0 3838 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3838 3839 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3695 3839 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3475 3839 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 3231 3839 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 2974 3839 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 2680 3838 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 2447 3839 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 2203 3839 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 1741 3839 [data16_8, data16_9]
noncomputable def data17_10 : Block := childBatch 16 0 1409 3839 [data16_9, data16_10]
noncomputable def data17_11 : Block := childBatch 16 0 917 3839 [data16_10, data16_11]
noncomputable def data17_12 : Block := childBatch 16 0 469 3839 [data16_11]

noncomputable def data18_0 : Block := childBatch 16 0 0 3893 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 384 3894 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 334 3894 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 416 3894 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 614 3894 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 884 3894 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 968 3893 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 1107 3894 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 1090 3894 [data17_8, data17_9]
noncomputable def data18_9 : Block := childBatch 16 0 917 3894 [data17_9, data17_10]
noncomputable def data18_10 : Block := childBatch 16 0 812 3894 [data17_10, data17_11]
noncomputable def data18_11 : Block := childBatch 16 0 535 3894 [data17_11, data17_12]
noncomputable def data18_12 : Block := childBatch 16 0 284 3894 [data17_12]

noncomputable def data19_0 : Block := childBatch 16 0 0 3808 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 631 3809 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1235 3808 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 1920 3809 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 2558 3808 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 3211 3809 [data18_5, data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 80 3809 [data18_7, data18_8]
noncomputable def data19_7 : Block := childBatch 16 0 168 3808 [data18_8, data18_9]
noncomputable def data19_8 : Block := childBatch 16 0 194 3809 [data18_9, data18_10]
noncomputable def data19_9 : Block := childBatch 16 0 158 3808 [data18_10, data18_11]
noncomputable def data19_10 : Block := childBatch 16 0 55 3809 [data18_11, data18_12]
noncomputable def data19_11 : Block := childBatch 16 0 43 3809 [data18_12]

noncomputable def data20_0 : Block := childBatch 16 0 0 3975 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1737 3976 [data19_1, data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 794 3976 [data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 2171 3976 [data19_4, data19_5, data19_6]
noncomputable def data20_4 : Block := childBatch 16 0 147 3975 [data19_6, data19_7]
noncomputable def data20_5 : Block := childBatch 16 0 978 3976 [data19_7, data19_8]
noncomputable def data20_6 : Block := childBatch 16 0 1701 3976 [data19_8, data19_9]
noncomputable def data20_7 : Block := childBatch 16 0 2292 3976 [data19_9, data19_10]
noncomputable def data20_8 : Block := childBatch 16 0 2810 3976 [data19_10, data19_11]

noncomputable def data21_0 : Block := childBatch 16 0 0 3713 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1656 3713 [data20_1, data20_2, data20_3]
noncomputable def data21_2 : Block := childBatch 16 0 1209 3713 [data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 16 0 2479 3713 [data20_4, data20_5, data20_6]
noncomputable def data21_4 : Block := childBatch 16 0 1044 3713 [data20_6, data20_7]
noncomputable def data21_5 : Block := childBatch 16 0 1931 3714 [data20_7, data20_8]

noncomputable def data22_0 : Block := childBatch 16 0 0 3207 [data21_0, data21_1, data21_2]
noncomputable def data22_1 : Block := childBatch 16 0 293 3208 [data21_2, data21_3]
noncomputable def data22_2 : Block := childBatch 16 0 1372 3208 [data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 16 0 2129 3208 [data21_4, data21_5]

noncomputable def data23_0 : Block := childBatch 16 0 0 2961 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1007 2961 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 16 0 1730 2962 [data22_2, data22_3]

noncomputable def data24_0 : Block := childBatch 16 0 0 2951 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 1267 2952 [data23_1, data23_2]

noncomputable def data25_0 : Block := childBatch 16 0 0 2139 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 16 0 459 2139 [data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 2316 [data25_0, data25_1]

noncomputable def data27_0 : Block := childBatch 16 0 0 782 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 317 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 18 [data28_0]

