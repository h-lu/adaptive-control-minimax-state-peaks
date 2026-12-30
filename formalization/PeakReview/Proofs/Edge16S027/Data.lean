module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S027
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3131 1041 [Edge16.data19_4]

noncomputable def data1_0 : Block := childBatch 16 0 0 1538 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2038 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2462 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2791 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3413 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2532 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2532 2533 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3820 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3820 3820 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3704 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3704 3704 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1846 3704 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3639 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3639 3639 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2343 3639 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1220 3639 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3958 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3958 3959 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 3948 3958 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 3918 3959 [data9_2, data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3957 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3957 3958 [data10_0, data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 65 3957 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 32 3958 [data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3528 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3528 3529 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 2440 3529 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 1394 3529 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 604 3529 [data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3852 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3852 3853 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3100 3853 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2275 3852 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1616 3853 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 874 3853 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3916 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3916 3916 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2657 3917 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1348 3916 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 16 3916 [data13_3]
noncomputable def data14_5 : Block := childBatch 16 0 3932 3917 [data13_3, data13_4]
noncomputable def data14_6 : Block := childBatch 16 0 2497 3916 [data13_4, data13_5]
noncomputable def data14_7 : Block := childBatch 16 0 1276 3917 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3807 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3807 3808 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2356 3808 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 813 3808 [data14_2]
noncomputable def data15_4 : Block := childBatch 16 0 4621 3808 [data14_2, data14_3]
noncomputable def data15_5 : Block := childBatch 16 0 3180 3807 [data14_3, data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 1682 3808 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 217 3808 [data14_5]
noncomputable def data15_8 : Block := childBatch 16 0 4025 3808 [data14_5, data14_6]
noncomputable def data15_9 : Block := childBatch 16 0 2707 3808 [data14_6, data14_7]
noncomputable def data15_10 : Block := childBatch 16 0 1352 3808 [data14_7]

noncomputable def data16_0 : Block := childBatch 16 0 0 3878 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3878 3878 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2706 3878 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 1454 3878 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 338 3878 [data15_3]
noncomputable def data16_5 : Block := childBatch 16 0 4216 3878 [data15_3, data15_4]
noncomputable def data16_6 : Block := childBatch 16 0 3008 3878 [data15_4, data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 1848 3878 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 750 3878 [data15_6]
noncomputable def data16_9 : Block := childBatch 16 0 4628 3878 [data15_6, data15_7]
noncomputable def data16_10 : Block := childBatch 16 0 3658 3878 [data15_7, data15_8]
noncomputable def data16_11 : Block := childBatch 16 0 2605 3878 [data15_8, data15_9]
noncomputable def data16_12 : Block := childBatch 16 0 1633 3878 [data15_9, data15_10]
noncomputable def data16_13 : Block := childBatch 16 0 823 3878 [data15_10]

noncomputable def data17_0 : Block := childBatch 16 0 0 3824 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3824 3824 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 2881 3825 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 1855 3824 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 880 3825 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 26 3824 [data16_4]
noncomputable def data17_6 : Block := childBatch 16 0 3850 3825 [data16_4, data16_5]
noncomputable def data17_7 : Block := childBatch 16 0 3106 3824 [data16_5, data16_6]
noncomputable def data17_8 : Block := childBatch 16 0 2156 3825 [data16_6, data16_7]
noncomputable def data17_9 : Block := childBatch 16 0 1290 3824 [data16_7, data16_8]
noncomputable def data17_10 : Block := childBatch 16 0 498 3825 [data16_8]
noncomputable def data17_11 : Block := childBatch 16 0 4323 3824 [data16_8, data16_9]
noncomputable def data17_12 : Block := childBatch 16 0 3716 3825 [data16_9, data16_10]
noncomputable def data17_13 : Block := childBatch 16 0 2890 3824 [data16_10, data16_11]
noncomputable def data17_14 : Block := childBatch 16 0 2155 3825 [data16_11, data16_12]
noncomputable def data17_15 : Block := childBatch 16 0 1441 3824 [data16_12, data16_13]
noncomputable def data17_16 : Block := childBatch 16 0 724 3825 [data16_13]

noncomputable def data18_0 : Block := childBatch 16 0 0 3855 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3855 3855 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 16 0 3262 3856 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 16 0 2534 3855 [data17_2, data17_3]
noncomputable def data18_4 : Block := childBatch 16 0 1688 3856 [data17_3, data17_4]
noncomputable def data18_5 : Block := childBatch 16 0 837 3855 [data17_4, data17_5]
noncomputable def data18_6 : Block := childBatch 16 0 40 3856 [data17_5]
noncomputable def data18_7 : Block := childBatch 16 0 3896 3855 [data17_5, data17_6]
noncomputable def data18_8 : Block := childBatch 16 0 2948 3856 [data17_6, data17_7]
noncomputable def data18_9 : Block := childBatch 16 0 2104 3855 [data17_7, data17_8]
noncomputable def data18_10 : Block := childBatch 16 0 1353 3855 [data17_8, data17_9]
noncomputable def data18_11 : Block := childBatch 16 0 618 3856 [data17_9, data17_10]
noncomputable def data18_12 : Block := childBatch 16 0 7 3855 [data17_10]
noncomputable def data18_13 : Block := childBatch 16 0 3862 3856 [data17_10, data17_11]
noncomputable def data18_14 : Block := childBatch 16 0 3156 3855 [data17_11, data17_12]
noncomputable def data18_15 : Block := childBatch 16 0 2642 3856 [data17_12, data17_13]
noncomputable def data18_16 : Block := childBatch 16 0 2179 3855 [data17_13, data17_14]
noncomputable def data18_17 : Block := childBatch 16 0 1621 3856 [data17_14, data17_15]
noncomputable def data18_18 : Block := childBatch 16 0 1054 3855 [data17_15, data17_16]
noncomputable def data18_19 : Block := childBatch 16 0 515 3856 [data17_16]

noncomputable def data19_0 : Block := childBatch 16 0 0 3976 [data18_0]
noncomputable def data19_1 : Block := childBatch 16 0 3976 3977 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 16 0 3895 3977 [data18_1, data18_2]
noncomputable def data19_3 : Block := childBatch 16 0 3794 3977 [data18_2, data18_3]
noncomputable def data19_4 : Block := childBatch 16 0 3664 3977 [data18_3, data18_4]
noncomputable def data19_5 : Block := childBatch 16 0 3687 3976 [data18_4, data18_5]
noncomputable def data19_6 : Block := childBatch 16 0 3615 3977 [data18_5, data18_6]
noncomputable def data19_7 : Block := childBatch 16 0 3614 3977 [data18_6, data18_7]
noncomputable def data19_8 : Block := childBatch 16 0 3235 3977 [data18_7, data18_8]
noncomputable def data19_9 : Block := childBatch 16 0 3031 3977 [data18_8, data18_9]
noncomputable def data19_10 : Block := childBatch 16 0 2921 3976 [data18_9, data18_10]
noncomputable def data19_11 : Block := childBatch 16 0 2865 3977 [data18_10, data18_11]
noncomputable def data19_12 : Block := childBatch 16 0 2788 3977 [data18_11, data18_12]
noncomputable def data19_13 : Block := childBatch 16 0 2950 3977 [data18_12, data18_13]
noncomputable def data19_14 : Block := childBatch 16 0 3112 3977 [data18_13, data18_14]
noncomputable def data19_15 : Block := childBatch 16 0 3233 3976 [data18_14, data18_15]
noncomputable def data19_16 : Block := childBatch 16 0 3373 3977 [data18_15, data18_16]
noncomputable def data19_17 : Block := childBatch 16 0 3431 3977 [data18_16, data18_17]
noncomputable def data19_18 : Block := childBatch 16 0 3648 3977 [data18_17, data18_18, data18_19]
noncomputable def data19_19 : Block := childBatch 16 0 17 3977 [data18_19]

noncomputable def data20_0 : Block := childBatch 16 0 0 3982 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 369 3983 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 858 3982 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 1196 3983 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 1552 3983 [data19_4, data19_5]
noncomputable def data20_5 : Block := childBatch 16 0 2025 3982 [data19_5, data19_6]
noncomputable def data20_6 : Block := childBatch 16 0 2401 3983 [data19_6, data19_7]
noncomputable def data20_7 : Block := childBatch 16 0 2836 3983 [data19_7, data19_8]
noncomputable def data20_8 : Block := childBatch 16 0 3259 3982 [data19_8, data19_9, data19_10]
noncomputable def data20_9 : Block := childBatch 16 0 8 3983 [data19_10, data19_11]
noncomputable def data20_10 : Block := childBatch 16 0 474 3983 [data19_11, data19_12]
noncomputable def data20_11 : Block := childBatch 16 0 980 3982 [data19_12, data19_13]
noncomputable def data20_12 : Block := childBatch 16 0 1542 3983 [data19_13, data19_14]
noncomputable def data20_13 : Block := childBatch 16 0 2255 3983 [data19_14, data19_15]
noncomputable def data20_14 : Block := childBatch 16 0 3075 3982 [data19_15, data19_16, data19_17]
noncomputable def data20_15 : Block := childBatch 16 0 674 3983 [data19_17, data19_18]
noncomputable def data20_16 : Block := childBatch 16 0 1638 3983 [data19_18, data19_19]

noncomputable def data21_0 : Block := childBatch 16 0 0 3822 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 991 3823 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1905 3822 [data20_2, data20_3]
noncomputable def data21_3 : Block := childBatch 16 0 2784 3823 [data20_3, data20_4, data20_5]
noncomputable def data21_4 : Block := childBatch 16 0 338 3822 [data20_5, data20_6]
noncomputable def data21_5 : Block := childBatch 16 0 856 3823 [data20_6, data20_7]
noncomputable def data21_6 : Block := childBatch 16 0 1421 3822 [data20_7, data20_8]
noncomputable def data21_7 : Block := childBatch 16 0 1955 3823 [data20_8, data20_9]
noncomputable def data21_8 : Block := childBatch 16 0 2429 3822 [data20_9, data20_10]
noncomputable def data21_9 : Block := childBatch 16 0 2968 3823 [data20_10, data20_11, data20_12]
noncomputable def data21_10 : Block := childBatch 16 0 56 3822 [data20_12, data20_13]
noncomputable def data21_11 : Block := childBatch 16 0 581 3823 [data20_13, data20_14]
noncomputable def data21_12 : Block := childBatch 16 0 1239 3822 [data20_14, data20_15]
noncomputable def data21_13 : Block := childBatch 16 0 2035 3823 [data20_15, data20_16]

noncomputable def data22_0 : Block := childBatch 16 0 0 3837 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1811 3838 [data21_1, data21_2, data21_3]
noncomputable def data22_2 : Block := childBatch 16 0 619 3838 [data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 16 0 1717 3838 [data21_4, data21_5]
noncomputable def data22_4 : Block := childBatch 16 0 2892 3838 [data21_5, data21_6, data21_7]
noncomputable def data22_5 : Block := childBatch 16 0 669 3838 [data21_7, data21_8]
noncomputable def data22_6 : Block := childBatch 16 0 1446 3838 [data21_8, data21_9]
noncomputable def data22_7 : Block := childBatch 16 0 2232 3838 [data21_9, data21_10, data21_11]
noncomputable def data22_8 : Block := childBatch 16 0 188 3838 [data21_11, data21_12]
noncomputable def data22_9 : Block := childBatch 16 0 1465 3838 [data21_12, data21_13]

noncomputable def data23_0 : Block := childBatch 16 0 0 3681 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1335 3681 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 16 0 2501 3682 [data22_2, data22_3, data22_4]
noncomputable def data23_3 : Block := childBatch 16 0 445 3681 [data22_4, data22_5]
noncomputable def data23_4 : Block := childBatch 16 0 835 3681 [data22_5, data22_6]
noncomputable def data23_5 : Block := childBatch 16 0 1000 3682 [data22_6, data22_7]
noncomputable def data23_6 : Block := childBatch 16 0 1339 3681 [data22_7, data22_8]
noncomputable def data23_7 : Block := childBatch 16 0 1912 3682 [data22_8, data22_9]

noncomputable def data24_0 : Block := childBatch 16 0 0 3641 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 885 3641 [data23_1, data23_2]
noncomputable def data24_2 : Block := childBatch 16 0 1522 3641 [data23_2, data23_3]
noncomputable def data24_3 : Block := childBatch 16 0 1799 3642 [data23_3, data23_4]
noncomputable def data24_4 : Block := childBatch 16 0 1902 3641 [data23_4, data23_5]
noncomputable def data24_5 : Block := childBatch 16 0 2050 3641 [data23_5, data23_6]
noncomputable def data24_6 : Block := childBatch 16 0 2156 3642 [data23_6, data23_7]

noncomputable def data25_0 : Block := childBatch 16 0 0 3570 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 16 0 1556 3570 [data24_1, data24_2, data24_3]
noncomputable def data25_2 : Block := childBatch 16 0 32 3570 [data24_3, data24_4]
noncomputable def data25_3 : Block := childBatch 16 0 696 3570 [data24_4, data24_5]
noncomputable def data25_4 : Block := childBatch 16 0 1332 3571 [data24_5, data24_6]

noncomputable def data26_0 : Block := childBatch 16 0 0 3604 [data25_0, data25_1]
noncomputable def data26_1 : Block := childBatch 16 0 1959 3604 [data25_1, data25_2, data25_3]
noncomputable def data26_2 : Block := childBatch 16 0 1016 3604 [data25_3, data25_4]

noncomputable def data27_0 : Block := childBatch 16 0 0 2239 [data26_0, data26_1]
noncomputable def data27_1 : Block := childBatch 16 0 1091 2240 [data26_1, data26_2]

noncomputable def data28_0 : Block := childBatch 16 0 0 1309 [data27_0, data27_1]

noncomputable def data29_0 : Block := childBatch 16 0 0 143 [data28_0]

noncomputable def data30_0 : Block := childBatch 16 0 0 15 [data29_0]

