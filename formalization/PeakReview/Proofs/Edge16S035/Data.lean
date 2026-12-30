module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S035
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4996 1042 [Edge16.data19_5]

noncomputable def data1_0 : Block := childBatch 16 0 0 1540 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2014 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2427 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2886 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3770 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2834 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2834 2835 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2896 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2896 2896 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1395 2896 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3140 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3140 3141 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2072 3140 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 977 3141 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3371 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3371 3371 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2549 3372 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1749 3371 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 942 3372 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3825 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3825 3825 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 3738 3826 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 3706 3825 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 3686 3826 [data9_3, data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3914 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3914 3915 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3816 3914 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3774 3915 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3768 3915 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 4020 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 4020 4021 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3871 4020 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3754 4021 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3664 4021 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 4027 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 4027 4028 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3376 4028 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2612 4027 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1799 4028 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 932 4028 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3775 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3775 3775 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2575 3775 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1359 3775 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 29 3775 [data13_3]
noncomputable def data14_5 : Block := childBatch 16 0 3804 3775 [data13_3, data13_4]
noncomputable def data14_6 : Block := childBatch 16 0 2417 3775 [data13_4, data13_5]
noncomputable def data14_7 : Block := childBatch 16 0 1063 3776 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3807 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3807 3807 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2969 3808 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1904 3807 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 833 3808 [data14_3]
noncomputable def data15_5 : Block := childBatch 16 0 4641 3807 [data14_3, data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 3579 3807 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 2514 3808 [data14_5, data14_6]
noncomputable def data15_8 : Block := childBatch 16 0 1631 3807 [data14_6, data14_7]
noncomputable def data15_9 : Block := childBatch 16 0 809 3808 [data14_7]

noncomputable def data16_0 : Block := childBatch 16 0 0 3989 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3989 3990 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3316 3989 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2500 3990 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 1632 3989 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 857 3990 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 66 3990 [data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 4056 3989 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 3180 3990 [data15_6, data15_7]
noncomputable def data16_9 : Block := childBatch 16 0 2363 3989 [data15_7, data15_8]
noncomputable def data16_10 : Block := childBatch 16 0 1555 3990 [data15_8, data15_9]
noncomputable def data16_11 : Block := childBatch 16 0 840 3990 [data15_9]

noncomputable def data17_0 : Block := childBatch 16 0 0 3878 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3878 3878 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3309 3879 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 2747 3878 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 1972 3879 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 1156 3878 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 389 3879 [data16_5]
noncomputable def data17_7 : Block := childBatch 16 0 4268 3878 [data16_5, data16_6]
noncomputable def data17_8 : Block := childBatch 16 0 3595 3878 [data16_6, data16_7]
noncomputable def data17_9 : Block := childBatch 16 0 2922 3879 [data16_7, data16_8]
noncomputable def data17_10 : Block := childBatch 16 0 2384 3878 [data16_8, data16_9]
noncomputable def data17_11 : Block := childBatch 16 0 1753 3879 [data16_9, data16_10]
noncomputable def data17_12 : Block := childBatch 16 0 1154 3878 [data16_10, data16_11]
noncomputable def data17_13 : Block := childBatch 16 0 596 3879 [data16_11]

noncomputable def data18_0 : Block := childBatch 16 0 0 3883 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3883 3883 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 16 0 3567 3883 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 16 0 3337 3883 [data17_2, data17_3]
noncomputable def data18_4 : Block := childBatch 16 0 2929 3883 [data17_3, data17_4]
noncomputable def data18_5 : Block := childBatch 16 0 2452 3883 [data17_4, data17_5]
noncomputable def data18_6 : Block := childBatch 16 0 2012 3883 [data17_5, data17_6]
noncomputable def data18_7 : Block := childBatch 16 0 1614 3883 [data17_6, data17_7]
noncomputable def data18_8 : Block := childBatch 16 0 1230 3883 [data17_7, data17_8]
noncomputable def data18_9 : Block := childBatch 16 0 985 3883 [data17_8, data17_9]
noncomputable def data18_10 : Block := childBatch 16 0 873 3883 [data17_9, data17_10]
noncomputable def data18_11 : Block := childBatch 16 0 724 3883 [data17_10, data17_11]
noncomputable def data18_12 : Block := childBatch 16 0 620 3883 [data17_11, data17_12]
noncomputable def data18_13 : Block := childBatch 16 0 420 3883 [data17_12, data17_13]
noncomputable def data18_14 : Block := childBatch 16 0 310 3883 [data17_13]

noncomputable def data19_0 : Block := childBatch 16 0 0 3946 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 208 3946 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 559 3946 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 938 3946 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 1205 3946 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 1412 3946 [data18_5, data18_6]
noncomputable def data19_6 : Block := childBatch 16 0 1542 3947 [data18_6, data18_7]
noncomputable def data19_7 : Block := childBatch 16 0 1704 3946 [data18_7, data18_8]
noncomputable def data19_8 : Block := childBatch 16 0 1909 3946 [data18_8, data18_9]
noncomputable def data19_9 : Block := childBatch 16 0 2226 3946 [data18_9, data18_10]
noncomputable def data19_10 : Block := childBatch 16 0 2528 3946 [data18_10, data18_11]
noncomputable def data19_11 : Block := childBatch 16 0 2754 3946 [data18_11, data18_12]
noncomputable def data19_12 : Block := childBatch 16 0 2824 3946 [data18_12, data18_13]
noncomputable def data19_13 : Block := childBatch 16 0 3088 3947 [data18_13, data18_14]

noncomputable def data20_0 : Block := childBatch 16 0 0 3759 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 225 3759 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 806 3759 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 1232 3759 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 1585 3759 [data19_4, data19_5]
noncomputable def data20_5 : Block := childBatch 16 0 1893 3759 [data19_5, data19_6]
noncomputable def data20_6 : Block := childBatch 16 0 2223 3759 [data19_6, data19_7]
noncomputable def data20_7 : Block := childBatch 16 0 2629 3759 [data19_7, data19_8]
noncomputable def data20_8 : Block := childBatch 16 0 2789 3759 [data19_8, data19_9]
noncomputable def data20_9 : Block := childBatch 16 0 2914 3759 [data19_9, data19_10]
noncomputable def data20_10 : Block := childBatch 16 0 3023 3759 [data19_10, data19_11]
noncomputable def data20_11 : Block := childBatch 16 0 3078 3759 [data19_11, data19_12]
noncomputable def data20_12 : Block := childBatch 16 0 3296 3759 [data19_12, data19_13]

noncomputable def data21_0 : Block := childBatch 16 0 0 3703 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 807 3703 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1918 3703 [data20_2, data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 16 0 368 3703 [data20_4, data20_5]
noncomputable def data21_4 : Block := childBatch 16 0 1474 3703 [data20_5, data20_6]
noncomputable def data21_5 : Block := childBatch 16 0 2544 3703 [data20_6, data20_7, data20_8]
noncomputable def data21_6 : Block := childBatch 16 0 727 3703 [data20_8, data20_9]
noncomputable def data21_7 : Block := childBatch 16 0 1500 3703 [data20_9, data20_10]
noncomputable def data21_8 : Block := childBatch 16 0 2047 3703 [data20_10, data20_11]
noncomputable def data21_9 : Block := childBatch 16 0 2603 3704 [data20_11, data20_12]

noncomputable def data22_0 : Block := childBatch 16 0 0 3652 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1442 3652 [data21_1, data21_2, data21_3]
noncomputable def data22_2 : Block := childBatch 16 0 189 3652 [data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 16 0 1621 3652 [data21_4, data21_5]
noncomputable def data22_4 : Block := childBatch 16 0 2689 3652 [data21_5, data21_6, data21_7]
noncomputable def data22_5 : Block := childBatch 16 0 512 3652 [data21_7, data21_8]
noncomputable def data22_6 : Block := childBatch 16 0 1277 3653 [data21_8, data21_9]

noncomputable def data23_0 : Block := childBatch 16 0 0 3938 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1149 3939 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 16 0 2330 3939 [data22_2, data22_3, data22_4]
noncomputable def data23_3 : Block := childBatch 16 0 192 3939 [data22_4, data22_5]
noncomputable def data23_4 : Block := childBatch 16 0 973 3939 [data22_5, data22_6]

noncomputable def data24_0 : Block := childBatch 16 0 0 3471 [data23_0]
noncomputable def data24_1 : Block := childBatch 16 0 3471 3471 [data23_0, data23_1]
noncomputable def data24_2 : Block := childBatch 16 0 3227 3471 [data23_1, data23_2]
noncomputable def data24_3 : Block := childBatch 16 0 3089 3471 [data23_2, data23_3]
noncomputable def data24_4 : Block := childBatch 16 0 2670 3471 [data23_3, data23_4]

noncomputable def data25_0 : Block := childBatch 16 0 0 3348 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 16 0 1161 3348 [data24_1, data24_2]
noncomputable def data25_2 : Block := childBatch 16 0 2045 3348 [data24_2, data24_3]
noncomputable def data25_3 : Block := childBatch 16 0 2318 3349 [data24_3, data24_4]

noncomputable def data26_0 : Block := childBatch 16 0 0 2996 [data25_0, data25_1]
noncomputable def data26_1 : Block := childBatch 16 0 1332 2996 [data25_1, data25_2]
noncomputable def data26_2 : Block := childBatch 16 0 2158 2996 [data25_2, data25_3]

noncomputable def data27_0 : Block := childBatch 16 0 0 3705 [data26_0, data26_1, data26_2]

noncomputable def data28_0 : Block := childBatch 16 0 0 1207 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 268 [data28_0]

noncomputable def data30_0 : Block := childBatch 16 0 0 19 [data29_0]

