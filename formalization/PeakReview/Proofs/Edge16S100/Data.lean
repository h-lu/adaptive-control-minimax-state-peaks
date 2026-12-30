module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S100
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 920 1042 [Edge16.data19_16]

noncomputable def data1_0 : Block := childBatch 16 0 0 1581 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2270 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 3018 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3834 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2439 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2439 2439 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3427 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3427 3427 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3325 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3325 3326 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1693 3326 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3598 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3598 3599 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2428 3599 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1244 3599 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3955 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3955 3956 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 3014 3955 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 2077 3956 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 1091 3956 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3476 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3476 3477 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2383 3477 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 1223 3477 [data9_2]
noncomputable def data10_4 : Block := childBatch 16 0 4700 3477 [data9_2, data9_3]
noncomputable def data10_5 : Block := childBatch 16 0 3249 3477 [data9_3, data9_4]
noncomputable def data10_6 : Block := childBatch 16 0 1705 3477 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3553 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 95 3554 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 104 3553 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 95 3554 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 16 0 66 3553 [data10_4, data10_5]
noncomputable def data11_5 : Block := childBatch 16 0 168 3554 [data10_5, data10_6]
noncomputable def data11_6 : Block := childBatch 16 0 119 3554 [data10_6]

noncomputable def data12_0 : Block := childBatch 16 0 0 3864 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 975 3864 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 1836 3864 [data11_2, data11_3]
noncomputable def data12_3 : Block := childBatch 16 0 2429 3864 [data11_3, data11_4]
noncomputable def data12_4 : Block := childBatch 16 0 2831 3864 [data11_4, data11_5]
noncomputable def data12_5 : Block := childBatch 16 0 3261 3865 [data11_5, data11_6]

noncomputable def data13_0 : Block := childBatch 16 0 0 3940 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 360 3941 [data12_1, data12_2]
noncomputable def data13_2 : Block := childBatch 16 0 430 3940 [data12_2, data12_3]
noncomputable def data13_3 : Block := childBatch 16 0 378 3941 [data12_3, data12_4]
noncomputable def data13_4 : Block := childBatch 16 0 228 3940 [data12_4, data12_5]
noncomputable def data13_5 : Block := childBatch 16 0 155 3941 [data12_5]

noncomputable def data14_0 : Block := childBatch 16 0 0 3863 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3863 3863 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3283 3863 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2705 3864 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1896 3863 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1210 3863 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 617 3864 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3763 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3763 3763 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2741 3764 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1562 3763 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 307 3764 [data14_3]
noncomputable def data15_5 : Block := childBatch 16 0 4071 3763 [data14_3, data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 2853 3764 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 1823 3763 [data14_5, data14_6]
noncomputable def data15_8 : Block := childBatch 16 0 818 3764 [data14_6]

noncomputable def data16_0 : Block := childBatch 16 0 0 3915 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3915 3916 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3177 3916 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2322 3915 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 1531 3916 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 565 3916 [data15_4]
noncomputable def data16_6 : Block := childBatch 16 0 4481 3916 [data15_4, data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 3530 3915 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 2554 3916 [data15_6, data15_7]
noncomputable def data16_9 : Block := childBatch 16 0 1698 3916 [data15_7, data15_8]
noncomputable def data16_10 : Block := childBatch 16 0 840 3916 [data15_8]

noncomputable def data17_0 : Block := childBatch 16 0 0 3780 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3780 3780 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3084 3781 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 2254 3780 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 1294 3781 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 283 3780 [data16_4]
noncomputable def data17_6 : Block := childBatch 16 0 4063 3781 [data16_4, data16_5]
noncomputable def data17_7 : Block := childBatch 16 0 2967 3780 [data16_5, data16_6]
noncomputable def data17_8 : Block := childBatch 16 0 1863 3780 [data16_6, data16_7]
noncomputable def data17_9 : Block := childBatch 16 0 727 3781 [data16_7]
noncomputable def data17_10 : Block := childBatch 16 0 4508 3780 [data16_7, data16_8]
noncomputable def data17_11 : Block := childBatch 16 0 3414 3781 [data16_8, data16_9]
noncomputable def data17_12 : Block := childBatch 16 0 2311 3780 [data16_9, data16_10]
noncomputable def data17_13 : Block := childBatch 16 0 1191 3781 [data16_10]

noncomputable def data18_0 : Block := childBatch 16 0 0 3906 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3906 3906 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 16 0 3760 3906 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 16 0 3449 3906 [data17_2, data17_3]
noncomputable def data18_4 : Block := childBatch 16 0 3040 3906 [data17_3, data17_4]
noncomputable def data18_5 : Block := childBatch 16 0 2799 3906 [data17_4, data17_5]
noncomputable def data18_6 : Block := childBatch 16 0 2556 3906 [data17_5, data17_6]
noncomputable def data18_7 : Block := childBatch 16 0 2257 3907 [data17_6, data17_7]
noncomputable def data18_8 : Block := childBatch 16 0 2009 3906 [data17_7, data17_8]
noncomputable def data18_9 : Block := childBatch 16 0 1693 3906 [data17_8, data17_9]
noncomputable def data18_10 : Block := childBatch 16 0 1402 3906 [data17_9, data17_10]
noncomputable def data18_11 : Block := childBatch 16 0 1005 3906 [data17_10, data17_11]
noncomputable def data18_12 : Block := childBatch 16 0 818 3906 [data17_11, data17_12]
noncomputable def data18_13 : Block := childBatch 16 0 656 3906 [data17_12, data17_13]
noncomputable def data18_14 : Block := childBatch 16 0 423 3907 [data17_13]

noncomputable def data19_0 : Block := childBatch 16 0 0 3942 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 424 3943 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 667 3942 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 882 3943 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 1204 3943 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 1509 3942 [data18_5, data18_6]
noncomputable def data19_6 : Block := childBatch 16 0 1842 3943 [data18_6, data18_7]
noncomputable def data19_7 : Block := childBatch 16 0 2213 3943 [data18_7, data18_8]
noncomputable def data19_8 : Block := childBatch 16 0 2541 3942 [data18_8, data18_9]
noncomputable def data19_9 : Block := childBatch 16 0 2768 3943 [data18_9, data18_10]
noncomputable def data19_10 : Block := childBatch 16 0 2981 3943 [data18_10, data18_11]
noncomputable def data19_11 : Block := childBatch 16 0 3160 3942 [data18_11, data18_12]
noncomputable def data19_12 : Block := childBatch 16 0 3442 3943 [data18_12, data18_13]
noncomputable def data19_13 : Block := childBatch 16 0 3700 3943 [data18_13, data18_14]

noncomputable def data20_0 : Block := childBatch 16 0 0 3904 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1024 3905 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 1844 3905 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 2608 3904 [data19_3, data19_4, data19_5]
noncomputable def data20_4 : Block := childBatch 16 0 499 3905 [data19_5, data19_6]
noncomputable def data20_5 : Block := childBatch 16 0 1612 3905 [data19_6, data19_7]
noncomputable def data20_6 : Block := childBatch 16 0 2703 3905 [data19_7, data19_8, data19_9]
noncomputable def data20_7 : Block := childBatch 16 0 386 3904 [data19_9, data19_10]
noncomputable def data20_8 : Block := childBatch 16 0 1109 3905 [data19_10, data19_11]
noncomputable def data20_9 : Block := childBatch 16 0 1868 3905 [data19_11, data19_12]
noncomputable def data20_10 : Block := childBatch 16 0 2548 3905 [data19_12, data19_13]

noncomputable def data21_0 : Block := childBatch 16 0 0 3990 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1621 3990 [data20_1, data20_2, data20_3]
noncomputable def data21_2 : Block := childBatch 16 0 1174 3991 [data20_3, data20_4, data20_5]
noncomputable def data21_3 : Block := childBatch 16 0 856 3990 [data20_5, data20_6]
noncomputable def data21_4 : Block := childBatch 16 0 2239 3991 [data20_6, data20_7, data20_8]
noncomputable def data21_5 : Block := childBatch 16 0 596 3990 [data20_8, data20_9]
noncomputable def data21_6 : Block := childBatch 16 0 1712 3991 [data20_9, data20_10]

noncomputable def data22_0 : Block := childBatch 16 0 0 3581 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1258 3582 [data21_1, data21_2, data21_3]
noncomputable def data22_2 : Block := childBatch 16 0 643 3581 [data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 16 0 1425 3582 [data21_4, data21_5]
noncomputable def data22_4 : Block := childBatch 16 0 2048 3582 [data21_5, data21_6]

noncomputable def data23_0 : Block := childBatch 16 0 0 3966 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1546 3967 [data22_1, data22_2, data22_3]
noncomputable def data23_2 : Block := childBatch 16 0 941 3967 [data22_3, data22_4]

noncomputable def data24_0 : Block := childBatch 16 0 0 3653 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 1100 3653 [data23_1, data23_2]

noncomputable def data25_0 : Block := childBatch 16 0 0 2069 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 16 0 211 2069 [data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 2462 [data25_0, data25_1]

noncomputable def data27_0 : Block := childBatch 16 0 0 1020 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 308 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 17 [data28_0]

