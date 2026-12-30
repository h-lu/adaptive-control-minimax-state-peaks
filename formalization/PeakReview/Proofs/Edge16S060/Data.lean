module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S060
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 5584 1042 [Edge16.data19_9, Edge16.data19_10]

noncomputable def data1_0 : Block := childBatch 16 0 0 1569 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2046 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2519 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3152 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2190 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2190 2191 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3275 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3275 3276 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3387 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3387 3388 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1743 3388 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3733 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3733 3733 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2518 3733 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1308 3734 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3393 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3393 3393 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 1800 3393 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 113 3393 [data8_2]
noncomputable def data9_4 : Block := childBatch 16 0 3506 3393 [data8_2, data8_3]
noncomputable def data9_5 : Block := childBatch 16 0 1774 3394 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3505 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3505 3505 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 3143 3505 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 2834 3505 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 2262 3505 [data9_3, data9_4]
noncomputable def data10_5 : Block := childBatch 16 0 1690 3505 [data9_4, data9_5]
noncomputable def data10_6 : Block := childBatch 16 0 875 3506 [data9_5]

noncomputable def data11_0 : Block := childBatch 16 0 0 3684 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3684 3684 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3657 3685 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3682 3684 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3607 3685 [data10_3, data10_4]
noncomputable def data11_5 : Block := childBatch 16 0 3570 3684 [data10_4, data10_5]
noncomputable def data11_6 : Block := childBatch 16 0 3583 3685 [data10_5, data10_6]

noncomputable def data12_0 : Block := childBatch 16 0 0 3955 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 759 3956 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 1381 3956 [data11_2, data11_3]
noncomputable def data12_3 : Block := childBatch 16 0 1787 3955 [data11_3, data11_4]
noncomputable def data12_4 : Block := childBatch 16 0 2318 3956 [data11_4, data11_5]
noncomputable def data12_5 : Block := childBatch 16 0 2893 3956 [data11_5, data11_6]

noncomputable def data13_0 : Block := childBatch 16 0 0 3500 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3500 3501 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3123 3500 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2634 3501 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 2072 3500 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 1470 3501 [data12_4, data12_5]
noncomputable def data13_6 : Block := childBatch 16 0 690 3501 [data12_5]

noncomputable def data14_0 : Block := childBatch 16 0 0 3650 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3650 3650 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3240 3650 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2608 3650 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1931 3650 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1280 3650 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 674 3650 [data13_5, data13_6]
noncomputable def data14_7 : Block := childBatch 16 0 239 3650 [data13_6]

noncomputable def data15_0 : Block := childBatch 16 0 0 3954 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3954 3955 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3432 3954 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2925 3955 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2303 3954 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1717 3955 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 1211 3954 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 777 3955 [data14_6, data14_7]
noncomputable def data15_8 : Block := childBatch 16 0 310 3955 [data14_7]

noncomputable def data16_0 : Block := childBatch 16 0 0 3885 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3885 3885 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3207 3885 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2309 3885 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 1442 3885 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 497 3885 [data15_4]
noncomputable def data16_6 : Block := childBatch 16 0 4382 3885 [data15_4, data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 3534 3885 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 2598 3885 [data15_6, data15_7]
noncomputable def data16_9 : Block := childBatch 16 0 1682 3885 [data15_7, data15_8]
noncomputable def data16_10 : Block := childBatch 16 0 790 3886 [data15_8]

noncomputable def data17_0 : Block := childBatch 16 0 0 3909 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3909 3910 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3688 3909 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3521 3910 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 3247 3909 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 2927 3910 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 2606 3909 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 2189 3910 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 1751 3909 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 1293 3910 [data16_8, data16_9]
noncomputable def data17_10 : Block := childBatch 16 0 836 3909 [data16_9, data16_10]
noncomputable def data17_11 : Block := childBatch 16 0 378 3910 [data16_10]

noncomputable def data18_0 : Block := childBatch 16 0 0 3744 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 304 3745 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 482 3745 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 607 3744 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 629 3745 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 513 3745 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 475 3744 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 435 3745 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 462 3745 [data17_8, data17_9]
noncomputable def data18_9 : Block := childBatch 16 0 485 3744 [data17_9, data17_10]
noncomputable def data18_10 : Block := childBatch 16 0 347 3745 [data17_10, data17_11]
noncomputable def data18_11 : Block := childBatch 16 0 175 3745 [data17_11]

noncomputable def data19_0 : Block := childBatch 16 0 0 3723 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 874 3723 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1602 3723 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 2241 3723 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 2925 3723 [data18_4, data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 16 0 411 3723 [data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 916 3723 [data18_7, data18_8]
noncomputable def data19_7 : Block := childBatch 16 0 1424 3723 [data18_8, data18_9]
noncomputable def data19_8 : Block := childBatch 16 0 2005 3723 [data18_9, data18_10]
noncomputable def data19_9 : Block := childBatch 16 0 2553 3723 [data18_10, data18_11]

noncomputable def data20_0 : Block := childBatch 16 0 0 3765 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 982 3765 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 2010 3765 [data19_2, data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 547 3765 [data19_4, data19_5]
noncomputable def data20_4 : Block := childBatch 16 0 1666 3765 [data19_5, data19_6, data19_7]
noncomputable def data20_5 : Block := childBatch 16 0 60 3765 [data19_7, data19_8]
noncomputable def data20_6 : Block := childBatch 16 0 1349 3766 [data19_8, data19_9]

noncomputable def data21_0 : Block := childBatch 16 0 0 3453 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 574 3454 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1300 3454 [data20_2, data20_3]
noncomputable def data21_3 : Block := childBatch 16 0 2162 3454 [data20_3, data20_4, data20_5]
noncomputable def data21_4 : Block := childBatch 16 0 629 3454 [data20_5, data20_6]

noncomputable def data22_0 : Block := childBatch 16 0 0 3355 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1561 3355 [data21_1, data21_2, data21_3]
noncomputable def data22_2 : Block := childBatch 16 0 846 3356 [data21_3, data21_4]

noncomputable def data23_0 : Block := childBatch 16 0 0 2470 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 984 2471 [data22_1, data22_2]

noncomputable def data24_0 : Block := childBatch 16 0 0 2534 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 1145 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 393 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 157 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 13 [data27_0]

