module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S041
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4930 1041 [Edge16.data19_6]

noncomputable def data1_0 : Block := childBatch 16 0 0 1542 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1991 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2483 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2992 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3968 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3006 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3006 3007 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3161 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3161 3162 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1539 3162 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3655 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3655 3656 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2443 3656 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1265 3656 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3449 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3449 3449 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 1669 3449 [data8_1]
noncomputable def data9_3 : Block := childBatch 16 0 5118 3449 [data8_1, data8_2]
noncomputable def data9_4 : Block := childBatch 16 0 3393 3449 [data8_2, data8_3]
noncomputable def data9_5 : Block := childBatch 16 0 1728 3450 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3533 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3533 3533 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2856 3533 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 2214 3533 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 1662 3533 [data9_3, data9_4]
noncomputable def data10_5 : Block := childBatch 16 0 1079 3533 [data9_4, data9_5]
noncomputable def data10_6 : Block := childBatch 16 0 555 3533 [data9_5]

noncomputable def data11_0 : Block := childBatch 16 0 0 3680 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 5 3680 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 95 3680 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 116 3680 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 16 0 123 3680 [data10_4, data10_5]
noncomputable def data11_5 : Block := childBatch 16 0 33 3680 [data10_5]
noncomputable def data11_6 : Block := childBatch 16 0 3713 3680 [data10_5, data10_6]

noncomputable def data12_0 : Block := childBatch 16 0 0 3623 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 15 3624 [data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3639 3624 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3494 3624 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3356 3624 [data11_3, data11_4]
noncomputable def data12_5 : Block := childBatch 16 0 3311 3624 [data11_4, data11_5]
noncomputable def data12_6 : Block := childBatch 16 0 3165 3624 [data11_5, data11_6]

noncomputable def data13_0 : Block := childBatch 16 0 0 3622 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3622 3622 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2992 3623 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2310 3622 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1716 3622 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 1189 3623 [data12_4, data12_5]
noncomputable def data13_6 : Block := childBatch 16 0 740 3622 [data12_5, data12_6]
noncomputable def data13_7 : Block := childBatch 16 0 341 3623 [data12_6]

noncomputable def data14_0 : Block := childBatch 16 0 0 3724 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3724 3725 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2831 3725 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2039 3725 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1179 3725 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 163 3725 [data13_4]
noncomputable def data14_6 : Block := childBatch 16 0 3888 3725 [data13_4, data13_5]
noncomputable def data14_7 : Block := childBatch 16 0 2878 3725 [data13_5, data13_6]
noncomputable def data14_8 : Block := childBatch 16 0 1842 3725 [data13_6, data13_7]
noncomputable def data14_9 : Block := childBatch 16 0 857 3725 [data13_7]

noncomputable def data15_0 : Block := childBatch 16 0 0 3893 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3893 3893 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3153 3894 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2547 3893 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 1765 3894 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 913 3893 [data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 4806 3893 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 3875 3894 [data14_5, data14_6]
noncomputable def data15_8 : Block := childBatch 16 0 3085 3893 [data14_6, data14_7]
noncomputable def data15_9 : Block := childBatch 16 0 2329 3894 [data14_7, data14_8]
noncomputable def data15_10 : Block := childBatch 16 0 1513 3893 [data14_8, data14_9]
noncomputable def data15_11 : Block := childBatch 16 0 692 3894 [data14_9]

noncomputable def data16_0 : Block := childBatch 16 0 0 3904 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3904 3905 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3416 3904 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3001 3905 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2491 3905 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 1797 3904 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1104 3905 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 146 3905 [data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 4051 3904 [data15_6, data15_7]
noncomputable def data16_9 : Block := childBatch 16 0 3443 3905 [data15_7, data15_8]
noncomputable def data16_10 : Block := childBatch 16 0 2685 3905 [data15_8, data15_9]
noncomputable def data16_11 : Block := childBatch 16 0 2041 3904 [data15_9, data15_10]
noncomputable def data16_12 : Block := childBatch 16 0 1275 3905 [data15_10, data15_11]
noncomputable def data16_13 : Block := childBatch 16 0 594 3905 [data15_11]

noncomputable def data17_0 : Block := childBatch 16 0 0 3902 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3902 3903 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3857 3903 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3820 3903 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 3747 3903 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 3606 3903 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 3353 3903 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 3088 3902 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 2519 3903 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 2343 3903 [data16_8, data16_9]
noncomputable def data17_10 : Block := childBatch 16 0 1997 3903 [data16_9, data16_10]
noncomputable def data17_11 : Block := childBatch 16 0 1668 3903 [data16_10, data16_11]
noncomputable def data17_12 : Block := childBatch 16 0 1255 3903 [data16_11, data16_12]
noncomputable def data17_13 : Block := childBatch 16 0 769 3903 [data16_12, data16_13]
noncomputable def data17_14 : Block := childBatch 16 0 387 3903 [data16_13]

noncomputable def data18_0 : Block := childBatch 16 0 0 3807 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 575 3808 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 954 3808 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 975 3808 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 1002 3808 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 1023 3808 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 938 3808 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 765 3808 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 719 3808 [data17_8, data17_9]
noncomputable def data18_9 : Block := childBatch 16 0 528 3808 [data17_9, data17_10]
noncomputable def data18_10 : Block := childBatch 16 0 421 3808 [data17_10, data17_11]
noncomputable def data18_11 : Block := childBatch 16 0 234 3808 [data17_11, data17_12]
noncomputable def data18_12 : Block := childBatch 16 0 149 3808 [data17_12, data17_13]
noncomputable def data18_13 : Block := childBatch 16 0 42 3808 [data17_13, data17_14]
noncomputable def data18_14 : Block := childBatch 16 0 113 3808 [data17_14]

noncomputable def data19_0 : Block := childBatch 16 0 0 4005 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 749 4006 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1460 4006 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 1902 4005 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 2292 4006 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 2631 4006 [data18_5, data18_6]
noncomputable def data19_6 : Block := childBatch 16 0 2988 4005 [data18_6, data18_7]
noncomputable def data19_7 : Block := childBatch 16 0 3272 4006 [data18_7, data18_8, data18_9]
noncomputable def data19_8 : Block := childBatch 16 0 329 4006 [data18_9, data18_10]
noncomputable def data19_9 : Block := childBatch 16 0 817 4005 [data18_10, data18_11]
noncomputable def data19_10 : Block := childBatch 16 0 1414 4006 [data18_11, data18_12]
noncomputable def data19_11 : Block := childBatch 16 0 2046 4006 [data18_12, data18_13]
noncomputable def data19_12 : Block := childBatch 16 0 2725 4006 [data18_13, data18_14]

noncomputable def data20_0 : Block := childBatch 16 0 0 3734 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 536 3734 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 1334 3734 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 1968 3734 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 2448 3734 [data19_4, data19_5]
noncomputable def data20_5 : Block := childBatch 16 0 2828 3734 [data19_5, data19_6, data19_7]
noncomputable def data20_6 : Block := childBatch 16 0 96 3734 [data19_7, data19_8]
noncomputable def data20_7 : Block := childBatch 16 0 627 3734 [data19_8, data19_9]
noncomputable def data20_8 : Block := childBatch 16 0 1252 3734 [data19_9, data19_10]
noncomputable def data20_9 : Block := childBatch 16 0 1861 3734 [data19_10, data19_11]
noncomputable def data20_10 : Block := childBatch 16 0 2442 3735 [data19_11, data19_12]

noncomputable def data21_0 : Block := childBatch 16 0 0 3754 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1322 3754 [data20_1, data20_2, data20_3]
noncomputable def data21_2 : Block := childBatch 16 0 107 3755 [data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 16 0 1354 3754 [data20_4, data20_5, data20_6]
noncomputable def data21_4 : Block := childBatch 16 0 184 3755 [data20_6, data20_7]
noncomputable def data21_5 : Block := childBatch 16 0 1513 3754 [data20_7, data20_8, data20_9]
noncomputable def data21_6 : Block := childBatch 16 0 581 3755 [data20_9, data20_10]

noncomputable def data22_0 : Block := childBatch 16 0 0 3931 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1979 3932 [data21_1, data21_2, data21_3]
noncomputable def data22_2 : Block := childBatch 16 0 1748 3931 [data21_3, data21_4, data21_5]
noncomputable def data22_3 : Block := childBatch 16 0 794 3932 [data21_5, data21_6]

noncomputable def data23_0 : Block := childBatch 16 0 0 3459 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1207 3459 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 16 0 2184 3459 [data22_2, data22_3]

noncomputable def data24_0 : Block := childBatch 16 0 0 2809 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 1329 2809 [data23_1, data23_2]

noncomputable def data25_0 : Block := childBatch 16 0 0 2010 [data24_0, data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 474 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 58 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 1 [data27_0]

