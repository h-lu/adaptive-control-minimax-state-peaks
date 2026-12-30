module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S059
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4543 1041 [Edge16.data19_9]

noncomputable def data1_0 : Block := childBatch 16 0 0 1515 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1938 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2369 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2710 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3553 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2674 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2674 2675 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2739 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2739 2739 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1363 2739 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3063 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3063 3064 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2035 3063 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1035 3064 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3246 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3246 3246 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2449 3247 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1622 3246 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 766 3247 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3756 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 206 3756 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 259 3756 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 243 3756 [data9_3, data9_4]
noncomputable def data10_4 : Block := childBatch 16 0 102 3757 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3649 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 111 3649 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 242 3650 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 153 3649 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 16 0 44 3650 [data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3981 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3981 3982 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3851 3982 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3756 3982 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3708 3982 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3668 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3668 3669 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2233 3668 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 679 3669 [data12_2]
noncomputable def data13_4 : Block := childBatch 16 0 4348 3668 [data12_2, data12_3]
noncomputable def data13_5 : Block := childBatch 16 0 2890 3669 [data12_3, data12_4]
noncomputable def data13_6 : Block := childBatch 16 0 1440 3669 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3685 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3685 3685 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2875 3686 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1826 3685 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 686 3685 [data13_3]
noncomputable def data14_5 : Block := childBatch 16 0 4371 3686 [data13_3, data13_4]
noncomputable def data14_6 : Block := childBatch 16 0 3319 3685 [data13_4, data13_5]
noncomputable def data14_7 : Block := childBatch 16 0 2263 3685 [data13_5, data13_6]
noncomputable def data14_8 : Block := childBatch 16 0 1146 3686 [data13_6]

noncomputable def data15_0 : Block := childBatch 16 0 0 3914 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3914 3914 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3246 3915 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2407 3914 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 1547 3914 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 585 3915 [data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 4500 3914 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 3450 3914 [data14_5, data14_6]
noncomputable def data15_8 : Block := childBatch 16 0 2638 3915 [data14_6, data14_7]
noncomputable def data15_9 : Block := childBatch 16 0 1776 3914 [data14_7, data14_8]
noncomputable def data15_10 : Block := childBatch 16 0 887 3915 [data14_8]

noncomputable def data16_0 : Block := childBatch 16 0 0 3869 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3869 3869 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2853 3869 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 1863 3869 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 837 3869 [data15_3]
noncomputable def data16_5 : Block := childBatch 16 0 4706 3869 [data15_3, data15_4]
noncomputable def data16_6 : Block := childBatch 16 0 3586 3869 [data15_4, data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 2594 3869 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 1500 3869 [data15_6, data15_7]
noncomputable def data16_9 : Block := childBatch 16 0 430 3869 [data15_7]
noncomputable def data16_10 : Block := childBatch 16 0 4299 3869 [data15_7, data15_8]
noncomputable def data16_11 : Block := childBatch 16 0 3173 3869 [data15_8, data15_9]
noncomputable def data16_12 : Block := childBatch 16 0 2010 3869 [data15_9, data15_10]
noncomputable def data16_13 : Block := childBatch 16 0 1019 3870 [data15_10]

noncomputable def data17_0 : Block := childBatch 16 0 0 3891 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3891 3891 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3782 3892 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3731 3891 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 3587 3892 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 3317 3891 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 3020 3891 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 2959 3892 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 2638 3891 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 2304 3892 [data16_8, data16_9]
noncomputable def data17_10 : Block := childBatch 16 0 2109 3891 [data16_9, data16_10]
noncomputable def data17_11 : Block := childBatch 16 0 1803 3891 [data16_10, data16_11]
noncomputable def data17_12 : Block := childBatch 16 0 1341 3892 [data16_11, data16_12]
noncomputable def data17_13 : Block := childBatch 16 0 918 3891 [data16_12, data16_13]
noncomputable def data17_14 : Block := childBatch 16 0 552 3892 [data16_13]

noncomputable def data18_0 : Block := childBatch 16 0 0 3865 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 488 3866 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 573 3865 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 351 3866 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 165 3865 [data17_4]
noncomputable def data18_5 : Block := childBatch 16 0 4030 3866 [data17_4, data17_5]
noncomputable def data18_6 : Block := childBatch 16 0 3745 3865 [data17_5, data17_6]
noncomputable def data18_7 : Block := childBatch 16 0 3501 3866 [data17_6, data17_7]
noncomputable def data18_8 : Block := childBatch 16 0 3119 3865 [data17_7, data17_8]
noncomputable def data18_9 : Block := childBatch 16 0 2632 3866 [data17_8, data17_9]
noncomputable def data18_10 : Block := childBatch 16 0 2227 3865 [data17_9, data17_10]
noncomputable def data18_11 : Block := childBatch 16 0 2041 3866 [data17_10, data17_11]
noncomputable def data18_12 : Block := childBatch 16 0 1791 3865 [data17_11, data17_12]
noncomputable def data18_13 : Block := childBatch 16 0 1506 3866 [data17_12, data17_13]
noncomputable def data18_14 : Block := childBatch 16 0 997 3865 [data17_13, data17_14]
noncomputable def data18_15 : Block := childBatch 16 0 607 3866 [data17_14]

noncomputable def data19_0 : Block := childBatch 16 0 0 3989 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1116 3989 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1765 3990 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 2304 3989 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 2989 3990 [data18_4, data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 16 0 84 3989 [data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 652 3990 [data18_7, data18_8]
noncomputable def data19_7 : Block := childBatch 16 0 1171 3989 [data18_8, data18_9]
noncomputable def data19_8 : Block := childBatch 16 0 1790 3989 [data18_9, data18_10]
noncomputable def data19_9 : Block := childBatch 16 0 2451 3990 [data18_10, data18_11]
noncomputable def data19_10 : Block := childBatch 16 0 2991 3989 [data18_11, data18_12]
noncomputable def data19_11 : Block := childBatch 16 0 3406 3990 [data18_12, data18_13]
noncomputable def data19_12 : Block := childBatch 16 0 3626 3989 [data18_13, data18_14, data18_15]
noncomputable def data19_13 : Block := childBatch 16 0 74 3990 [data18_15]

noncomputable def data20_0 : Block := childBatch 16 0 0 3832 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1319 3833 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 2086 3832 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 2759 3833 [data19_3, data19_4, data19_5]
noncomputable def data20_4 : Block := childBatch 16 0 1358 3832 [data19_5, data19_6]
noncomputable def data20_5 : Block := childBatch 16 0 2439 3833 [data19_6, data19_7, data19_8]
noncomputable def data20_6 : Block := childBatch 16 0 904 3832 [data19_8, data19_9]
noncomputable def data20_7 : Block := childBatch 16 0 2172 3833 [data19_9, data19_10, data19_11]
noncomputable def data20_8 : Block := childBatch 16 0 825 3832 [data19_11, data19_12]
noncomputable def data20_9 : Block := childBatch 16 0 1969 3833 [data19_12, data19_13]

noncomputable def data21_0 : Block := childBatch 16 0 0 3754 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1110 3754 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1991 3754 [data20_2, data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 16 0 373 3754 [data20_4, data20_5]
noncomputable def data21_4 : Block := childBatch 16 0 1238 3754 [data20_5, data20_6]
noncomputable def data21_5 : Block := childBatch 16 0 2462 3754 [data20_6, data20_7, data20_8]
noncomputable def data21_6 : Block := childBatch 16 0 879 3754 [data20_8, data20_9]

noncomputable def data22_0 : Block := childBatch 16 0 0 3395 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1156 3395 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 16 0 1995 3396 [data21_2, data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 16 0 473 3395 [data21_4, data21_5]
noncomputable def data22_4 : Block := childBatch 16 0 1579 3396 [data21_5, data21_6]

noncomputable def data23_0 : Block := childBatch 16 0 0 3592 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1479 3592 [data22_1, data22_2, data22_3]
noncomputable def data23_2 : Block := childBatch 16 0 881 3593 [data22_3, data22_4]

noncomputable def data24_0 : Block := childBatch 16 0 0 3370 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 918 3370 [data23_1, data23_2]

noncomputable def data25_0 : Block := childBatch 16 0 0 3943 [data24_0, data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 1713 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 641 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 148 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 6 [data28_0]

