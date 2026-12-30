module

public import PeakReview.Proofs.Edge20.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 5139 2492 [Edge20.data19_14, Edge20.data19_15]
noncomputable def data0_1 : Block := childBatch 20 0 1425 2493 [Edge20.data19_15]

noncomputable def data1_0 : Block := childBatch 20 0 0 3742 [data0_0]
noncomputable def data1_1 : Block := childBatch 20 0 3742 3743 [data0_0, data0_1]

noncomputable def data2_0 : Block := childBatch 20 0 0 3306 [data1_0]
noncomputable def data2_1 : Block := childBatch 20 0 3306 3306 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 20 0 1735 3307 [data1_1]

noncomputable def data3_0 : Block := childBatch 20 0 0 3643 [data2_0]
noncomputable def data3_1 : Block := childBatch 20 0 3643 3643 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 20 0 3451 3643 [data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 20 0 0 3122 [data3_0]
noncomputable def data4_1 : Block := childBatch 20 0 3122 3123 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 20 0 2860 3123 [data3_1, data3_2]

noncomputable def data5_0 : Block := childBatch 20 0 0 3741 [data4_0]
noncomputable def data5_1 : Block := childBatch 20 0 3741 3742 [data4_0, data4_1]
noncomputable def data5_2 : Block := childBatch 20 0 3532 3742 [data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 20 0 0 3990 [data5_0]
noncomputable def data6_1 : Block := childBatch 20 0 3990 3991 [data5_0, data5_1]
noncomputable def data6_2 : Block := childBatch 20 0 2593 3991 [data5_1, data5_2]
noncomputable def data6_3 : Block := childBatch 20 0 1270 3991 [data5_2]

noncomputable def data7_0 : Block := childBatch 20 0 0 3871 [data6_0]
noncomputable def data7_1 : Block := childBatch 20 0 3871 3872 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 20 0 1822 3872 [data6_1]
noncomputable def data7_3 : Block := childBatch 20 0 5694 3871 [data6_1, data6_2]
noncomputable def data7_4 : Block := childBatch 20 0 3614 3872 [data6_2, data6_3]
noncomputable def data7_5 : Block := childBatch 20 0 1779 3872 [data6_3]

noncomputable def data8_0 : Block := childBatch 20 0 0 3903 [data7_0]
noncomputable def data8_1 : Block := childBatch 20 0 3903 3903 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 20 0 2423 3903 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 20 0 1067 3904 [data7_2]
noncomputable def data8_4 : Block := childBatch 20 0 4971 3903 [data7_2, data7_3]
noncomputable def data8_5 : Block := childBatch 20 0 3695 3903 [data7_3, data7_4]
noncomputable def data8_6 : Block := childBatch 20 0 2429 3903 [data7_4, data7_5]
noncomputable def data8_7 : Block := childBatch 20 0 1204 3904 [data7_5]

noncomputable def data9_0 : Block := childBatch 20 0 0 3921 [data8_0]
noncomputable def data9_1 : Block := childBatch 20 0 3921 3922 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 20 0 3345 3922 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 20 0 2720 3921 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 20 0 2148 3922 [data8_3, data8_4]
noncomputable def data9_5 : Block := childBatch 20 0 1676 3922 [data8_4, data8_5]
noncomputable def data9_6 : Block := childBatch 20 0 1204 3921 [data8_5, data8_6]
noncomputable def data9_7 : Block := childBatch 20 0 874 3922 [data8_6, data8_7]
noncomputable def data9_8 : Block := childBatch 20 0 464 3922 [data8_7]

noncomputable def data10_0 : Block := childBatch 20 0 0 3798 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 20 0 134 3799 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 20 0 34 3798 [data9_2]
noncomputable def data10_3 : Block := childBatch 20 0 3832 3799 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 20 0 3754 3798 [data9_3, data9_4]
noncomputable def data10_5 : Block := childBatch 20 0 3674 3799 [data9_4, data9_5, data9_6]
noncomputable def data10_6 : Block := childBatch 20 0 96 3798 [data9_6, data9_7]
noncomputable def data10_7 : Block := childBatch 20 0 296 3799 [data9_7, data9_8]
noncomputable def data10_8 : Block := childBatch 20 0 224 3799 [data9_8]

noncomputable def data11_0 : Block := childBatch 20 0 0 3707 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 20 0 529 3707 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 20 0 740 3707 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 20 0 856 3707 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 20 0 931 3707 [data10_4, data10_5]
noncomputable def data11_5 : Block := childBatch 20 0 1324 3707 [data10_5, data10_6]
noncomputable def data11_6 : Block := childBatch 20 0 1945 3707 [data10_6, data10_7]
noncomputable def data11_7 : Block := childBatch 20 0 2671 3708 [data10_7, data10_8]

noncomputable def data12_0 : Block := childBatch 20 0 0 3752 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 20 0 425 3753 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 20 0 706 3752 [data11_2, data11_3]
noncomputable def data12_3 : Block := childBatch 20 0 982 3753 [data11_3, data11_4]
noncomputable def data12_4 : Block := childBatch 20 0 1385 3752 [data11_4, data11_5]
noncomputable def data12_5 : Block := childBatch 20 0 1787 3753 [data11_5, data11_6]
noncomputable def data12_6 : Block := childBatch 20 0 2436 3753 [data11_6, data11_7]

noncomputable def data13_0 : Block := childBatch 20 0 0 3784 [data12_0]
noncomputable def data13_1 : Block := childBatch 20 0 3784 3784 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 20 0 3580 3784 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 20 0 3450 3784 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 20 0 3356 3784 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 20 0 3286 3784 [data12_4, data12_5]
noncomputable def data13_6 : Block := childBatch 20 0 3459 3784 [data12_5, data12_6]

noncomputable def data14_0 : Block := childBatch 20 0 0 3871 [data13_0]
noncomputable def data14_1 : Block := childBatch 20 0 3871 3871 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 20 0 3087 3871 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 20 0 2291 3871 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 20 0 1443 3871 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 20 0 891 3871 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 20 0 411 3871 [data13_5, data13_6]
noncomputable def data14_7 : Block := childBatch 20 0 180 3871 [data13_6]

noncomputable def data15_0 : Block := childBatch 20 0 0 3757 [data14_0]
noncomputable def data15_1 : Block := childBatch 20 0 3757 3757 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 20 0 2828 3757 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 20 0 1775 3757 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 20 0 636 3757 [data14_3]
noncomputable def data15_5 : Block := childBatch 20 0 4393 3757 [data14_3, data14_4]
noncomputable def data15_6 : Block := childBatch 20 0 3268 3757 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 20 0 2184 3757 [data14_5, data14_6]
noncomputable def data15_8 : Block := childBatch 20 0 1277 3757 [data14_6, data14_7]
noncomputable def data15_9 : Block := childBatch 20 0 619 3757 [data14_7]

noncomputable def data16_0 : Block := childBatch 20 0 0 3720 [data15_0]
noncomputable def data16_1 : Block := childBatch 20 0 3720 3721 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 20 0 3007 3721 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 20 0 2259 3721 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 20 0 1428 3721 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 20 0 581 3721 [data15_4]
noncomputable def data16_6 : Block := childBatch 20 0 4302 3720 [data15_4, data15_5]
noncomputable def data16_7 : Block := childBatch 20 0 3420 3721 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 20 0 2541 3721 [data15_6, data15_7]
noncomputable def data16_9 : Block := childBatch 20 0 1828 3721 [data15_7, data15_8]
noncomputable def data16_10 : Block := childBatch 20 0 1251 3721 [data15_8, data15_9]
noncomputable def data16_11 : Block := childBatch 20 0 668 3721 [data15_9]

noncomputable def data17_0 : Block := childBatch 20 0 0 3973 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 20 0 226 3974 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 20 0 485 3974 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 20 0 606 3974 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 20 0 528 3974 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 20 0 525 3974 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 20 0 422 3974 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 20 0 328 3974 [data16_7, data16_8]
noncomputable def data17_8 : Block := childBatch 20 0 313 3974 [data16_8, data16_9]
noncomputable def data17_9 : Block := childBatch 20 0 306 3974 [data16_9, data16_10]
noncomputable def data17_10 : Block := childBatch 20 0 256 3974 [data16_10, data16_11]
noncomputable def data17_11 : Block := childBatch 20 0 99 3974 [data16_11]

noncomputable def data18_0 : Block := childBatch 20 0 0 3878 [data17_0]
noncomputable def data18_1 : Block := childBatch 20 0 3878 3879 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 20 0 3686 3879 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 20 0 3635 3879 [data17_2, data17_3]
noncomputable def data18_4 : Block := childBatch 20 0 3648 3878 [data17_3, data17_4]
noncomputable def data18_5 : Block := childBatch 20 0 3596 3879 [data17_4, data17_5]
noncomputable def data18_6 : Block := childBatch 20 0 3336 3879 [data17_5, data17_6]
noncomputable def data18_7 : Block := childBatch 20 0 3076 3879 [data17_6, data17_7]
noncomputable def data18_8 : Block := childBatch 20 0 3126 3878 [data17_7, data17_8]
noncomputable def data18_9 : Block := childBatch 20 0 3330 3879 [data17_8, data17_9]
noncomputable def data18_10 : Block := childBatch 20 0 3579 3879 [data17_9, data17_10]
noncomputable def data18_11 : Block := childBatch 20 0 3722 3879 [data17_10, data17_11]

noncomputable def data19_0 : Block := childBatch 20 0 0 3975 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 20 0 444 3975 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 20 0 988 3975 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 20 0 1561 3976 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 20 0 1923 3975 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 20 0 2299 3975 [data18_5, data18_6]
noncomputable def data19_6 : Block := childBatch 20 0 2852 3976 [data18_6, data18_7, data18_8]
noncomputable def data19_7 : Block := childBatch 20 0 814 3975 [data18_8, data18_9]
noncomputable def data19_8 : Block := childBatch 20 0 1929 3975 [data18_9, data18_10]
noncomputable def data19_9 : Block := childBatch 20 0 2948 3976 [data18_10, data18_11]

noncomputable def data20_0 : Block := childBatch 20 0 0 3556 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 20 0 813 3556 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 20 0 1442 3556 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 20 0 2021 3556 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 20 0 2504 3556 [data19_4, data19_5, data19_6]
noncomputable def data20_5 : Block := childBatch 20 0 123 3556 [data19_6, data19_7]
noncomputable def data20_6 : Block := childBatch 20 0 1156 3556 [data19_7, data19_8]
noncomputable def data20_7 : Block := childBatch 20 0 2473 3557 [data19_8, data19_9]

noncomputable def data21_0 : Block := childBatch 20 0 0 3316 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 20 0 1055 3316 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 20 0 1956 3317 [data20_2, data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 20 0 363 3316 [data20_4, data20_5, data20_6]
noncomputable def data21_4 : Block := childBatch 20 0 7 3317 [data20_6, data20_7]

noncomputable def data22_0 : Block := childBatch 20 0 0 2935 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 20 0 840 2935 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 20 0 1486 2936 [data21_2, data21_3, data21_4]

noncomputable def data23_0 : Block := childBatch 20 0 0 2743 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 20 0 1048 2743 [data22_1, data22_2]

noncomputable def data24_0 : Block := childBatch 20 0 0 2901 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 20 0 0 982 [data24_0]

noncomputable def data26_0 : Block := childBatch 20 0 0 151 [data25_0]

