module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S097
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4640 1041 [Edge16.data19_15]

noncomputable def data1_0 : Block := childBatch 16 0 0 1611 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2257 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2936 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3587 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2266 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2266 2266 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3068 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3068 3069 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3014 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3014 3015 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1533 3015 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3228 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3228 3228 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2146 3228 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1135 3228 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3514 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3514 3514 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2674 3515 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1815 3514 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 939 3515 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3531 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3531 3532 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 3025 3531 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 2439 3532 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 1687 3531 [data9_3, data9_4]
noncomputable def data10_5 : Block := childBatch 16 0 889 3532 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3792 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 79 3792 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 208 3792 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 159 3792 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 16 0 130 3792 [data10_4, data10_5]
noncomputable def data11_5 : Block := childBatch 16 0 25 3793 [data10_5]

noncomputable def data12_0 : Block := childBatch 16 0 0 3571 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 293 3572 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 411 3572 [data11_2, data11_3]
noncomputable def data12_3 : Block := childBatch 16 0 317 3572 [data11_3, data11_4]
noncomputable def data12_4 : Block := childBatch 16 0 91 3572 [data11_4, data11_5]
noncomputable def data12_5 : Block := childBatch 16 0 16 3572 [data11_5]

noncomputable def data13_0 : Block := childBatch 16 0 0 3433 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 447 3434 [data12_1, data12_2]
noncomputable def data13_2 : Block := childBatch 16 0 681 3434 [data12_2, data12_3]
noncomputable def data13_3 : Block := childBatch 16 0 659 3433 [data12_3, data12_4]
noncomputable def data13_4 : Block := childBatch 16 0 427 3434 [data12_4, data12_5]
noncomputable def data13_5 : Block := childBatch 16 0 217 3434 [data12_5]

noncomputable def data14_0 : Block := childBatch 16 0 0 3730 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 296 3730 [data13_1, data13_2]
noncomputable def data14_2 : Block := childBatch 16 0 210 3730 [data13_2, data13_3]
noncomputable def data14_3 : Block := childBatch 16 0 76 3730 [data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 3806 3730 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 3725 3730 [data13_4, data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3878 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3878 3878 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3448 3878 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2759 3878 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2000 3878 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1167 3878 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 503 3878 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3762 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3762 3762 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3072 3763 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 1963 3762 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 746 3763 [data15_3]
noncomputable def data16_5 : Block := childBatch 16 0 4509 3762 [data15_3, data15_4]
noncomputable def data16_6 : Block := childBatch 16 0 3275 3763 [data15_4, data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 2014 3762 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 911 3763 [data15_6]

noncomputable def data17_0 : Block := childBatch 16 0 0 3818 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3818 3819 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3448 3819 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 2629 3819 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 1718 3819 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 722 3819 [data16_4]
noncomputable def data17_6 : Block := childBatch 16 0 4541 3819 [data16_4, data16_5]
noncomputable def data17_7 : Block := childBatch 16 0 3644 3819 [data16_5, data16_6]
noncomputable def data17_8 : Block := childBatch 16 0 2657 3819 [data16_6, data16_7]
noncomputable def data17_9 : Block := childBatch 16 0 1695 3819 [data16_7, data16_8]
noncomputable def data17_10 : Block := childBatch 16 0 766 3819 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3835 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3835 3835 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 16 0 3256 3835 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 16 0 2740 3835 [data17_2, data17_3]
noncomputable def data18_4 : Block := childBatch 16 0 2203 3835 [data17_3, data17_4]
noncomputable def data18_5 : Block := childBatch 16 0 1576 3835 [data17_4, data17_5]
noncomputable def data18_6 : Block := childBatch 16 0 847 3835 [data17_5, data17_6]
noncomputable def data18_7 : Block := childBatch 16 0 35 3835 [data17_6]
noncomputable def data18_8 : Block := childBatch 16 0 3870 3835 [data17_6, data17_7]
noncomputable def data18_9 : Block := childBatch 16 0 2954 3835 [data17_7, data17_8]
noncomputable def data18_10 : Block := childBatch 16 0 2166 3835 [data17_8, data17_9]
noncomputable def data18_11 : Block := childBatch 16 0 1289 3835 [data17_9, data17_10]
noncomputable def data18_12 : Block := childBatch 16 0 627 3836 [data17_10]

noncomputable def data19_0 : Block := childBatch 16 0 0 3932 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 50 3932 [data18_1]
noncomputable def data19_2 : Block := childBatch 16 0 3982 3932 [data18_1, data18_2]
noncomputable def data19_3 : Block := childBatch 16 0 3893 3932 [data18_2, data18_3]
noncomputable def data19_4 : Block := childBatch 16 0 3700 3933 [data18_3, data18_4]
noncomputable def data19_5 : Block := childBatch 16 0 3446 3932 [data18_4, data18_5]
noncomputable def data19_6 : Block := childBatch 16 0 3002 3932 [data18_5, data18_6]
noncomputable def data19_7 : Block := childBatch 16 0 2498 3932 [data18_6, data18_7]
noncomputable def data19_8 : Block := childBatch 16 0 2027 3932 [data18_7, data18_8]
noncomputable def data19_9 : Block := childBatch 16 0 1538 3933 [data18_8, data18_9]
noncomputable def data19_10 : Block := childBatch 16 0 1087 3932 [data18_9, data18_10]
noncomputable def data19_11 : Block := childBatch 16 0 817 3932 [data18_10, data18_11]
noncomputable def data19_12 : Block := childBatch 16 0 480 3932 [data18_11, data18_12]
noncomputable def data19_13 : Block := childBatch 16 0 171 3933 [data18_12]

noncomputable def data20_0 : Block := childBatch 16 0 0 3848 [data19_0]
noncomputable def data20_1 : Block := childBatch 16 0 3848 3849 [data19_0, data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 163 3849 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 293 3849 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 322 3849 [data19_4, data19_5]
noncomputable def data20_5 : Block := childBatch 16 0 228 3849 [data19_5, data19_6]
noncomputable def data20_6 : Block := childBatch 16 0 22 3849 [data19_6]
noncomputable def data20_7 : Block := childBatch 16 0 3871 3848 [data19_6, data19_7]
noncomputable def data20_8 : Block := childBatch 16 0 3748 3849 [data19_7, data19_8]
noncomputable def data20_9 : Block := childBatch 16 0 3546 3849 [data19_8, data19_9]
noncomputable def data20_10 : Block := childBatch 16 0 3355 3849 [data19_9, data19_10]
noncomputable def data20_11 : Block := childBatch 16 0 3239 3849 [data19_10, data19_11]
noncomputable def data20_12 : Block := childBatch 16 0 3353 3849 [data19_11, data19_12]
noncomputable def data20_13 : Block := childBatch 16 0 3551 3849 [data19_12, data19_13]

noncomputable def data21_0 : Block := childBatch 16 0 0 3844 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 952 3845 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1832 3844 [data20_2, data20_3]
noncomputable def data21_3 : Block := childBatch 16 0 2629 3845 [data20_3, data20_4, data20_5]
noncomputable def data21_4 : Block := childBatch 16 0 28 3844 [data20_5, data20_6]
noncomputable def data21_5 : Block := childBatch 16 0 603 3845 [data20_6, data20_7]
noncomputable def data21_6 : Block := childBatch 16 0 1230 3844 [data20_7, data20_8]
noncomputable def data21_7 : Block := childBatch 16 0 1850 3845 [data20_8, data20_9]
noncomputable def data21_8 : Block := childBatch 16 0 2554 3844 [data20_9, data20_10, data20_11]
noncomputable def data21_9 : Block := childBatch 16 0 372 3845 [data20_11, data20_12]
noncomputable def data21_10 : Block := childBatch 16 0 1389 3845 [data20_12, data20_13]

noncomputable def data22_0 : Block := childBatch 16 0 0 3954 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1557 3954 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 16 0 2654 3954 [data21_2, data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 16 0 717 3954 [data21_4, data21_5]
noncomputable def data22_4 : Block := childBatch 16 0 1787 3954 [data21_5, data21_6]
noncomputable def data22_5 : Block := childBatch 16 0 2904 3954 [data21_6, data21_7, data21_8]
noncomputable def data22_6 : Block := childBatch 16 0 530 3954 [data21_8, data21_9]
noncomputable def data22_7 : Block := childBatch 16 0 1549 3955 [data21_9, data21_10]

noncomputable def data23_0 : Block := childBatch 16 0 0 3687 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1348 3687 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 16 0 1748 3687 [data22_2, data22_3]
noncomputable def data23_3 : Block := childBatch 16 0 2188 3688 [data22_3, data22_4]
noncomputable def data23_4 : Block := childBatch 16 0 2391 3687 [data22_4, data22_5]
noncomputable def data23_5 : Block := childBatch 16 0 2631 3687 [data22_5, data22_6]
noncomputable def data23_6 : Block := childBatch 16 0 2801 3688 [data22_6, data22_7]

noncomputable def data24_0 : Block := childBatch 16 0 0 3816 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 1856 3816 [data23_1, data23_2]
noncomputable def data24_2 : Block := childBatch 16 0 2471 3816 [data23_2, data23_3]
noncomputable def data24_3 : Block := childBatch 16 0 2787 3816 [data23_3, data23_4]
noncomputable def data24_4 : Block := childBatch 16 0 3121 3816 [data23_4, data23_5]
noncomputable def data24_5 : Block := childBatch 16 0 3405 3816 [data23_5, data23_6]

noncomputable def data25_0 : Block := childBatch 16 0 0 3725 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 16 0 1912 3726 [data24_1, data24_2]
noncomputable def data25_2 : Block := childBatch 16 0 2631 3726 [data24_2, data24_3]
noncomputable def data25_3 : Block := childBatch 16 0 2962 3726 [data24_3, data24_4]
noncomputable def data25_4 : Block := childBatch 16 0 3484 3726 [data24_4, data24_5]

noncomputable def data26_0 : Block := childBatch 16 0 0 4031 [data25_0, data25_1]
noncomputable def data26_1 : Block := childBatch 16 0 2048 4031 [data25_1, data25_2]
noncomputable def data26_2 : Block := childBatch 16 0 2879 4031 [data25_2, data25_3, data25_4]
noncomputable def data26_3 : Block := childBatch 16 0 174 4032 [data25_4]

noncomputable def data27_0 : Block := childBatch 16 0 0 3905 [data26_0, data26_1]
noncomputable def data27_1 : Block := childBatch 16 0 1610 3906 [data26_1, data26_2]
noncomputable def data27_2 : Block := childBatch 16 0 2646 3906 [data26_2, data26_3]

noncomputable def data28_0 : Block := childBatch 16 0 0 3199 [data27_0, data27_1]
noncomputable def data28_1 : Block := childBatch 16 0 1395 3200 [data27_1, data27_2]

noncomputable def data29_0 : Block := childBatch 16 0 0 2718 [data28_0, data28_1]

noncomputable def data30_0 : Block := childBatch 16 0 0 555 [data29_0]

noncomputable def data31_0 : Block := childBatch 16 0 0 21 [data30_0]

