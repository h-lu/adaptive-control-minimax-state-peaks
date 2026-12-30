module

public import PeakReview.Proofs.Edge16S101.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 471 3970 [Edge16S101.data19_11]
noncomputable def data0_1 : Block := childBatch 16 0 4441 3970 [Edge16S101.data19_11, Edge16S101.data19_12]
noncomputable def data0_2 : Block := childBatch 16 0 3448 3970 [Edge16S101.data19_12, Edge16S101.data19_13]
noncomputable def data0_3 : Block := childBatch 16 0 2464 3970 [Edge16S101.data19_13, Edge16S101.data19_14]
noncomputable def data0_4 : Block := childBatch 16 0 1517 3970 [Edge16S101.data19_14, Edge16S101.data19_15]
noncomputable def data0_5 : Block := childBatch 16 0 905 3970 [Edge16S101.data19_15, Edge16S101.data19_16]
noncomputable def data0_6 : Block := childBatch 16 0 216 3970 [Edge16S101.data19_16]
noncomputable def data0_7 : Block := childBatch 16 0 4186 3970 [Edge16S101.data19_16, Edge16S101.data19_17]
noncomputable def data0_8 : Block := childBatch 16 0 3575 3970 [Edge16S101.data19_17, Edge16S101.data19_18]
noncomputable def data0_9 : Block := childBatch 16 0 3099 3970 [Edge16S101.data19_18, Edge16S101.data19_19]
noncomputable def data0_10 : Block := childBatch 16 0 2378 3970 [Edge16S101.data19_19, Edge16S101.data19_20]
noncomputable def data0_11 : Block := childBatch 16 0 1787 3970 [Edge16S101.data19_20, Edge16S101.data19_21]
noncomputable def data0_12 : Block := childBatch 16 0 1024 3971 [Edge16S101.data19_21, Edge16S101.data19_22]

noncomputable def data1_0 : Block := childBatch 16 0 0 3834 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3834 3834 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3346 3835 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2860 3834 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2471 3835 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2177 3834 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 1886 3835 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1632 3834 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1475 3834 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1358 3835 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1228 3834 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 1039 3835 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 777 3834 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 373 3835 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3817 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3817 3818 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3718 3818 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3703 3818 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3693 3818 [data1_3, data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 30 3818 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 121 3818 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 114 3818 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 208 3818 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 319 3818 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 240 3818 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 170 3818 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 28 3818 [data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 3846 3818 [data1_12, data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3924 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3924 3924 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3812 3924 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3671 3925 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3531 3924 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 3570 3924 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3683 3925 [data2_5, data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 64 3924 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 37 3924 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 42 3924 [data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 3966 3925 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 3889 3924 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 3893 3924 [data2_11, data2_12, data2_13]
noncomputable def data3_13 : Block := childBatch 16 0 32 3925 [data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3975 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 208 3975 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 454 3975 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 586 3975 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 597 3975 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 672 3975 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 697 3975 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 709 3975 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 669 3975 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 640 3975 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 544 3975 [data3_10, data3_11]
noncomputable def data4_11 : Block := childBatch 16 0 465 3975 [data3_11, data3_12]
noncomputable def data4_12 : Block := childBatch 16 0 287 3975 [data3_12, data3_13]
noncomputable def data4_13 : Block := childBatch 16 0 65 3976 [data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3836 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 3836 3837 [data4_0, data4_1]
noncomputable def data5_2 : Block := childBatch 16 0 3440 3837 [data4_1, data4_2]
noncomputable def data5_3 : Block := childBatch 16 0 2923 3836 [data4_2, data4_3]
noncomputable def data5_4 : Block := childBatch 16 0 2503 3837 [data4_3, data4_4]
noncomputable def data5_5 : Block := childBatch 16 0 1929 3837 [data4_4, data4_5]
noncomputable def data5_6 : Block := childBatch 16 0 1569 3836 [data4_5, data4_6]
noncomputable def data5_7 : Block := childBatch 16 0 1260 3837 [data4_6, data4_7]
noncomputable def data5_8 : Block := childBatch 16 0 650 3837 [data4_7, data4_8]
noncomputable def data5_9 : Block := childBatch 16 0 113 3836 [data4_8]
noncomputable def data5_10 : Block := childBatch 16 0 3949 3837 [data4_8, data4_9]
noncomputable def data5_11 : Block := childBatch 16 0 3382 3837 [data4_9, data4_10]
noncomputable def data5_12 : Block := childBatch 16 0 2663 3836 [data4_10, data4_11]
noncomputable def data5_13 : Block := childBatch 16 0 1905 3837 [data4_11, data4_12]
noncomputable def data5_14 : Block := childBatch 16 0 1168 3837 [data4_12, data4_13]
noncomputable def data5_15 : Block := childBatch 16 0 551 3837 [data4_13]

noncomputable def data6_0 : Block := childBatch 16 0 0 3889 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 6 3889 [data5_1]
noncomputable def data6_2 : Block := childBatch 16 0 3895 3889 [data5_1, data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 1 3889 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 27 3889 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 16 0 133 3889 [data5_5, data5_6]
noncomputable def data6_6 : Block := childBatch 16 0 345 3889 [data5_6, data5_7]
noncomputable def data6_7 : Block := childBatch 16 0 502 3889 [data5_7, data5_8]
noncomputable def data6_8 : Block := childBatch 16 0 580 3889 [data5_8, data5_9]
noncomputable def data6_9 : Block := childBatch 16 0 450 3889 [data5_9, data5_10]
noncomputable def data6_10 : Block := childBatch 16 0 481 3889 [data5_10, data5_11]
noncomputable def data6_11 : Block := childBatch 16 0 482 3889 [data5_11, data5_12]
noncomputable def data6_12 : Block := childBatch 16 0 488 3889 [data5_12, data5_13]
noncomputable def data6_13 : Block := childBatch 16 0 289 3889 [data5_13, data5_14]
noncomputable def data6_14 : Block := childBatch 16 0 83 3889 [data5_14, data5_15]
noncomputable def data6_15 : Block := childBatch 16 0 117 3889 [data5_15]

noncomputable def data7_0 : Block := childBatch 16 0 0 4002 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 873 4003 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 16 0 1512 4003 [data6_2, data6_3]
noncomputable def data7_3 : Block := childBatch 16 0 2165 4002 [data6_3, data6_4, data6_5]
noncomputable def data7_4 : Block := childBatch 16 0 403 4003 [data6_5, data6_6]
noncomputable def data7_5 : Block := childBatch 16 0 1411 4003 [data6_6, data6_7]
noncomputable def data7_6 : Block := childBatch 16 0 2348 4002 [data6_7, data6_8, data6_9]
noncomputable def data7_7 : Block := childBatch 16 0 456 4003 [data6_9, data6_10]
noncomputable def data7_8 : Block := childBatch 16 0 1696 4003 [data6_10, data6_11, data6_12]
noncomputable def data7_9 : Block := childBatch 16 0 5 4002 [data6_12, data6_13]
noncomputable def data7_10 : Block := childBatch 16 0 970 4003 [data6_13, data6_14]
noncomputable def data7_11 : Block := childBatch 16 0 1853 4003 [data6_14, data6_15]

noncomputable def data8_0 : Block := childBatch 16 0 0 3905 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 840 3906 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 16 0 1308 3905 [data7_2, data7_3]
noncomputable def data8_3 : Block := childBatch 16 0 1783 3906 [data7_3, data7_4]
noncomputable def data8_4 : Block := childBatch 16 0 2674 3905 [data7_4, data7_5, data7_6]
noncomputable def data8_5 : Block := childBatch 16 0 1058 3906 [data7_6, data7_7]
noncomputable def data8_6 : Block := childBatch 16 0 1997 3905 [data7_7, data7_8, data7_9]
noncomputable def data8_7 : Block := childBatch 16 0 219 3906 [data7_9, data7_10]
noncomputable def data8_8 : Block := childBatch 16 0 1228 3906 [data7_10, data7_11]

noncomputable def data9_0 : Block := childBatch 16 0 0 3769 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 1536 3770 [data8_1, data8_2, data8_3]
noncomputable def data9_2 : Block := childBatch 16 0 224 3770 [data8_3, data8_4]
noncomputable def data9_3 : Block := childBatch 16 0 1706 3770 [data8_4, data8_5]
noncomputable def data9_4 : Block := childBatch 16 0 2699 3770 [data8_5, data8_6, data8_7]
noncomputable def data9_5 : Block := childBatch 16 0 839 3770 [data8_7, data8_8]

noncomputable def data10_0 : Block := childBatch 16 0 0 3819 [data9_0, data9_1, data9_2]
noncomputable def data10_1 : Block := childBatch 16 0 303 3820 [data9_2, data9_3, data9_4]
noncomputable def data10_2 : Block := childBatch 16 0 265 3820 [data9_4, data9_5]

noncomputable def data11_0 : Block := childBatch 16 0 0 2422 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 826 2423 [data10_1, data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 1700 [data11_0, data11_1]

noncomputable def data13_0 : Block := childBatch 16 0 0 409 [data12_0]

noncomputable def data14_0 : Block := childBatch 16 0 0 35 [data13_0]

