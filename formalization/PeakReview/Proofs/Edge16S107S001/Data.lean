module

public import PeakReview.Proofs.Edge16S107.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1365 3804 [Edge16S107.data20_12, Edge16S107.data20_13]
noncomputable def data0_1 : Block := childBatch 16 0 1212 3804 [Edge16S107.data20_13, Edge16S107.data20_14]
noncomputable def data0_2 : Block := childBatch 16 0 1196 3805 [Edge16S107.data20_14, Edge16S107.data20_15]
noncomputable def data0_3 : Block := childBatch 16 0 959 3804 [Edge16S107.data20_15, Edge16S107.data20_16]
noncomputable def data0_4 : Block := childBatch 16 0 768 3805 [Edge16S107.data20_16, Edge16S107.data20_17]
noncomputable def data0_5 : Block := childBatch 16 0 389 3804 [Edge16S107.data20_17, Edge16S107.data20_18]
noncomputable def data0_6 : Block := childBatch 16 0 37 3805 [Edge16S107.data20_18]
noncomputable def data0_7 : Block := childBatch 16 0 3842 3804 [Edge16S107.data20_18, Edge16S107.data20_19]
noncomputable def data0_8 : Block := childBatch 16 0 3534 3805 [Edge16S107.data20_19, Edge16S107.data20_20]
noncomputable def data0_9 : Block := childBatch 16 0 3265 3804 [Edge16S107.data20_20, Edge16S107.data20_21]
noncomputable def data0_10 : Block := childBatch 16 0 2977 3805 [Edge16S107.data20_21, Edge16S107.data20_22]
noncomputable def data0_11 : Block := childBatch 16 0 2626 3804 [Edge16S107.data20_22, Edge16S107.data20_23]
noncomputable def data0_12 : Block := childBatch 16 0 2299 3805 [Edge16S107.data20_23, Edge16S107.data20_24]

noncomputable def data1_0 : Block := childBatch 16 0 0 3763 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 109 3763 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 320 3764 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 322 3763 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 232 3763 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 85 3764 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 47 3763 [data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 3810 3764 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3737 3763 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 3632 3763 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 3625 3764 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 3639 3763 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 3574 3764 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3947 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3947 3947 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3886 3947 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3840 3947 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3778 3948 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3699 3947 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 3686 3947 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 3637 3947 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 3599 3948 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 3599 3947 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 3636 3947 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 3725 3947 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 3771 3948 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3796 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3796 3796 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3643 3796 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3278 3796 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2843 3796 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2411 3796 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2154 3796 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 1879 3796 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 1517 3796 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1163 3796 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 813 3796 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 575 3796 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 320 3796 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 99 3796 [data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3935 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3935 3935 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3594 3935 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 3167 3936 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 2594 3935 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 2053 3935 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 1397 3936 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 876 3935 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 305 3935 [data3_7]
noncomputable def data4_9 : Block := childBatch 16 0 4240 3936 [data3_7, data3_8]
noncomputable def data4_10 : Block := childBatch 16 0 3530 3935 [data3_8, data3_9]
noncomputable def data4_11 : Block := childBatch 16 0 2919 3935 [data3_9, data3_10]
noncomputable def data4_12 : Block := childBatch 16 0 2304 3936 [data3_10, data3_11]
noncomputable def data4_13 : Block := childBatch 16 0 1709 3935 [data3_11, data3_12]
noncomputable def data4_14 : Block := childBatch 16 0 1004 3935 [data3_12, data3_13]
noncomputable def data4_15 : Block := childBatch 16 0 485 3936 [data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3970 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 3970 3971 [data4_0, data4_1]
noncomputable def data5_2 : Block := childBatch 16 0 3871 3971 [data4_1, data4_2]
noncomputable def data5_3 : Block := childBatch 16 0 3817 3971 [data4_2, data4_3]
noncomputable def data5_4 : Block := childBatch 16 0 3558 3970 [data4_3, data4_4]
noncomputable def data5_5 : Block := childBatch 16 0 3308 3971 [data4_4, data4_5]
noncomputable def data5_6 : Block := childBatch 16 0 3058 3971 [data4_5, data4_6]
noncomputable def data5_7 : Block := childBatch 16 0 2849 3971 [data4_6, data4_7]
noncomputable def data5_8 : Block := childBatch 16 0 2559 3970 [data4_7, data4_8]
noncomputable def data5_9 : Block := childBatch 16 0 2147 3971 [data4_8, data4_9]
noncomputable def data5_10 : Block := childBatch 16 0 1790 3971 [data4_9, data4_10]
noncomputable def data5_11 : Block := childBatch 16 0 1506 3971 [data4_10, data4_11]
noncomputable def data5_12 : Block := childBatch 16 0 1202 3970 [data4_11, data4_12]
noncomputable def data5_13 : Block := childBatch 16 0 917 3971 [data4_12, data4_13]
noncomputable def data5_14 : Block := childBatch 16 0 694 3971 [data4_13, data4_14]
noncomputable def data5_15 : Block := childBatch 16 0 407 3971 [data4_14, data4_15]
noncomputable def data5_16 : Block := childBatch 16 0 137 3971 [data4_15]

noncomputable def data6_0 : Block := childBatch 16 0 0 3976 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 782 3977 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1488 3976 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 2132 3977 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 2689 3976 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 16 0 3188 3977 [data5_5, data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 412 3977 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 900 3976 [data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 1422 3977 [data5_9, data5_10]
noncomputable def data6_9 : Block := childBatch 16 0 2017 3976 [data5_10, data5_11]
noncomputable def data6_10 : Block := childBatch 16 0 2725 3977 [data5_11, data5_12, data5_13]
noncomputable def data6_11 : Block := childBatch 16 0 352 3976 [data5_13, data5_14]
noncomputable def data6_12 : Block := childBatch 16 0 1178 3977 [data5_14, data5_15]
noncomputable def data6_13 : Block := childBatch 16 0 2071 3977 [data5_15, data5_16]

noncomputable def data7_0 : Block := childBatch 16 0 0 4010 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 876 4011 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 16 0 1624 4011 [data6_2, data6_3]
noncomputable def data7_3 : Block := childBatch 16 0 2515 4011 [data6_3, data6_4, data6_5]
noncomputable def data7_4 : Block := childBatch 16 0 313 4011 [data6_5, data6_6]
noncomputable def data7_5 : Block := childBatch 16 0 1107 4011 [data6_6, data6_7]
noncomputable def data7_6 : Block := childBatch 16 0 1958 4011 [data6_7, data6_8]
noncomputable def data7_7 : Block := childBatch 16 0 2629 4011 [data6_8, data6_9, data6_10]
noncomputable def data7_8 : Block := childBatch 16 0 232 4011 [data6_10, data6_11]
noncomputable def data7_9 : Block := childBatch 16 0 1324 4011 [data6_11, data6_12]
noncomputable def data7_10 : Block := childBatch 16 0 2135 4011 [data6_12, data6_13]

noncomputable def data8_0 : Block := childBatch 16 0 0 3689 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1269 3690 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 16 0 2459 3690 [data7_2, data7_3, data7_4]
noncomputable def data8_3 : Block := childBatch 16 0 1087 3690 [data7_4, data7_5]
noncomputable def data8_4 : Block := childBatch 16 0 1803 3690 [data7_5, data7_6]
noncomputable def data8_5 : Block := childBatch 16 0 2398 3690 [data7_6, data7_7]
noncomputable def data8_6 : Block := childBatch 16 0 2961 3690 [data7_7, data7_8, data7_9]
noncomputable def data8_7 : Block := childBatch 16 0 1043 3690 [data7_9, data7_10]

noncomputable def data9_0 : Block := childBatch 16 0 0 3358 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 1336 3359 [data8_1, data8_2, data8_3]
noncomputable def data9_2 : Block := childBatch 16 0 466 3359 [data8_3, data8_4]
noncomputable def data9_3 : Block := childBatch 16 0 1496 3359 [data8_4, data8_5, data8_6]
noncomputable def data9_4 : Block := childBatch 16 0 209 3359 [data8_6, data8_7]

noncomputable def data10_0 : Block := childBatch 16 0 0 3524 [data9_0, data9_1, data9_2]
noncomputable def data10_1 : Block := childBatch 16 0 500 3525 [data9_2, data9_3, data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 1912 [data10_0, data10_1]

noncomputable def data12_0 : Block := childBatch 16 0 0 764 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 419 [data12_0]

noncomputable def data14_0 : Block := childBatch 16 0 0 150 [data13_0]

noncomputable def data15_0 : Block := childBatch 16 0 0 6 [data14_0]

