module

public import PeakReview.Proofs.Edge20S014.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 2768 3999 [Edge20S014.data18_53, Edge20S014.data18_54]
noncomputable def data0_1 : Block := childBatch 20 0 2864 4000 [Edge20S014.data18_54, Edge20S014.data18_55]
noncomputable def data0_2 : Block := childBatch 20 0 2857 4000 [Edge20S014.data18_55, Edge20S014.data18_56]
noncomputable def data0_3 : Block := childBatch 20 0 2795 4000 [Edge20S014.data18_56, Edge20S014.data18_57]
noncomputable def data0_4 : Block := childBatch 20 0 2754 4000 [Edge20S014.data18_57, Edge20S014.data18_58]
noncomputable def data0_5 : Block := childBatch 20 0 2795 4000 [Edge20S014.data18_58, Edge20S014.data18_59]
noncomputable def data0_6 : Block := childBatch 20 0 2885 3999 [Edge20S014.data18_59, Edge20S014.data18_60]
noncomputable def data0_7 : Block := childBatch 20 0 2986 4000 [Edge20S014.data18_60, Edge20S014.data18_61]
noncomputable def data0_8 : Block := childBatch 20 0 3063 4000 [Edge20S014.data18_61, Edge20S014.data18_62]
noncomputable def data0_9 : Block := childBatch 20 0 3322 4000 [Edge20S014.data18_62, Edge20S014.data18_63, Edge20S014.data18_64]
noncomputable def data0_10 : Block := childBatch 20 0 108 4000 [Edge20S014.data18_64, Edge20S014.data18_65]
noncomputable def data0_11 : Block := childBatch 20 0 523 4000 [Edge20S014.data18_65, Edge20S014.data18_66]

noncomputable def data1_0 : Block := childBatch 20 0 0 3889 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 92 3889 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 19 3889 [data0_2]
noncomputable def data1_3 : Block := childBatch 20 0 3908 3889 [data0_2, data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 20 0 50 3889 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 20 0 186 3889 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 20 0 483 3889 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 20 0 824 3889 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 20 0 1268 3889 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 20 0 1901 3889 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 20 0 2650 3890 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 20 0 0 3723 [data1_0]
noncomputable def data2_1 : Block := childBatch 20 0 3723 3724 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 20 0 3522 3723 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 20 0 3051 3724 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 20 0 2415 3724 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 20 0 2079 3723 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 20 0 1967 3724 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 20 0 2080 3724 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 20 0 2271 3723 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 20 0 2543 3724 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 20 0 2939 3724 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 20 0 0 4030 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 78 4030 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 8 4030 [data2_2]
noncomputable def data3_3 : Block := childBatch 20 0 4038 4030 [data2_2, data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 20 0 56 4030 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 20 0 305 4030 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 20 0 652 4030 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 20 0 1227 4030 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 20 0 1878 4030 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 20 0 2466 4031 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 20 0 0 4001 [data3_0]
noncomputable def data4_1 : Block := childBatch 20 0 4001 4001 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 20 0 3769 4001 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 20 0 3669 4002 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 20 0 3215 4001 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 20 0 2828 4001 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 20 0 2709 4002 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 20 0 2739 4001 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 20 0 3172 4001 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 20 0 3497 4002 [data3_8, data3_9]

noncomputable def data5_0 : Block := childBatch 20 0 0 3670 [data4_0]
noncomputable def data5_1 : Block := childBatch 20 0 3670 3670 [data4_0, data4_1]
noncomputable def data5_2 : Block := childBatch 20 0 3155 3670 [data4_1, data4_2]
noncomputable def data5_3 : Block := childBatch 20 0 2730 3670 [data4_2, data4_3]
noncomputable def data5_4 : Block := childBatch 20 0 2150 3670 [data4_3, data4_4]
noncomputable def data5_5 : Block := childBatch 20 0 1377 3670 [data4_4, data4_5]
noncomputable def data5_6 : Block := childBatch 20 0 728 3670 [data4_5, data4_6]
noncomputable def data5_7 : Block := childBatch 20 0 171 3670 [data4_6]
noncomputable def data5_8 : Block := childBatch 20 0 3841 3670 [data4_6, data4_7]
noncomputable def data5_9 : Block := childBatch 20 0 3562 3670 [data4_7, data4_8]
noncomputable def data5_10 : Block := childBatch 20 0 3361 3671 [data4_8, data4_9]

noncomputable def data6_0 : Block := childBatch 20 0 0 3782 [data5_0]
noncomputable def data6_1 : Block := childBatch 20 0 3782 3783 [data5_0, data5_1]
noncomputable def data6_2 : Block := childBatch 20 0 3628 3782 [data5_1, data5_2]
noncomputable def data6_3 : Block := childBatch 20 0 3527 3783 [data5_2, data5_3]
noncomputable def data6_4 : Block := childBatch 20 0 3403 3782 [data5_3, data5_4]
noncomputable def data6_5 : Block := childBatch 20 0 3065 3783 [data5_4, data5_5]
noncomputable def data6_6 : Block := childBatch 20 0 2770 3782 [data5_5, data5_6]
noncomputable def data6_7 : Block := childBatch 20 0 2431 3783 [data5_6, data5_7]
noncomputable def data6_8 : Block := childBatch 20 0 2034 3782 [data5_7, data5_8]
noncomputable def data6_9 : Block := childBatch 20 0 2021 3783 [data5_8, data5_9]
noncomputable def data6_10 : Block := childBatch 20 0 2297 3783 [data5_9, data5_10]

noncomputable def data7_0 : Block := childBatch 20 0 0 3758 [data6_0]
noncomputable def data7_1 : Block := childBatch 20 0 3758 3758 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 20 0 3335 3758 [data6_1, data6_2]
noncomputable def data7_3 : Block := childBatch 20 0 3330 3758 [data6_2, data6_3]
noncomputable def data7_4 : Block := childBatch 20 0 3400 3758 [data6_3, data6_4]
noncomputable def data7_5 : Block := childBatch 20 0 3273 3758 [data6_4, data6_5]
noncomputable def data7_6 : Block := childBatch 20 0 3058 3758 [data6_5, data6_6]
noncomputable def data7_7 : Block := childBatch 20 0 2693 3758 [data6_6, data6_7]
noncomputable def data7_8 : Block := childBatch 20 0 2472 3758 [data6_7, data6_8]
noncomputable def data7_9 : Block := childBatch 20 0 2162 3758 [data6_8, data6_9]
noncomputable def data7_10 : Block := childBatch 20 0 2217 3759 [data6_9, data6_10]

noncomputable def data8_0 : Block := childBatch 20 0 0 3754 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 20 0 474 3755 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 20 0 1305 3754 [data7_2, data7_3]
noncomputable def data8_3 : Block := childBatch 20 0 2188 3755 [data7_3, data7_4]
noncomputable def data8_4 : Block := childBatch 20 0 2969 3754 [data7_4, data7_5, data7_6]
noncomputable def data8_5 : Block := childBatch 20 0 444 3755 [data7_6, data7_7]
noncomputable def data8_6 : Block := childBatch 20 0 1248 3754 [data7_7, data7_8]
noncomputable def data8_7 : Block := childBatch 20 0 1831 3755 [data7_8, data7_9]
noncomputable def data8_8 : Block := childBatch 20 0 2193 3755 [data7_9, data7_10]

noncomputable def data9_0 : Block := childBatch 20 0 0 3490 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 20 0 111 3490 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 20 0 706 3490 [data8_2, data8_3]
noncomputable def data9_3 : Block := childBatch 20 0 1591 3490 [data8_3, data8_4]
noncomputable def data9_4 : Block := childBatch 20 0 2454 3490 [data8_4, data8_5, data8_6]
noncomputable def data9_5 : Block := childBatch 20 0 456 3490 [data8_6, data8_7]
noncomputable def data9_6 : Block := childBatch 20 0 1020 3490 [data8_7, data8_8]

noncomputable def data10_0 : Block := childBatch 20 0 0 3894 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 20 0 1637 3894 [data9_1, data9_2, data9_3, data9_4]
noncomputable def data10_2 : Block := childBatch 20 0 629 3895 [data9_4, data9_5, data9_6]

noncomputable def data11_0 : Block := childBatch 20 0 0 3313 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 20 0 782 3314 [data10_1, data10_2]

noncomputable def data12_0 : Block := childBatch 20 0 0 2184 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 20 0 162 2185 [data11_1]

noncomputable def data13_0 : Block := childBatch 20 0 0 3413 [data12_0, data12_1]

noncomputable def data14_0 : Block := childBatch 20 0 0 2058 [data13_0]

noncomputable def data15_0 : Block := childBatch 20 0 0 473 [data14_0]

noncomputable def data16_0 : Block := childBatch 20 0 0 109 [data15_0]

noncomputable def data17_0 : Block := childBatch 20 0 0 3 [data16_0]

