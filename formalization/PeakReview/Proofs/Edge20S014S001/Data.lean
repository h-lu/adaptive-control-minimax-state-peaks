module

public import PeakReview.Proofs.Edge20S014.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 2426 3999 [Edge20S014.data18_13, Edge20S014.data18_14]
noncomputable def data0_1 : Block := childBatch 20 0 2752 4000 [Edge20S014.data18_14, Edge20S014.data18_15]
noncomputable def data0_2 : Block := childBatch 20 0 2879 4000 [Edge20S014.data18_15, Edge20S014.data18_16]
noncomputable def data0_3 : Block := childBatch 20 0 2935 4000 [Edge20S014.data18_16, Edge20S014.data18_17]
noncomputable def data0_4 : Block := childBatch 20 0 2991 4000 [Edge20S014.data18_17, Edge20S014.data18_18]
noncomputable def data0_5 : Block := childBatch 20 0 2995 4000 [Edge20S014.data18_18, Edge20S014.data18_19]
noncomputable def data0_6 : Block := childBatch 20 0 3251 4000 [Edge20S014.data18_19, Edge20S014.data18_20, Edge20S014.data18_21]
noncomputable def data0_7 : Block := childBatch 20 0 158 4000 [Edge20S014.data18_21, Edge20S014.data18_22]
noncomputable def data0_8 : Block := childBatch 20 0 488 4000 [Edge20S014.data18_22, Edge20S014.data18_23]
noncomputable def data0_9 : Block := childBatch 20 0 973 4000 [Edge20S014.data18_23, Edge20S014.data18_24]
noncomputable def data0_10 : Block := childBatch 20 0 1585 4000 [Edge20S014.data18_24, Edge20S014.data18_25]
noncomputable def data0_11 : Block := childBatch 20 0 2222 4000 [Edge20S014.data18_25, Edge20S014.data18_26]

noncomputable def data1_0 : Block := childBatch 20 0 0 3752 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 442 3753 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 775 3752 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 20 0 1127 3753 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 20 0 1377 3753 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 20 0 1626 3752 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 20 0 1885 3753 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 20 0 2083 3753 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 20 0 2145 3752 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 20 0 2451 3753 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 20 0 2817 3753 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 20 0 0 3865 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 285 3866 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 551 3866 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 20 0 595 3866 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 20 0 509 3866 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 20 0 379 3865 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 20 0 213 3866 [data1_6]
noncomputable def data2_7 : Block := childBatch 20 0 4079 3866 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 20 0 3864 3866 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 20 0 3660 3866 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 20 0 3624 3866 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 20 0 0 3992 [data2_0]
noncomputable def data3_1 : Block := childBatch 20 0 3992 3993 [data2_0, data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 39 3992 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 20 0 137 3993 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 20 0 167 3992 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 20 0 4 3993 [data2_5]
noncomputable def data3_6 : Block := childBatch 20 0 3997 3992 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 20 0 3603 3993 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 20 0 3361 3992 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 20 0 3416 3993 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 20 0 3487 3993 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 20 0 0 3796 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 20 0 68 3796 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 20 0 120 3796 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 20 0 195 3796 [data3_3]
noncomputable def data4_4 : Block := childBatch 20 0 3991 3796 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 20 0 3794 3796 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 20 0 3361 3796 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 20 0 2568 3796 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 20 0 1787 3796 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 20 0 1259 3796 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 20 0 781 3796 [data3_9, data3_10]
noncomputable def data4_11 : Block := childBatch 20 0 342 3796 [data3_10]

noncomputable def data5_0 : Block := childBatch 20 0 0 3914 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 462 3914 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 20 0 1055 3914 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 20 0 2030 3914 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 20 0 2548 3914 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 20 0 2834 3914 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 20 0 2821 3914 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 20 0 2750 3914 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 20 0 2789 3914 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 20 0 2771 3914 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 20 0 2924 3914 [data4_10, data4_11]

noncomputable def data6_0 : Block := childBatch 20 0 0 3846 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 20 0 636 3847 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 20 0 1355 3847 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 20 0 2378 3847 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 20 0 3047 3847 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 20 0 3289 3846 [data5_5, data5_6]
noncomputable def data6_6 : Block := childBatch 20 0 3470 3847 [data5_6, data5_7]
noncomputable def data6_7 : Block := childBatch 20 0 3730 3847 [data5_7, data5_8]
noncomputable def data6_8 : Block := childBatch 20 0 3804 3847 [data5_8, data5_9]
noncomputable def data6_9 : Block := childBatch 20 0 3650 3847 [data5_9, data5_10]

noncomputable def data7_0 : Block := childBatch 20 0 0 3662 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 20 0 822 3663 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 20 0 1612 3663 [data6_2, data6_3]
noncomputable def data7_3 : Block := childBatch 20 0 2573 3662 [data6_3, data6_4]
noncomputable def data7_4 : Block := childBatch 20 0 3159 3663 [data6_4, data6_5, data6_6]
noncomputable def data7_5 : Block := childBatch 20 0 163 3663 [data6_6, data6_7]
noncomputable def data7_6 : Block := childBatch 20 0 385 3662 [data6_7, data6_8]
noncomputable def data7_7 : Block := childBatch 20 0 300 3663 [data6_8, data6_9]
noncomputable def data7_8 : Block := childBatch 20 0 99 3663 [data6_9]

noncomputable def data8_0 : Block := childBatch 20 0 0 3721 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 20 0 1553 3721 [data7_1, data7_2, data7_3]
noncomputable def data8_2 : Block := childBatch 20 0 1212 3722 [data7_3, data7_4, data7_5]
noncomputable def data8_3 : Block := childBatch 20 0 208 3721 [data7_5, data7_6]
noncomputable def data8_4 : Block := childBatch 20 0 1651 3721 [data7_6, data7_7]
noncomputable def data8_5 : Block := childBatch 20 0 2553 3722 [data7_7, data7_8]

noncomputable def data9_0 : Block := childBatch 20 0 0 3065 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 20 0 1838 3065 [data8_1, data8_2, data8_3]
noncomputable def data9_2 : Block := childBatch 20 0 896 3065 [data8_3, data8_4]
noncomputable def data9_3 : Block := childBatch 20 0 1719 3066 [data8_4, data8_5]

noncomputable def data10_0 : Block := childBatch 20 0 0 2438 [data9_0, data9_1, data9_2]
noncomputable def data10_1 : Block := childBatch 20 0 397 2439 [data9_2, data9_3]

noncomputable def data11_0 : Block := childBatch 20 0 0 2158 [data10_0, data10_1]

noncomputable def data12_0 : Block := childBatch 20 0 0 1045 [data11_0]

noncomputable def data13_0 : Block := childBatch 20 0 0 579 [data12_0]

noncomputable def data14_0 : Block := childBatch 20 0 0 218 [data13_0]

noncomputable def data15_0 : Block := childBatch 20 0 0 12 [data14_0]

noncomputable def data16_0 : Block := childBatch 20 0 0 9 [data15_0]

