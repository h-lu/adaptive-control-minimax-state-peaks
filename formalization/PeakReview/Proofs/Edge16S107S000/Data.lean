module

public import PeakReview.Proofs.Edge16S107.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3804 [Edge16S107.data20_0]
noncomputable def data0_1 : Block := childBatch 16 0 3804 3804 [Edge16S107.data20_0, Edge16S107.data20_1]
noncomputable def data0_2 : Block := childBatch 16 0 3644 3805 [Edge16S107.data20_1, Edge16S107.data20_2]
noncomputable def data0_3 : Block := childBatch 16 0 3451 3804 [Edge16S107.data20_2, Edge16S107.data20_3]
noncomputable def data0_4 : Block := childBatch 16 0 3269 3805 [Edge16S107.data20_3, Edge16S107.data20_4]
noncomputable def data0_5 : Block := childBatch 16 0 3213 3804 [Edge16S107.data20_4, Edge16S107.data20_5]
noncomputable def data0_6 : Block := childBatch 16 0 3010 3805 [Edge16S107.data20_5, Edge16S107.data20_6]
noncomputable def data0_7 : Block := childBatch 16 0 2738 3804 [Edge16S107.data20_6, Edge16S107.data20_7]
noncomputable def data0_8 : Block := childBatch 16 0 2427 3805 [Edge16S107.data20_7, Edge16S107.data20_8]
noncomputable def data0_9 : Block := childBatch 16 0 2174 3804 [Edge16S107.data20_8, Edge16S107.data20_9]
noncomputable def data0_10 : Block := childBatch 16 0 1879 3805 [Edge16S107.data20_9, Edge16S107.data20_10]
noncomputable def data0_11 : Block := childBatch 16 0 1673 3804 [Edge16S107.data20_10, Edge16S107.data20_11]
noncomputable def data0_12 : Block := childBatch 16 0 1461 3805 [Edge16S107.data20_11, Edge16S107.data20_12]

noncomputable def data1_0 : Block := childBatch 16 0 0 3790 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 88 3791 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 106 3790 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 232 3791 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 325 3791 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 395 3790 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 448 3791 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 428 3790 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 335 3791 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 135 3791 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 76 3790 [data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 3866 3791 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 3746 3791 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3904 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 128 3905 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 280 3905 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 312 3905 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 337 3905 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 313 3905 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 372 3905 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 418 3905 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 337 3905 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 315 3905 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 196 3905 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 133 3905 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 33 3905 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3803 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 693 3804 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1120 3804 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1203 3804 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1236 3803 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 1205 3804 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 1209 3804 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 1124 3804 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 912 3803 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 499 3804 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 116 3804 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 50 3804 [data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 3854 3804 [data2_11, data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3808 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3808 3808 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3694 3809 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 3340 3808 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 2776 3809 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 2280 3808 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 1617 3808 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 1051 3809 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 407 3808 [data3_7]
noncomputable def data4_9 : Block := childBatch 16 0 4215 3809 [data3_7, data3_8]
noncomputable def data4_10 : Block := childBatch 16 0 3509 3808 [data3_8, data3_9]
noncomputable def data4_11 : Block := childBatch 16 0 2562 3808 [data3_9, data3_10]
noncomputable def data4_12 : Block := childBatch 16 0 1708 3809 [data3_10, data3_11]
noncomputable def data4_13 : Block := childBatch 16 0 1065 3808 [data3_11, data3_12]
noncomputable def data4_14 : Block := childBatch 16 0 516 3809 [data3_12]

noncomputable def data5_0 : Block := childBatch 16 0 0 3983 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 566 3983 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 962 3983 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 999 3983 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 970 3983 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 882 3983 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 766 3983 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 703 3983 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 615 3983 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 498 3983 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 16 0 276 3983 [data4_10, data4_11]
noncomputable def data5_11 : Block := childBatch 16 0 67 3983 [data4_11]
noncomputable def data5_12 : Block := childBatch 16 0 4050 3983 [data4_11, data4_12]
noncomputable def data5_13 : Block := childBatch 16 0 3834 3983 [data4_12, data4_13]
noncomputable def data5_14 : Block := childBatch 16 0 3828 3983 [data4_13, data4_14]

noncomputable def data6_0 : Block := childBatch 16 0 0 3941 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1272 3942 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 2382 3942 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 3191 3942 [data5_3, data5_4, data5_5]
noncomputable def data6_4 : Block := childBatch 16 0 426 3942 [data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 16 0 1092 3942 [data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 1772 3941 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 2363 3942 [data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 2938 3942 [data5_9, data5_10, data5_11]
noncomputable def data6_9 : Block := childBatch 16 0 486 3942 [data5_11, data5_12]
noncomputable def data6_10 : Block := childBatch 16 0 1240 3942 [data5_12, data5_13]
noncomputable def data6_11 : Block := childBatch 16 0 2044 3942 [data5_13, data5_14]

noncomputable def data7_0 : Block := childBatch 16 0 0 3830 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1567 3831 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 38 3830 [data6_3, data6_4]
noncomputable def data7_3 : Block := childBatch 16 0 1069 3831 [data6_4, data6_5]
noncomputable def data7_4 : Block := childBatch 16 0 2224 3830 [data6_5, data6_6, data6_7]
noncomputable def data7_5 : Block := childBatch 16 0 28 3831 [data6_7, data6_8]
noncomputable def data7_6 : Block := childBatch 16 0 592 3830 [data6_8, data6_9]
noncomputable def data7_7 : Block := childBatch 16 0 1020 3831 [data6_9, data6_10]
noncomputable def data7_8 : Block := childBatch 16 0 1674 3831 [data6_10, data6_11]

noncomputable def data8_0 : Block := childBatch 16 0 0 3371 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1704 3371 [data7_1, data7_2, data7_3]
noncomputable def data8_2 : Block := childBatch 16 0 932 3371 [data7_3, data7_4]
noncomputable def data8_3 : Block := childBatch 16 0 2099 3371 [data7_4, data7_5, data7_6]
noncomputable def data8_4 : Block := childBatch 16 0 341 3371 [data7_6, data7_7]
noncomputable def data8_5 : Block := childBatch 16 0 1146 3372 [data7_7, data7_8]

noncomputable def data9_0 : Block := childBatch 16 0 0 3870 [data8_0, data8_1, data8_2, data8_3]
noncomputable def data9_1 : Block := childBatch 16 0 256 3870 [data8_3, data8_4, data8_5]

noncomputable def data10_0 : Block := childBatch 16 0 0 2443 [data9_0, data9_1]

noncomputable def data11_0 : Block := childBatch 16 0 0 552 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 252 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 72 [data12_0]

