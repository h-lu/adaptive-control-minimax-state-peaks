module

public import PeakReview.Proofs.Edge20S016.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 121 3918 [Edge20S016.data19_12, Edge20S016.data19_13]
noncomputable def data0_1 : Block := childBatch 20 0 465 3919 [Edge20S016.data19_13, Edge20S016.data19_14]
noncomputable def data0_2 : Block := childBatch 20 0 780 3919 [Edge20S016.data19_14, Edge20S016.data19_15]
noncomputable def data0_3 : Block := childBatch 20 0 1034 3919 [Edge20S016.data19_15, Edge20S016.data19_16]
noncomputable def data0_4 : Block := childBatch 20 0 1134 3919 [Edge20S016.data19_16, Edge20S016.data19_17]
noncomputable def data0_5 : Block := childBatch 20 0 1298 3919 [Edge20S016.data19_17, Edge20S016.data19_18]
noncomputable def data0_6 : Block := childBatch 20 0 1493 3919 [Edge20S016.data19_18, Edge20S016.data19_19]
noncomputable def data0_7 : Block := childBatch 20 0 1807 3919 [Edge20S016.data19_19, Edge20S016.data19_20]
noncomputable def data0_8 : Block := childBatch 20 0 2123 3919 [Edge20S016.data19_20, Edge20S016.data19_21]
noncomputable def data0_9 : Block := childBatch 20 0 2381 3919 [Edge20S016.data19_21, Edge20S016.data19_22]
noncomputable def data0_10 : Block := childBatch 20 0 2555 3919 [Edge20S016.data19_22, Edge20S016.data19_23]

noncomputable def data1_0 : Block := childBatch 20 0 0 3969 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 113 3969 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 153 3969 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 20 0 124 3970 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 20 0 9 3969 [data0_4]
noncomputable def data1_5 : Block := childBatch 20 0 3978 3969 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 20 0 3861 3969 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 20 0 3840 3970 [data0_6, data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 20 0 63 3969 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 20 0 146 3969 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 20 0 151 3970 [data0_10]

noncomputable def data2_0 : Block := childBatch 20 0 0 3985 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 157 3986 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 191 3986 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 20 0 284 3986 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 20 0 354 3986 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 20 0 350 3985 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 20 0 189 3986 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 20 0 157 3986 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 20 0 257 3986 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 20 0 313 3986 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 20 0 204 3986 [data1_10]

noncomputable def data3_0 : Block := childBatch 20 0 0 3781 [data2_0]
noncomputable def data3_1 : Block := childBatch 20 0 3781 3781 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 20 0 3435 3781 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 20 0 3191 3782 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 20 0 2843 3781 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 20 0 2319 3781 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 20 0 1998 3781 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 20 0 1620 3782 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 20 0 1265 3781 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 20 0 1100 3781 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 20 0 828 3781 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 20 0 559 3782 [data2_10]

noncomputable def data4_0 : Block := childBatch 20 0 0 3903 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 20 0 222 3903 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 20 0 501 3903 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 20 0 784 3904 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 20 0 824 3903 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 20 0 1026 3903 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 20 0 1303 3903 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 20 0 1685 3904 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 20 0 1982 3903 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 20 0 2541 3903 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 20 0 3135 3904 [data3_10, data3_11]

noncomputable def data5_0 : Block := childBatch 20 0 0 3727 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 32 3727 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 20 0 301 3727 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 20 0 425 3727 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 20 0 511 3727 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 20 0 492 3727 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 20 0 722 3727 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 20 0 644 3727 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 20 0 428 3727 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 20 0 285 3727 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 20 0 80 3728 [data4_10]

noncomputable def data6_0 : Block := childBatch 20 0 0 3801 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 20 0 240 3801 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 20 0 671 3802 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 20 0 1098 3801 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 20 0 1281 3802 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 20 0 1637 3801 [data5_5, data5_6]
noncomputable def data6_6 : Block := childBatch 20 0 2481 3801 [data5_6, data5_7]
noncomputable def data6_7 : Block := childBatch 20 0 2979 3802 [data5_7, data5_8]
noncomputable def data6_8 : Block := childBatch 20 0 2901 3801 [data5_8, data5_9]
noncomputable def data6_9 : Block := childBatch 20 0 3109 3802 [data5_9, data5_10]

noncomputable def data7_0 : Block := childBatch 20 0 0 3760 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 20 0 781 3761 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 20 0 1840 3761 [data6_2, data6_3]
noncomputable def data7_3 : Block := childBatch 20 0 2588 3761 [data6_3, data6_4, data6_5]
noncomputable def data7_4 : Block := childBatch 20 0 129 3761 [data6_5, data6_6]
noncomputable def data7_5 : Block := childBatch 20 0 1196 3761 [data6_6, data6_7]
noncomputable def data7_6 : Block := childBatch 20 0 1693 3761 [data6_7, data6_8]
noncomputable def data7_7 : Block := childBatch 20 0 1936 3761 [data6_8, data6_9]

noncomputable def data8_0 : Block := childBatch 20 0 0 3825 [data7_0]
noncomputable def data8_1 : Block := childBatch 20 0 3825 3825 [data7_0, data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 20 0 972 3825 [data7_2, data7_3]
noncomputable def data8_3 : Block := childBatch 20 0 2017 3825 [data7_3, data7_4, data7_5]
noncomputable def data8_4 : Block := childBatch 20 0 940 3825 [data7_5, data7_6]
noncomputable def data8_5 : Block := childBatch 20 0 1937 3826 [data7_6, data7_7]

noncomputable def data9_0 : Block := childBatch 20 0 0 3887 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 20 0 489 3888 [data8_1, data8_2, data8_3]
noncomputable def data9_2 : Block := childBatch 20 0 640 3888 [data8_3, data8_4, data8_5]

noncomputable def data10_0 : Block := childBatch 20 0 0 3327 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 20 0 138 3328 [data9_1, data9_2]

noncomputable def data11_0 : Block := childBatch 20 0 0 2060 [data10_0]
noncomputable def data11_1 : Block := childBatch 20 0 2060 2061 [data10_0, data10_1]

noncomputable def data12_0 : Block := childBatch 20 0 0 2486 [data11_0, data11_1]

noncomputable def data13_0 : Block := childBatch 20 0 0 1673 [data12_0]

noncomputable def data14_0 : Block := childBatch 20 0 0 1361 [data13_0]

noncomputable def data15_0 : Block := childBatch 20 0 0 511 [data14_0]

noncomputable def data16_0 : Block := childBatch 20 0 0 32 [data15_0]

