module

public import PeakReview.Proofs.Edge20S014.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 2912 3999 [Edge20S014.data18_26, Edge20S014.data18_27, Edge20S014.data18_28]
noncomputable def data0_1 : Block := childBatch 20 0 439 4000 [Edge20S014.data18_28, Edge20S014.data18_29]
noncomputable def data0_2 : Block := childBatch 20 0 1347 4000 [Edge20S014.data18_29, Edge20S014.data18_30]
noncomputable def data0_3 : Block := childBatch 20 0 2193 4000 [Edge20S014.data18_30, Edge20S014.data18_31]
noncomputable def data0_4 : Block := childBatch 20 0 2833 4000 [Edge20S014.data18_31, Edge20S014.data18_32]
noncomputable def data0_5 : Block := childBatch 20 0 3345 4000 [Edge20S014.data18_32, Edge20S014.data18_33, Edge20S014.data18_34]
noncomputable def data0_6 : Block := childBatch 20 0 370 3999 [Edge20S014.data18_34, Edge20S014.data18_35]
noncomputable def data0_7 : Block := childBatch 20 0 777 4000 [Edge20S014.data18_35, Edge20S014.data18_36]
noncomputable def data0_8 : Block := childBatch 20 0 1217 4000 [Edge20S014.data18_36, Edge20S014.data18_37]
noncomputable def data0_9 : Block := childBatch 20 0 1843 4000 [Edge20S014.data18_37, Edge20S014.data18_38]
noncomputable def data0_10 : Block := childBatch 20 0 2414 4000 [Edge20S014.data18_38, Edge20S014.data18_39]
noncomputable def data0_11 : Block := childBatch 20 0 2957 4000 [Edge20S014.data18_39, Edge20S014.data18_40]

noncomputable def data1_0 : Block := childBatch 20 0 0 3975 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 775 3975 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 1596 3976 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 20 0 2340 3975 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 20 0 3014 3976 [data0_4, data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 20 0 446 3975 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 20 0 960 3975 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 20 0 1546 3976 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 20 0 2269 3975 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 20 0 2983 3976 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 20 0 0 3962 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 375 3962 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 902 3962 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 20 0 1282 3962 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 20 0 1736 3963 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 20 0 2290 3962 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 20 0 2613 3962 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 20 0 2778 3962 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 20 0 3100 3963 [data1_8, data1_9]

noncomputable def data3_0 : Block := childBatch 20 0 0 3898 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 285 3899 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 763 3898 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 20 0 1007 3899 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 20 0 1505 3899 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 20 0 2068 3898 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 20 0 2431 3899 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 20 0 2913 3899 [data2_7, data2_8]

noncomputable def data4_0 : Block := childBatch 20 0 0 3785 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 20 0 89 3785 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 20 0 495 3785 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 20 0 881 3785 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 20 0 1586 3785 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 20 0 2029 3785 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 20 0 2408 3786 [data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 20 0 0 3796 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 547 3797 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 20 0 1207 3797 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 20 0 1854 3796 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 20 0 2502 3797 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 20 0 2992 3797 [data4_5, data4_6]

noncomputable def data6_0 : Block := childBatch 20 0 0 4021 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 20 0 1224 4022 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 20 0 357 4022 [data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 20 0 1610 4022 [data5_4, data5_5]

noncomputable def data7_0 : Block := childBatch 20 0 0 3310 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 20 0 670 3310 [data6_1, data6_2]
noncomputable def data7_2 : Block := childBatch 20 0 1563 3310 [data6_2, data6_3]

noncomputable def data8_0 : Block := childBatch 20 0 0 2293 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 20 0 507 2294 [data7_1, data7_2]

noncomputable def data9_0 : Block := childBatch 20 0 0 1660 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 20 0 0 705 [data9_0]

noncomputable def data11_0 : Block := childBatch 20 0 0 259 [data10_0]

noncomputable def data12_0 : Block := childBatch 20 0 0 95 [data11_0]

