module

public import PeakReview.Proofs.Edge16S072.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 441 4025 [Edge16S072.data20_14, Edge16S072.data20_15]
noncomputable def data0_1 : Block := childBatch 16 0 923 4025 [Edge16S072.data20_15, Edge16S072.data20_16]
noncomputable def data0_2 : Block := childBatch 16 0 1349 4025 [Edge16S072.data20_16, Edge16S072.data20_17]
noncomputable def data0_3 : Block := childBatch 16 0 1831 4026 [Edge16S072.data20_17, Edge16S072.data20_18]
noncomputable def data0_4 : Block := childBatch 16 0 2319 4025 [Edge16S072.data20_18, Edge16S072.data20_19]
noncomputable def data0_5 : Block := childBatch 16 0 2893 4025 [Edge16S072.data20_19, Edge16S072.data20_20, Edge16S072.data20_21]
noncomputable def data0_6 : Block := childBatch 16 0 352 4025 [Edge16S072.data20_21, Edge16S072.data20_22]
noncomputable def data0_7 : Block := childBatch 16 0 1201 4026 [Edge16S072.data20_22, Edge16S072.data20_23]
noncomputable def data0_8 : Block := childBatch 16 0 2080 4025 [Edge16S072.data20_23, Edge16S072.data20_24]
noncomputable def data0_9 : Block := childBatch 16 0 2957 4025 [Edge16S072.data20_24, Edge16S072.data20_25, Edge16S072.data20_26]
noncomputable def data0_10 : Block := childBatch 16 0 247 4025 [Edge16S072.data20_26, Edge16S072.data20_27]
noncomputable def data0_11 : Block := childBatch 16 0 934 4026 [Edge16S072.data20_27, Edge16S072.data20_28]

noncomputable def data1_0 : Block := childBatch 16 0 0 3688 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 265 3689 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 434 3689 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 665 3689 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 973 3689 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1335 3688 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 1693 3689 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2134 3689 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 2516 3689 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 2829 3689 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3203 3689 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3824 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 909 3824 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1564 3824 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2083 3824 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2683 3825 [data1_4, data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 118 3824 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 773 3824 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 1563 3824 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 2306 3825 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3901 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 515 3902 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 773 3902 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 963 3902 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1197 3901 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 1606 3902 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 2200 3902 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 2726 3902 [data2_7, data2_8]

noncomputable def data4_0 : Block := childBatch 16 0 0 4011 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 632 4011 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 954 4012 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1211 4011 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1557 4012 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2072 4011 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 2840 4012 [data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 3600 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1489 3600 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 2609 3601 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 526 3600 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 1274 3601 [data4_5, data4_6]

noncomputable def data6_0 : Block := childBatch 16 0 0 3289 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1628 3290 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 803 3290 [data5_3, data5_4]

noncomputable def data7_0 : Block := childBatch 16 0 0 2059 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 930 2060 [data6_1, data6_2]

noncomputable def data8_0 : Block := childBatch 16 0 0 807 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 49 [data8_0]

