module

public import PeakReview.Proofs.Edge20S017.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 3699 3936 [Edge20S017.data22_22, Edge20S017.data22_23]
noncomputable def data0_1 : Block := childBatch 20 0 3241 3937 [Edge20S017.data22_23, Edge20S017.data22_24]
noncomputable def data0_2 : Block := childBatch 20 0 2796 3937 [Edge20S017.data22_24, Edge20S017.data22_25]
noncomputable def data0_3 : Block := childBatch 20 0 2454 3937 [Edge20S017.data22_25, Edge20S017.data22_26]
noncomputable def data0_4 : Block := childBatch 20 0 2113 3936 [Edge20S017.data22_26, Edge20S017.data22_27]
noncomputable def data0_5 : Block := childBatch 20 0 1805 3937 [Edge20S017.data22_27, Edge20S017.data22_28]
noncomputable def data0_6 : Block := childBatch 20 0 1603 3937 [Edge20S017.data22_28, Edge20S017.data22_29]
noncomputable def data0_7 : Block := childBatch 20 0 1643 3937 [Edge20S017.data22_29, Edge20S017.data22_30]
noncomputable def data0_8 : Block := childBatch 20 0 2261 3936 [Edge20S017.data22_30, Edge20S017.data22_31]
noncomputable def data0_9 : Block := childBatch 20 0 2657 3937 [Edge20S017.data22_31, Edge20S017.data22_32, Edge20S017.data22_33]
noncomputable def data0_10 : Block := childBatch 20 0 52 3937 [Edge20S017.data22_33, Edge20S017.data22_34]
noncomputable def data0_11 : Block := childBatch 20 0 1519 3937 [Edge20S017.data22_34, Edge20S017.data22_35]

noncomputable def data1_0 : Block := childBatch 20 0 0 3723 [data0_0]
noncomputable def data1_1 : Block := childBatch 20 0 3723 3724 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 20 0 3598 3724 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 20 0 3663 3724 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 20 0 3552 3724 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 20 0 3357 3724 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 20 0 3102 3724 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 20 0 2951 3724 [data0_6, data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 20 0 274 3724 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 20 0 764 3724 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 20 0 1307 3724 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 20 0 0 3895 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 96 3896 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 320 3895 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 20 0 893 3896 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 20 0 1545 3896 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 20 0 2105 3895 [data1_5, data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 20 0 441 3896 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 20 0 2061 3896 [data1_8, data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 20 0 0 3989 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 172 3990 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 718 3990 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 20 0 2036 3990 [data2_3, data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 20 0 468 3990 [data2_5, data2_6, data2_7]

noncomputable def data4_0 : Block := childBatch 20 0 0 3164 [data3_0]
noncomputable def data4_1 : Block := childBatch 20 0 3164 3164 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 20 0 2855 3164 [data3_1, data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 20 0 503 3165 [data3_3, data3_4]

noncomputable def data5_0 : Block := childBatch 20 0 0 3303 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 1194 3303 [data4_1, data4_2, data4_3]

noncomputable def data6_0 : Block := childBatch 20 0 0 1599 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 20 0 0 328 [data6_0]

noncomputable def data8_0 : Block := childBatch 20 0 0 87 [data7_0]

noncomputable def data9_0 : Block := childBatch 20 0 0 7 [data8_0]

