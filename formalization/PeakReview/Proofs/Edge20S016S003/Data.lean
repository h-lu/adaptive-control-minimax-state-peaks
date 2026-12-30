module

public import PeakReview.Proofs.Edge20S016.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 2414 3918 [Edge20S016.data19_35, Edge20S016.data19_36]
noncomputable def data0_1 : Block := childBatch 20 0 2963 3919 [Edge20S016.data19_36, Edge20S016.data19_37, Edge20S016.data19_38]
noncomputable def data0_2 : Block := childBatch 20 0 530 3919 [Edge20S016.data19_38, Edge20S016.data19_39]
noncomputable def data0_3 : Block := childBatch 20 0 1365 3919 [Edge20S016.data19_39, Edge20S016.data19_40]
noncomputable def data0_4 : Block := childBatch 20 0 2464 3919 [Edge20S016.data19_40, Edge20S016.data19_41, Edge20S016.data19_42]
noncomputable def data0_5 : Block := childBatch 20 0 942 3919 [Edge20S016.data19_42, Edge20S016.data19_43]
noncomputable def data0_6 : Block := childBatch 20 0 2273 3919 [Edge20S016.data19_43, Edge20S016.data19_44, Edge20S016.data19_45]
noncomputable def data0_7 : Block := childBatch 20 0 950 3919 [Edge20S016.data19_45, Edge20S016.data19_46]
noncomputable def data0_8 : Block := childBatch 20 0 2123 3919 [Edge20S016.data19_46, Edge20S016.data19_47, Edge20S016.data19_48]
noncomputable def data0_9 : Block := childBatch 20 0 396 3919 [Edge20S016.data19_48, Edge20S016.data19_49]
noncomputable def data0_10 : Block := childBatch 20 0 1412 3919 [Edge20S016.data19_49, Edge20S016.data19_50]

noncomputable def data1_0 : Block := childBatch 20 0 0 3744 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 406 3745 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 909 3745 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 20 0 1807 3745 [data0_3, data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 20 0 455 3745 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 20 0 1865 3745 [data0_6, data0_7, data0_8]
noncomputable def data1_6 : Block := childBatch 20 0 500 3745 [data0_8, data0_9]
noncomputable def data1_7 : Block := childBatch 20 0 1698 3745 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 20 0 0 3956 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 433 3957 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 1283 3956 [data1_2, data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 20 0 709 3957 [data1_4, data1_5, data1_6]
noncomputable def data2_4 : Block := childBatch 20 0 866 3957 [data1_6, data1_7]

noncomputable def data3_0 : Block := childBatch 20 0 0 3575 [data2_0]
noncomputable def data3_1 : Block := childBatch 20 0 3575 3575 [data2_0, data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 40 3575 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 20 0 1145 3576 [data2_3, data2_4]

noncomputable def data4_0 : Block := childBatch 20 0 0 3494 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 20 0 729 3495 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 20 0 1284 3495 [data3_2, data3_3]

noncomputable def data5_0 : Block := childBatch 20 0 0 3140 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 601 3141 [data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 20 0 0 2456 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 20 0 0 790 [data6_0]

noncomputable def data8_0 : Block := childBatch 20 0 0 59 [data7_0]

noncomputable def data9_0 : Block := childBatch 20 0 0 1 [data8_0]

