module

public import PeakReview.Proofs.LaneSweep
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := contractedRoot 20

noncomputable def data1_0 : Block := childBatch 20 0 0 2 [data0_0]

noncomputable def data2_0 : Block := childBatch 20 0 0 4 [data1_0]

noncomputable def data3_0 : Block := childBatch 20 0 0 8 [data2_0]

noncomputable def data4_0 : Block := childBatch 20 0 0 16 [data3_0]

noncomputable def data5_0 : Block := childBatch 20 0 0 32 [data4_0]

noncomputable def data6_0 : Block := childBatch 20 0 0 57 [data5_0]

noncomputable def data7_0 : Block := childBatch 20 0 0 111 [data6_0]

noncomputable def data8_0 : Block := childBatch 20 0 0 186 [data7_0]

noncomputable def data9_0 : Block := childBatch 20 0 0 335 [data8_0]

noncomputable def data10_0 : Block := childBatch 20 0 0 620 [data9_0]

noncomputable def data11_0 : Block := childBatch 20 0 0 1153 [data10_0]

noncomputable def data12_0 : Block := childBatch 20 0 0 2012 [data11_0]

noncomputable def data13_0 : Block := childBatch 20 0 0 3740 [data12_0]

noncomputable def data14_0 : Block := childBatch 20 0 0 3367 [data13_0]
noncomputable def data14_1 : Block := childBatch 20 0 3367 3368 [data13_0]

noncomputable def data15_0 : Block := childBatch 20 0 0 3279 [data14_0]
noncomputable def data15_1 : Block := childBatch 20 0 3279 3279 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 20 0 1415 3279 [data14_1]

noncomputable def data16_0 : Block := childBatch 20 0 0 3623 [data15_0]
noncomputable def data16_1 : Block := childBatch 20 0 3623 3623 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 20 0 1907 3623 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 20 0 807 3624 [data15_2]

noncomputable def data17_0 : Block := childBatch 20 0 0 3991 [data16_0]
noncomputable def data17_1 : Block := childBatch 20 0 3991 3991 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 20 0 1793 3991 [data16_1]
noncomputable def data17_3 : Block := childBatch 20 0 5784 3991 [data16_1, data16_2]
noncomputable def data17_4 : Block := childBatch 20 0 3393 3991 [data16_2, data16_3]
noncomputable def data17_5 : Block := childBatch 20 0 1720 3992 [data16_3]

noncomputable def data18_0 : Block := childBatch 20 0 0 3779 [data17_0]
noncomputable def data18_1 : Block := childBatch 20 0 3779 3779 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 20 0 509 3779 [data17_1]
noncomputable def data18_3 : Block := childBatch 20 0 4288 3779 [data17_1, data17_2]
noncomputable def data18_4 : Block := childBatch 20 0 997 3779 [data17_2]
noncomputable def data18_5 : Block := childBatch 20 0 4776 3779 [data17_2, data17_3]
noncomputable def data18_6 : Block := childBatch 20 0 1578 3779 [data17_3]
noncomputable def data18_7 : Block := childBatch 20 0 5357 3779 [data17_3, data17_4]
noncomputable def data18_8 : Block := childBatch 20 0 2201 3779 [data17_4]
noncomputable def data18_9 : Block := childBatch 20 0 5980 3779 [data17_4, data17_5]
noncomputable def data18_10 : Block := childBatch 20 0 2901 3779 [data17_5]

noncomputable def data19_0 : Block := childBatch 20 0 0 3852 [data18_0]
noncomputable def data19_1 : Block := childBatch 20 0 3852 3853 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 20 0 1374 3852 [data18_1]
noncomputable def data19_3 : Block := childBatch 20 0 5226 3853 [data18_1, data18_2]
noncomputable def data19_4 : Block := childBatch 20 0 2772 3853 [data18_2, data18_3]
noncomputable def data19_5 : Block := childBatch 20 0 370 3852 [data18_3]
noncomputable def data19_6 : Block := childBatch 20 0 4222 3853 [data18_3, data18_4]
noncomputable def data19_7 : Block := childBatch 20 0 1809 3852 [data18_4]
noncomputable def data19_8 : Block := childBatch 20 0 5661 3853 [data18_4, data18_5]
noncomputable def data19_9 : Block := childBatch 20 0 3124 3853 [data18_5, data18_6]
noncomputable def data19_10 : Block := childBatch 20 0 663 3852 [data18_6]
noncomputable def data19_11 : Block := childBatch 20 0 4515 3853 [data18_6, data18_7]
noncomputable def data19_12 : Block := childBatch 20 0 2001 3852 [data18_7]
noncomputable def data19_13 : Block := childBatch 20 0 5853 3853 [data18_7, data18_8]
noncomputable def data19_14 : Block := childBatch 20 0 3422 3853 [data18_8, data18_9]
noncomputable def data19_15 : Block := childBatch 20 0 971 3852 [data18_9]
noncomputable def data19_16 : Block := childBatch 20 0 4823 3853 [data18_9, data18_10]
noncomputable def data19_17 : Block := childBatch 20 0 2397 3853 [data18_10]

