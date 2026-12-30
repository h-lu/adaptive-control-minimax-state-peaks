module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3124 1041 [Edge16.data19_0]

noncomputable def data1_0 : Block := childBatch 16 0 0 1485 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2013 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2469 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2860 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3701 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2692 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2692 2693 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3839 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 67 3839 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3376 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3376 3376 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1774 3376 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3714 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 285 3715 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 280 3715 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3467 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 489 3468 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 394 3468 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3010 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 529 3010 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 343 3011 [data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 3694 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 1351 3695 [data11_1, data11_2]

noncomputable def data13_0 : Block := childBatch 16 0 0 3190 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3190 3190 [data12_0, data12_1]

noncomputable def data14_0 : Block := childBatch 16 0 0 3407 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 193 3407 [data13_1]

noncomputable def data15_0 : Block := childBatch 16 0 0 3608 [data14_0, data14_1]
noncomputable def data15_1 : Block := childBatch 16 0 229 3609 [data14_1]

noncomputable def data16_0 : Block := childBatch 16 0 0 3849 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 243 3849 [data15_1]

noncomputable def data17_0 : Block := childBatch 16 0 0 3820 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 435 3820 [data16_1]

noncomputable def data18_0 : Block := childBatch 16 0 0 3212 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 460 3212 [data17_1]

noncomputable def data19_0 : Block := childBatch 16 0 0 2585 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 481 2585 [data18_1]

noncomputable def data20_0 : Block := childBatch 16 0 0 2707 [data19_0, data19_1]

noncomputable def data21_0 : Block := childBatch 16 0 0 1257 [data20_0]

noncomputable def data22_0 : Block := childBatch 16 0 0 107 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 29 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 7 [data23_0]

