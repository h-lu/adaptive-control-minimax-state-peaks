module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 5207 1041 [Edge16.data19_0, Edge16.data19_1]

noncomputable def data1_0 : Block := childBatch 16 0 0 1504 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1904 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2200 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2534 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3571 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2616 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2616 2616 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3619 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3619 3620 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3066 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3066 3066 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1618 3066 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3128 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 146 3128 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 156 3129 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 2759 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 253 2760 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 265 2760 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 2997 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 1430 2997 [data10_1, data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 2197 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 2197 2198 [data11_0, data11_1]

noncomputable def data13_0 : Block := childBatch 16 0 0 2097 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 95 2097 [data12_1]

noncomputable def data14_0 : Block := childBatch 16 0 0 2084 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 51 2084 [data13_1]

noncomputable def data15_0 : Block := childBatch 16 0 0 2073 [data14_0, data14_1]
noncomputable def data15_1 : Block := childBatch 16 0 37 2074 [data14_1]

noncomputable def data16_0 : Block := childBatch 16 0 0 2064 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 31 2065 [data15_1]

noncomputable def data17_0 : Block := childBatch 16 0 0 3304 [data16_0, data16_1]

noncomputable def data18_0 : Block := childBatch 16 0 0 2054 [data17_0]

noncomputable def data19_0 : Block := childBatch 16 0 0 298 [data18_0]

noncomputable def data20_0 : Block := childBatch 16 0 0 22 [data19_0]

noncomputable def data21_0 : Block := childBatch 16 0 0 6 [data20_0]

