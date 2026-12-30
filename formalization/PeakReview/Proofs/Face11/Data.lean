module

public import PeakReview.Proofs.LaneSweep
import PeakInputs

/-! Candidate integer cells for terminal root 11. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face11
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := contractedRoot 11

noncomputable def data1_0 : Block := childBatch 11 1 0 2 [data0_0]

noncomputable def data2_0 : Block := childBatch 11 1 0 4 [data1_0]

noncomputable def data3_0 : Block := childBatch 11 1 0 8 [data2_0]

noncomputable def data4_0 : Block := childBatch 11 1 0 16 [data3_0]

noncomputable def data5_0 : Block := childBatch 11 1 0 32 [data4_0]

noncomputable def data6_0 : Block := childBatch 11 1 0 50 [data5_0]

noncomputable def data7_0 : Block := childBatch 11 1 0 93 [data6_0]

noncomputable def data8_0 : Block := childBatch 11 1 0 150 [data7_0]

noncomputable def data9_0 : Block := childBatch 11 1 0 241 [data8_0]

noncomputable def data10_0 : Block := childBatch 11 1 0 352 [data9_0]

noncomputable def data11_0 : Block := childBatch 11 1 0 563 [data10_0]

noncomputable def data12_0 : Block := childBatch 11 1 0 832 [data11_0]

noncomputable def data13_0 : Block := childBatch 11 1 0 1207 [data12_0]

noncomputable def data14_0 : Block := childBatch 11 1 0 1570 [data13_0]

noncomputable def data15_0 : Block := childBatch 11 1 0 1675 [data14_0]

noncomputable def data16_0 : Block := childBatch 11 1 0 2053 [data15_0]

noncomputable def data17_0 : Block := childBatch 11 1 0 3069 [data16_0]

noncomputable def data18_0 : Block := childBatch 11 1 0 2180 [data17_0]
noncomputable def data18_1 : Block := childBatch 11 1 2180 2180 [data17_0]

noncomputable def data19_0 : Block := childBatch 11 1 0 2836 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 11 1 21 2837 [data18_1]

noncomputable def data20_0 : Block := childBatch 11 1 0 3181 [data19_0]
noncomputable def data20_1 : Block := childBatch 11 1 3181 3182 [data19_0, data19_1]

noncomputable def data21_0 : Block := childBatch 11 1 0 3130 [data20_0]
noncomputable def data21_1 : Block := childBatch 11 1 3130 3130 [data20_0, data20_1]

noncomputable def data22_0 : Block := childBatch 11 1 0 2670 [data21_0]
noncomputable def data22_1 : Block := childBatch 11 1 2670 2670 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 11 1 0 3568 [data22_0, data22_1]

noncomputable def data24_0 : Block := childBatch 11 1 0 2873 [data23_0]

noncomputable def data25_0 : Block := childBatch 11 1 0 2959 [data24_0]

noncomputable def data26_0 : Block := childBatch 11 1 0 2664 [data25_0]

noncomputable def data27_0 : Block := childBatch 11 1 0 2247 [data26_0]

noncomputable def data28_0 : Block := childBatch 11 1 0 1744 [data27_0]

noncomputable def data29_0 : Block := childBatch 11 1 0 1009 [data28_0]

noncomputable def data30_0 : Block := childBatch 11 1 0 404 [data29_0]

noncomputable def data31_0 : Block := childBatch 11 1 0 137 [data30_0]

noncomputable def data32_0 : Block := childBatch 11 1 0 37 [data31_0]

noncomputable def data33_0 : Block := childBatch 11 1 0 18 [data32_0]

noncomputable def data34_0 : Block := childBatch 11 1 0 7 [data33_0]

