module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S058
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3501 1042 [Edge16.data19_9]

noncomputable def data1_0 : Block := childBatch 16 0 0 1406 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1639 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 1952 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2187 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2842 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2124 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2124 2125 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3102 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3102 3102 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 2871 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 2871 2872 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1402 2872 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3316 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 0 3316 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 5 3316 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3308 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 163 3309 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 126 3309 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 2841 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 166 2841 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 176 2842 [data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 3929 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 1128 3929 [data11_1, data11_2]

noncomputable def data13_0 : Block := childBatch 16 0 0 3026 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3026 3027 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 1507 3027 [data12_1]

noncomputable def data14_0 : Block := childBatch 16 0 0 3541 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 48 3541 [data13_1, data13_2]
noncomputable def data14_2 : Block := childBatch 16 0 62 3541 [data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 3937 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3937 3937 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3922 3937 [data14_1, data14_2]

noncomputable def data16_0 : Block := childBatch 16 0 0 3093 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3093 3094 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2218 3093 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 1080 3094 [data15_2]

noncomputable def data17_0 : Block := childBatch 16 0 0 3924 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 1055 3925 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 2058 3925 [data16_2, data16_3]

noncomputable def data18_0 : Block := childBatch 16 0 0 3582 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 26 3582 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 90 3582 [data17_2]

noncomputable def data19_0 : Block := childBatch 16 0 0 2719 [data18_0]
noncomputable def data19_1 : Block := childBatch 16 0 2719 2719 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 16 0 2712 2720 [data18_1, data18_2]

noncomputable def data20_0 : Block := childBatch 16 0 0 2599 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 680 2600 [data19_1, data19_2]

noncomputable def data21_0 : Block := childBatch 16 0 0 2253 [data20_0, data20_1]

noncomputable def data22_0 : Block := childBatch 16 0 0 724 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 161 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 28 [data23_0]

