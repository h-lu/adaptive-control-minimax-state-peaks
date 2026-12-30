module

public import PeakReview.Proofs.Edge16S078.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2306 3777 [Edge16S078.data20_12, Edge16S078.data20_13]
noncomputable def data0_1 : Block := childBatch 16 0 2155 3778 [Edge16S078.data20_13, Edge16S078.data20_14]
noncomputable def data0_2 : Block := childBatch 16 0 2081 3777 [Edge16S078.data20_14, Edge16S078.data20_15]
noncomputable def data0_3 : Block := childBatch 16 0 2112 3778 [Edge16S078.data20_15, Edge16S078.data20_16]
noncomputable def data0_4 : Block := childBatch 16 0 2095 3777 [Edge16S078.data20_16, Edge16S078.data20_17]
noncomputable def data0_5 : Block := childBatch 16 0 2131 3778 [Edge16S078.data20_17, Edge16S078.data20_18]
noncomputable def data0_6 : Block := childBatch 16 0 2132 3777 [Edge16S078.data20_18, Edge16S078.data20_19]
noncomputable def data0_7 : Block := childBatch 16 0 2035 3778 [Edge16S078.data20_19, Edge16S078.data20_20]
noncomputable def data0_8 : Block := childBatch 16 0 1823 3777 [Edge16S078.data20_20, Edge16S078.data20_21]
noncomputable def data0_9 : Block := childBatch 16 0 1773 3778 [Edge16S078.data20_21, Edge16S078.data20_22]
noncomputable def data0_10 : Block := childBatch 16 0 1688 3777 [Edge16S078.data20_22, Edge16S078.data20_23]
noncomputable def data0_11 : Block := childBatch 16 0 1628 3778 [Edge16S078.data20_23, Edge16S078.data20_24]
noncomputable def data0_12 : Block := childBatch 16 0 1473 3778 [Edge16S078.data20_24, Edge16S078.data20_25]

noncomputable def data1_0 : Block := childBatch 16 0 0 3970 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 760 3971 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1668 3971 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2503 3971 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 3259 3971 [data0_4, data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 523 3970 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 1076 3971 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 1524 3971 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 2107 3971 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 2648 3971 [data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 3185 3971 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3919 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 573 3920 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1114 3919 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1725 3920 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2260 3919 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2670 3920 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2975 3919 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 3281 3920 [data1_7, data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 58 3919 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 161 3920 [data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3780 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 119 3780 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 318 3781 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 367 3780 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 659 3781 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 755 3780 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 758 3780 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 794 3781 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 635 3780 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 440 3781 [data2_9]

noncomputable def data4_0 : Block := childBatch 16 0 0 3966 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 950 3967 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 2025 3966 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2899 3967 [data3_3, data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 743 3966 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 1519 3967 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 2269 3966 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 3092 3967 [data3_8, data3_9]

noncomputable def data5_0 : Block := childBatch 16 0 0 3431 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1247 3431 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 475 3431 [data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 1927 3431 [data4_4, data4_5, data4_6]
noncomputable def data5_4 : Block := childBatch 16 0 1249 3431 [data4_6, data4_7]

noncomputable def data6_0 : Block := childBatch 16 0 0 3642 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 1065 3643 [data5_2, data5_3, data5_4]

noncomputable def data7_0 : Block := childBatch 16 0 0 1600 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 263 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 90 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 27 [data9_0]

