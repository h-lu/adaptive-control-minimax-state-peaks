module

public import PeakReview.Proofs.Edge20S017.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 0 3936 [Edge20S017.data22_0, Edge20S017.data22_1]
noncomputable def data0_1 : Block := childBatch 20 0 539 3937 [Edge20S017.data22_1, Edge20S017.data22_2]
noncomputable def data0_2 : Block := childBatch 20 0 853 3937 [Edge20S017.data22_2, Edge20S017.data22_3]
noncomputable def data0_3 : Block := childBatch 20 0 971 3936 [Edge20S017.data22_3, Edge20S017.data22_4]
noncomputable def data0_4 : Block := childBatch 20 0 840 3937 [Edge20S017.data22_4, Edge20S017.data22_5]
noncomputable def data0_5 : Block := childBatch 20 0 764 3937 [Edge20S017.data22_5, Edge20S017.data22_6]
noncomputable def data0_6 : Block := childBatch 20 0 843 3936 [Edge20S017.data22_6, Edge20S017.data22_7]
noncomputable def data0_7 : Block := childBatch 20 0 1124 3937 [Edge20S017.data22_7, Edge20S017.data22_8]
noncomputable def data0_8 : Block := childBatch 20 0 1112 3937 [Edge20S017.data22_8, Edge20S017.data22_9]
noncomputable def data0_9 : Block := childBatch 20 0 956 3936 [Edge20S017.data22_9, Edge20S017.data22_10]
noncomputable def data0_10 : Block := childBatch 20 0 694 3937 [Edge20S017.data22_10, Edge20S017.data22_11]
noncomputable def data0_11 : Block := childBatch 20 0 264 3937 [Edge20S017.data22_11]

noncomputable def data1_0 : Block := childBatch 20 0 0 3794 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 20 0 980 3795 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 1664 3795 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 20 0 1951 3795 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 20 0 2319 3795 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 20 0 2678 3794 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 20 0 3180 3795 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 20 0 3499 3795 [data0_7, data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 20 0 63 3795 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 20 0 67 3795 [data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 20 0 66 3795 [data0_11]

noncomputable def data2_0 : Block := childBatch 20 0 0 3708 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 2047 3708 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 20 0 574 3708 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 20 0 1567 3708 [data1_4, data1_5, data1_6]
noncomputable def data2_4 : Block := childBatch 20 0 472 3708 [data1_6, data1_7]
noncomputable def data2_5 : Block := childBatch 20 0 1411 3708 [data1_7, data1_8]
noncomputable def data2_6 : Block := childBatch 20 0 2263 3708 [data1_8, data1_9]
noncomputable def data2_7 : Block := childBatch 20 0 3047 3709 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 20 0 0 3980 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 2428 3980 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 20 0 1627 3980 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 20 0 942 3980 [data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 20 0 2003 3981 [data2_6, data2_7]

noncomputable def data4_0 : Block := childBatch 20 0 0 3332 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 20 0 265 3332 [data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 20 0 1666 3332 [data3_3, data3_4]

noncomputable def data5_0 : Block := childBatch 20 0 0 2225 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 20 0 19 2226 [data4_2]

noncomputable def data6_0 : Block := childBatch 20 0 0 1684 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 20 0 0 604 [data6_0]

noncomputable def data8_0 : Block := childBatch 20 0 0 228 [data7_0]

noncomputable def data9_0 : Block := childBatch 20 0 0 118 [data8_0]

noncomputable def data10_0 : Block := childBatch 20 0 0 39 [data9_0]

noncomputable def data11_0 : Block := childBatch 20 0 0 14 [data10_0]

noncomputable def data12_0 : Block := childBatch 20 0 0 10 [data11_0]

noncomputable def data13_0 : Block := childBatch 20 0 0 3 [data12_0]

