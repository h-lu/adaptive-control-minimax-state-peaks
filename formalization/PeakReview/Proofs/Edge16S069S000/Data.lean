module

public import PeakReview.Proofs.Edge16S069.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 4001 [Edge16S069.data22_0, Edge16S069.data22_1]
noncomputable def data0_1 : Block := childBatch 16 0 930 4002 [Edge16S069.data22_1, Edge16S069.data22_2]
noncomputable def data0_2 : Block := childBatch 16 0 2043 4001 [Edge16S069.data22_2, Edge16S069.data22_3, Edge16S069.data22_4]
noncomputable def data0_3 : Block := childBatch 16 0 419 4002 [Edge16S069.data22_4, Edge16S069.data22_5]
noncomputable def data0_4 : Block := childBatch 16 0 1420 4001 [Edge16S069.data22_5, Edge16S069.data22_6]
noncomputable def data0_5 : Block := childBatch 16 0 2422 4002 [Edge16S069.data22_6, Edge16S069.data22_7, Edge16S069.data22_8]
noncomputable def data0_6 : Block := childBatch 16 0 715 4001 [Edge16S069.data22_8, Edge16S069.data22_9]
noncomputable def data0_7 : Block := childBatch 16 0 1612 4002 [Edge16S069.data22_9, Edge16S069.data22_10]
noncomputable def data0_8 : Block := childBatch 16 0 2136 4001 [Edge16S069.data22_10, Edge16S069.data22_11]
noncomputable def data0_9 : Block := childBatch 16 0 2563 4002 [Edge16S069.data22_11, Edge16S069.data22_12]
noncomputable def data0_10 : Block := childBatch 16 0 2813 4002 [Edge16S069.data22_12, Edge16S069.data22_13]

noncomputable def data1_0 : Block := childBatch 16 0 0 3941 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 652 3941 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1493 3942 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2377 3941 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2747 3942 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 3447 3941 [data0_5, data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 99 3941 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 301 3942 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 264 3941 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 86 3942 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3697 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 726 3697 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1706 3697 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2379 3697 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2821 3697 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 3505 3697 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 3618 3697 [data1_6, data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 77 3697 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 38 3697 [data1_9]

noncomputable def data3_0 : Block := childBatch 16 0 0 3496 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1653 3497 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1557 3497 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 478 3497 [data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 888 3497 [data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 1693 3497 [data2_7, data2_8]

noncomputable def data4_0 : Block := childBatch 16 0 0 3738 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 1048 3739 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 863 3739 [data3_4, data3_5]

noncomputable def data5_0 : Block := childBatch 16 0 0 3304 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 761 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 207 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 59 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 7 [data8_0]

