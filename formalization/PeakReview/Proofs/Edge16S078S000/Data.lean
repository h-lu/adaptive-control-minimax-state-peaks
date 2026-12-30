module

public import PeakReview.Proofs.Edge16S078.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3777 [Edge16S078.data20_0]
noncomputable def data0_1 : Block := childBatch 16 0 3777 3778 [Edge16S078.data20_0, Edge16S078.data20_1]
noncomputable def data0_2 : Block := childBatch 16 0 3569 3777 [Edge16S078.data20_1, Edge16S078.data20_2]
noncomputable def data0_3 : Block := childBatch 16 0 3477 3778 [Edge16S078.data20_2, Edge16S078.data20_3]
noncomputable def data0_4 : Block := childBatch 16 0 3364 3777 [Edge16S078.data20_3, Edge16S078.data20_4]
noncomputable def data0_5 : Block := childBatch 16 0 3382 3778 [Edge16S078.data20_4, Edge16S078.data20_5]
noncomputable def data0_6 : Block := childBatch 16 0 3359 3777 [Edge16S078.data20_5, Edge16S078.data20_6]
noncomputable def data0_7 : Block := childBatch 16 0 3431 3778 [Edge16S078.data20_6, Edge16S078.data20_7]
noncomputable def data0_8 : Block := childBatch 16 0 3455 3777 [Edge16S078.data20_7, Edge16S078.data20_8]
noncomputable def data0_9 : Block := childBatch 16 0 3375 3778 [Edge16S078.data20_8, Edge16S078.data20_9]
noncomputable def data0_10 : Block := childBatch 16 0 3090 3777 [Edge16S078.data20_9, Edge16S078.data20_10]
noncomputable def data0_11 : Block := childBatch 16 0 2714 3778 [Edge16S078.data20_10, Edge16S078.data20_11]
noncomputable def data0_12 : Block := childBatch 16 0 2485 3778 [Edge16S078.data20_11, Edge16S078.data20_12]

noncomputable def data1_0 : Block := childBatch 16 0 0 3719 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1031 3720 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1949 3720 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2673 3720 [data0_3, data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 16 0 340 3720 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 891 3720 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 1302 3720 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 1646 3720 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 1909 3720 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 2234 3720 [data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 2664 3720 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3698 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1298 3699 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 2540 3699 [data1_2, data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 708 3699 [data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 1300 3698 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 1837 3699 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 2269 3699 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 2486 3699 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 2620 3699 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3844 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1386 3844 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2470 3845 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 3209 3844 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 3552 3844 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 3696 3845 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 3648 3844 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 3605 3845 [data2_7, data2_8]

noncomputable def data4_0 : Block := childBatch 16 0 0 3475 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1115 3475 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1852 3475 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2255 3476 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 2687 3475 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2974 3475 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 3131 3476 [data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 3634 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 891 3634 [data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 1458 3635 [data4_4, data4_5, data4_6]

noncomputable def data6_0 : Block := childBatch 16 0 0 3468 [data5_0, data5_1, data5_2]

noncomputable def data7_0 : Block := childBatch 16 0 0 580 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 41 [data7_0]

