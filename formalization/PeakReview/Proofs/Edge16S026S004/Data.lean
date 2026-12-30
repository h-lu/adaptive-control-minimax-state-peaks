module

public import PeakReview.Proofs.Edge16S026.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 177 3730 [Edge16S026.data24_40]
noncomputable def data0_1 : Block := childBatch 16 0 3907 3730 [Edge16S026.data24_40, Edge16S026.data24_41]
noncomputable def data0_2 : Block := childBatch 16 0 2881 3731 [Edge16S026.data24_41, Edge16S026.data24_42]
noncomputable def data0_3 : Block := childBatch 16 0 1849 3730 [Edge16S026.data24_42, Edge16S026.data24_43]
noncomputable def data0_4 : Block := childBatch 16 0 1009 3730 [Edge16S026.data24_43, Edge16S026.data24_44]
noncomputable def data0_5 : Block := childBatch 16 0 274 3731 [Edge16S026.data24_44]
noncomputable def data0_6 : Block := childBatch 16 0 4005 3730 [Edge16S026.data24_44, Edge16S026.data24_45]
noncomputable def data0_7 : Block := childBatch 16 0 3159 3730 [Edge16S026.data24_45, Edge16S026.data24_46]
noncomputable def data0_8 : Block := childBatch 16 0 2173 3731 [Edge16S026.data24_46, Edge16S026.data24_47]
noncomputable def data0_9 : Block := childBatch 16 0 1124 3730 [Edge16S026.data24_47]
noncomputable def data0_10 : Block := childBatch 16 0 4854 3730 [Edge16S026.data24_47, Edge16S026.data24_48]
noncomputable def data0_11 : Block := childBatch 16 0 3698 3731 [Edge16S026.data24_48, Edge16S026.data24_49]

noncomputable def data1_0 : Block := childBatch 16 0 0 3885 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3885 3886 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3393 3886 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2940 3886 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2787 3885 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2718 3886 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2715 3886 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2617 3886 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 2321 3885 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1893 3886 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1400 3886 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 809 3886 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 327 3886 [data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3828 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3828 3829 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3651 3829 [data1_1, data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 452 3828 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 891 3829 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1601 3829 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2071 3828 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2451 3829 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2747 3829 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 3035 3828 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3296 3829 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 3468 3829 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3661 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 629 3661 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1523 3661 [data2_2, data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 623 3661 [data2_4, data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 194 3661 [data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 1593 3661 [data2_7, data2_8, data2_9]
noncomputable def data3_6 : Block := childBatch 16 0 593 3661 [data2_9, data2_10]
noncomputable def data3_7 : Block := childBatch 16 0 1756 3661 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3625 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1519 3626 [data3_1, data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 441 3626 [data3_4, data3_5, data3_6]
noncomputable def data4_3 : Block := childBatch 16 0 378 3626 [data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 3039 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 54 3039 [data4_2, data4_3]

noncomputable def data6_0 : Block := childBatch 16 0 0 2190 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 504 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 248 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 81 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 1 [data9_0]

