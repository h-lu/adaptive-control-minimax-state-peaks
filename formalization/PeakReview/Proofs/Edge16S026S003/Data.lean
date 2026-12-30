module

public import PeakReview.Proofs.Edge16S026.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1125 3730 [Edge16S026.data24_30, Edge16S026.data24_31]
noncomputable def data0_1 : Block := childBatch 16 0 133 3730 [Edge16S026.data24_31]
noncomputable def data0_2 : Block := childBatch 16 0 3863 3731 [Edge16S026.data24_31, Edge16S026.data24_32]
noncomputable def data0_3 : Block := childBatch 16 0 3133 3730 [Edge16S026.data24_32, Edge16S026.data24_33]
noncomputable def data0_4 : Block := childBatch 16 0 2422 3731 [Edge16S026.data24_33, Edge16S026.data24_34]
noncomputable def data0_5 : Block := childBatch 16 0 1572 3730 [Edge16S026.data24_34, Edge16S026.data24_35]
noncomputable def data0_6 : Block := childBatch 16 0 593 3730 [Edge16S026.data24_35]
noncomputable def data0_7 : Block := childBatch 16 0 4323 3731 [Edge16S026.data24_35, Edge16S026.data24_36]
noncomputable def data0_8 : Block := childBatch 16 0 3556 3730 [Edge16S026.data24_36, Edge16S026.data24_37]
noncomputable def data0_9 : Block := childBatch 16 0 2827 3731 [Edge16S026.data24_37, Edge16S026.data24_38]
noncomputable def data0_10 : Block := childBatch 16 0 1893 3730 [Edge16S026.data24_38, Edge16S026.data24_39]
noncomputable def data0_11 : Block := childBatch 16 0 1048 3731 [Edge16S026.data24_39, Edge16S026.data24_40]

noncomputable def data1_0 : Block := childBatch 16 0 0 3754 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3754 3755 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3370 3754 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3158 3755 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2888 3754 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2631 3755 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2402 3754 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2002 3755 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1678 3754 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1451 3755 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1199 3754 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 864 3755 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 478 3755 [data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 4015 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 625 4015 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1311 4015 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2078 4016 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2923 4015 [data1_4, data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 464 4015 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 1108 4015 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 1668 4016 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 2195 4015 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 2744 4015 [data1_10, data1_11]
noncomputable def data2_10 : Block := childBatch 16 0 3310 4016 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3689 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1128 3689 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2223 3689 [data2_2, data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 941 3690 [data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 2233 3689 [data2_5, data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 685 3689 [data2_7, data2_8]
noncomputable def data3_6 : Block := childBatch 16 0 1589 3689 [data2_8, data2_9]
noncomputable def data3_7 : Block := childBatch 16 0 2298 3690 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 3822 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1700 3822 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 1647 3822 [data3_3, data3_4, data3_5, data3_6]
noncomputable def data4_3 : Block := childBatch 16 0 205 3823 [data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 2587 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1304 2588 [data4_1, data4_2, data4_3]

noncomputable def data6_0 : Block := childBatch 16 0 0 1157 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 164 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 5 [data7_0]

