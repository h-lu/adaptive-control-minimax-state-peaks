module

public import PeakReview.Proofs.Edge16S026.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2513 3730 [Edge16S026.data24_49, Edge16S026.data24_50]
noncomputable def data0_1 : Block := childBatch 16 0 1442 3730 [Edge16S026.data24_50, Edge16S026.data24_51]
noncomputable def data0_2 : Block := childBatch 16 0 403 3731 [Edge16S026.data24_51]
noncomputable def data0_3 : Block := childBatch 16 0 4134 3730 [Edge16S026.data24_51, Edge16S026.data24_52]
noncomputable def data0_4 : Block := childBatch 16 0 3256 3731 [Edge16S026.data24_52, Edge16S026.data24_53]
noncomputable def data0_5 : Block := childBatch 16 0 2242 3730 [Edge16S026.data24_53, Edge16S026.data24_54]
noncomputable def data0_6 : Block := childBatch 16 0 1294 3730 [Edge16S026.data24_54, Edge16S026.data24_55]
noncomputable def data0_7 : Block := childBatch 16 0 381 3731 [Edge16S026.data24_55]
noncomputable def data0_8 : Block := childBatch 16 0 4112 3730 [Edge16S026.data24_55, Edge16S026.data24_56]
noncomputable def data0_9 : Block := childBatch 16 0 3066 3731 [Edge16S026.data24_56, Edge16S026.data24_57]
noncomputable def data0_10 : Block := childBatch 16 0 1955 3730 [Edge16S026.data24_57, Edge16S026.data24_58]
noncomputable def data0_11 : Block := childBatch 16 0 1013 3731 [Edge16S026.data24_58]

noncomputable def data1_0 : Block := childBatch 16 0 0 3963 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3963 3964 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3848 3964 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3836 3963 [data0_2, data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 93 3964 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 199 3964 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 152 3963 [data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 4115 3964 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3963 3964 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 3890 3963 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 3712 3964 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 3736 3964 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3863 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 399 3863 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 793 3863 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1380 3863 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1928 3863 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2281 3863 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2651 3863 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2902 3863 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2995 3863 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 3262 3863 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3594 3864 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3521 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1075 3521 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 550 3521 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 18 3521 [data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 1407 3521 [data2_6, data2_7, data2_8]
noncomputable def data3_5 : Block := childBatch 16 0 262 3521 [data2_8, data2_9]
noncomputable def data3_6 : Block := childBatch 16 0 1674 3522 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 3244 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 761 3244 [data3_2, data3_3, data3_4, data3_5]
noncomputable def data4_2 : Block := childBatch 16 0 155 3244 [data3_5, data3_6]

noncomputable def data5_0 : Block := childBatch 16 0 0 2109 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 845 2109 [data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 828 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 167 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 101 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 26 [data8_0]

