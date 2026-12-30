module

public import PeakReview.Proofs.Edge16S081.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4658 3731 [Edge16S081.data25_64, Edge16S081.data25_65]
noncomputable def data0_1 : Block := childBatch 16 0 3177 3731 [Edge16S081.data25_65, Edge16S081.data25_66]
noncomputable def data0_2 : Block := childBatch 16 0 1698 3731 [Edge16S081.data25_66, Edge16S081.data25_67]
noncomputable def data0_3 : Block := childBatch 16 0 224 3731 [Edge16S081.data25_67]
noncomputable def data0_4 : Block := childBatch 16 0 3955 3732 [Edge16S081.data25_67, Edge16S081.data25_68]
noncomputable def data0_5 : Block := childBatch 16 0 2492 3731 [Edge16S081.data25_68, Edge16S081.data25_69]
noncomputable def data0_6 : Block := childBatch 16 0 969 3731 [Edge16S081.data25_69]
noncomputable def data0_7 : Block := childBatch 16 0 4700 3731 [Edge16S081.data25_69, Edge16S081.data25_70]
noncomputable def data0_8 : Block := childBatch 16 0 3217 3732 [Edge16S081.data25_70, Edge16S081.data25_71]
noncomputable def data0_9 : Block := childBatch 16 0 1660 3731 [Edge16S081.data25_71]
noncomputable def data0_10 : Block := childBatch 16 0 5391 3731 [Edge16S081.data25_71, Edge16S081.data25_72]
noncomputable def data0_11 : Block := childBatch 16 0 3724 3731 [Edge16S081.data25_72, Edge16S081.data25_73]
noncomputable def data0_12 : Block := childBatch 16 0 1991 3732 [Edge16S081.data25_73]

noncomputable def data1_0 : Block := childBatch 16 0 0 4031 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 4031 4031 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3695 4031 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3339 4031 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2916 4031 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2632 4031 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2285 4031 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1893 4031 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1669 4031 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1375 4031 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1048 4031 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 901 4031 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 638 4031 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 464 4031 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 4023 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 4023 4024 [data1_0, data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 86 4023 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 216 4024 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 390 4024 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 472 4023 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 416 4024 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 404 4024 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 448 4023 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 560 4024 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 390 4024 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 417 4023 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 287 4024 [data1_12, data1_13]
noncomputable def data2_13 : Block := childBatch 16 0 273 4024 [data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3738 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 844 3738 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1816 3739 [data2_2, data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 130 3738 [data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 1256 3739 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 2453 3738 [data2_6, data2_7, data2_8]
noncomputable def data3_6 : Block := childBatch 16 0 1039 3738 [data2_8, data2_9]
noncomputable def data3_7 : Block := childBatch 16 0 2301 3739 [data2_9, data2_10, data2_11]
noncomputable def data3_8 : Block := childBatch 16 0 613 3738 [data2_11, data2_12]
noncomputable def data3_9 : Block := childBatch 16 0 1518 3739 [data2_12, data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3276 [data3_0, data3_1, data3_2, data3_3]
noncomputable def data4_1 : Block := childBatch 16 0 402 3277 [data3_3, data3_4, data3_5, data3_6]
noncomputable def data4_2 : Block := childBatch 16 0 977 3277 [data3_6, data3_7, data3_8, data3_9]

noncomputable def data5_0 : Block := childBatch 16 0 0 3091 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 1028 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 255 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 117 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 40 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 5 [data9_0]

