module

public import PeakReview.Proofs.Edge16S081.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 586 3731 [Edge16S081.data25_46]
noncomputable def data0_1 : Block := childBatch 16 0 4317 3731 [Edge16S081.data25_46, Edge16S081.data25_47]
noncomputable def data0_2 : Block := childBatch 16 0 3143 3731 [Edge16S081.data25_47, Edge16S081.data25_48]
noncomputable def data0_3 : Block := childBatch 16 0 1906 3731 [Edge16S081.data25_48, Edge16S081.data25_49]
noncomputable def data0_4 : Block := childBatch 16 0 641 3731 [Edge16S081.data25_49]
noncomputable def data0_5 : Block := childBatch 16 0 4372 3731 [Edge16S081.data25_49, Edge16S081.data25_50]
noncomputable def data0_6 : Block := childBatch 16 0 3110 3732 [Edge16S081.data25_50, Edge16S081.data25_51]
noncomputable def data0_7 : Block := childBatch 16 0 1774 3731 [Edge16S081.data25_51, Edge16S081.data25_52]
noncomputable def data0_8 : Block := childBatch 16 0 328 3731 [Edge16S081.data25_52]
noncomputable def data0_9 : Block := childBatch 16 0 4059 3731 [Edge16S081.data25_52, Edge16S081.data25_53]
noncomputable def data0_10 : Block := childBatch 16 0 2709 3731 [Edge16S081.data25_53, Edge16S081.data25_54]
noncomputable def data0_11 : Block := childBatch 16 0 1103 3731 [Edge16S081.data25_54]
noncomputable def data0_12 : Block := childBatch 16 0 4834 3732 [Edge16S081.data25_54, Edge16S081.data25_55]

noncomputable def data1_0 : Block := childBatch 16 0 0 3767 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 94 3767 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 168 3767 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 56 3767 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 32 3767 [data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3799 3767 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3555 3767 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 3260 3767 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3051 3767 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 2604 3767 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 2311 3767 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 1772 3767 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 1091 3767 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 564 3767 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3781 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 452 3781 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1023 3781 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1379 3782 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1817 3781 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1940 3781 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2147 3782 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2392 3781 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2725 3781 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2894 3782 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3099 3781 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 3171 3781 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 3285 3782 [data1_12, data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3756 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1414 3757 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 967 3756 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 97 3757 [data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 1569 3756 [data2_6, data2_7, data2_8]
noncomputable def data3_5 : Block := childBatch 16 0 604 3757 [data2_8, data2_9]
noncomputable def data3_6 : Block := childBatch 16 0 1787 3756 [data2_9, data2_10, data2_11]
noncomputable def data3_7 : Block := childBatch 16 0 1004 3757 [data2_11, data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 2759 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 506 2759 [data3_2, data3_3, data3_4, data3_5]
noncomputable def data4_2 : Block := childBatch 16 0 557 2759 [data3_5, data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 1673 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 317 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 135 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 28 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 15 [data8_0]

