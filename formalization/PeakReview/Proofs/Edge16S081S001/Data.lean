module

public import PeakReview.Proofs.Edge16S081.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2226 3731 [Edge16S081.data25_13, Edge16S081.data25_14]
noncomputable def data0_1 : Block := childBatch 16 0 1797 3731 [Edge16S081.data25_14, Edge16S081.data25_15]
noncomputable def data0_2 : Block := childBatch 16 0 1478 3731 [Edge16S081.data25_15, Edge16S081.data25_16]
noncomputable def data0_3 : Block := childBatch 16 0 1173 3731 [Edge16S081.data25_16, Edge16S081.data25_17]
noncomputable def data0_4 : Block := childBatch 16 0 1022 3731 [Edge16S081.data25_17, Edge16S081.data25_18]
noncomputable def data0_5 : Block := childBatch 16 0 823 3731 [Edge16S081.data25_18, Edge16S081.data25_19]
noncomputable def data0_6 : Block := childBatch 16 0 411 3732 [Edge16S081.data25_19, Edge16S081.data25_20]
noncomputable def data0_7 : Block := childBatch 16 0 51 3731 [Edge16S081.data25_20]
noncomputable def data0_8 : Block := childBatch 16 0 3782 3731 [Edge16S081.data25_20, Edge16S081.data25_21]
noncomputable def data0_9 : Block := childBatch 16 0 3440 3731 [Edge16S081.data25_21, Edge16S081.data25_22]
noncomputable def data0_10 : Block := childBatch 16 0 2952 3731 [Edge16S081.data25_22, Edge16S081.data25_23]
noncomputable def data0_11 : Block := childBatch 16 0 2563 3731 [Edge16S081.data25_23, Edge16S081.data25_24]
noncomputable def data0_12 : Block := childBatch 16 0 2103 3732 [Edge16S081.data25_24, Edge16S081.data25_25]

noncomputable def data1_0 : Block := childBatch 16 0 0 3800 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 745 3800 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1489 3800 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2055 3801 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2728 3800 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 3235 3800 [data0_5, data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 317 3800 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 898 3801 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 1449 3800 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 2204 3800 [data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 2776 3801 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3735 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1176 3735 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 2246 3736 [data1_2, data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 656 3735 [data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 1602 3735 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 2578 3736 [data1_6, data1_7, data1_8]
noncomputable def data2_6 : Block := childBatch 16 0 692 3735 [data1_8, data1_9]
noncomputable def data2_7 : Block := childBatch 16 0 1789 3736 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3921 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1809 3921 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1581 3921 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 1237 3922 [data2_5, data2_6, data2_7]

noncomputable def data4_0 : Block := childBatch 16 0 0 2873 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 657 2873 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 942 2874 [data3_2, data3_3]

noncomputable def data5_0 : Block := childBatch 16 0 0 2561 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 850 2562 [data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 1731 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 609 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 230 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 6 [data8_0]

