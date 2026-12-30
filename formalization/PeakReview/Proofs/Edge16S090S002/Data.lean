module

public import PeakReview.Proofs.Edge16S090.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 624 3949 [Edge16S090.data25_30, Edge16S090.data25_31]
noncomputable def data0_1 : Block := childBatch 16 0 980 3950 [Edge16S090.data25_31, Edge16S090.data25_32]
noncomputable def data0_2 : Block := childBatch 16 0 1408 3949 [Edge16S090.data25_32, Edge16S090.data25_33]
noncomputable def data0_3 : Block := childBatch 16 0 1679 3950 [Edge16S090.data25_33, Edge16S090.data25_34]
noncomputable def data0_4 : Block := childBatch 16 0 2014 3949 [Edge16S090.data25_34, Edge16S090.data25_35]
noncomputable def data0_5 : Block := childBatch 16 0 2240 3950 [Edge16S090.data25_35, Edge16S090.data25_36]
noncomputable def data0_6 : Block := childBatch 16 0 2429 3949 [Edge16S090.data25_36, Edge16S090.data25_37]
noncomputable def data0_7 : Block := childBatch 16 0 2600 3950 [Edge16S090.data25_37, Edge16S090.data25_38]
noncomputable def data0_8 : Block := childBatch 16 0 2537 3949 [Edge16S090.data25_38, Edge16S090.data25_39]
noncomputable def data0_9 : Block := childBatch 16 0 2530 3950 [Edge16S090.data25_39, Edge16S090.data25_40]
noncomputable def data0_10 : Block := childBatch 16 0 2456 3949 [Edge16S090.data25_40, Edge16S090.data25_41]
noncomputable def data0_11 : Block := childBatch 16 0 2405 3950 [Edge16S090.data25_41, Edge16S090.data25_42]
noncomputable def data0_12 : Block := childBatch 16 0 2472 3950 [Edge16S090.data25_42, Edge16S090.data25_43]

noncomputable def data1_0 : Block := childBatch 16 0 0 3836 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 802 3837 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1540 3836 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2424 3837 [data0_3, data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 16 0 251 3836 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 1071 3837 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 1921 3836 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 2457 3837 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 2860 3836 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 3088 3837 [data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 3315 3837 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3720 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1376 3720 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 455 3720 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 2040 3721 [data1_4, data1_5, data1_6]
noncomputable def data2_4 : Block := childBatch 16 0 1201 3720 [data1_6, data1_7]
noncomputable def data2_5 : Block := childBatch 16 0 2463 3720 [data1_7, data1_8, data1_9]
noncomputable def data2_6 : Block := childBatch 16 0 981 3721 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3721 [data2_0, data2_1, data2_2, data2_3]
noncomputable def data3_1 : Block := childBatch 16 0 312 3721 [data2_3, data2_4, data2_5, data2_6]

noncomputable def data4_0 : Block := childBatch 16 0 0 1192 [data3_0, data3_1]

noncomputable def data5_0 : Block := childBatch 16 0 0 273 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 15 [data5_0]

