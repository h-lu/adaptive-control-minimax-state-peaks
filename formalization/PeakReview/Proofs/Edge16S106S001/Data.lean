module

public import PeakReview.Proofs.Edge16S106.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2971 3829 [Edge16S106.data25_13, Edge16S106.data25_14]
noncomputable def data0_1 : Block := childBatch 16 0 2857 3829 [Edge16S106.data25_14, Edge16S106.data25_15]
noncomputable def data0_2 : Block := childBatch 16 0 2625 3829 [Edge16S106.data25_15, Edge16S106.data25_16]
noncomputable def data0_3 : Block := childBatch 16 0 2428 3830 [Edge16S106.data25_16, Edge16S106.data25_17]
noncomputable def data0_4 : Block := childBatch 16 0 1967 3829 [Edge16S106.data25_17, Edge16S106.data25_18]
noncomputable def data0_5 : Block := childBatch 16 0 1381 3829 [Edge16S106.data25_18, Edge16S106.data25_19]
noncomputable def data0_6 : Block := childBatch 16 0 767 3830 [Edge16S106.data25_19, Edge16S106.data25_20]
noncomputable def data0_7 : Block := childBatch 16 0 29 3829 [Edge16S106.data25_20]
noncomputable def data0_8 : Block := childBatch 16 0 3858 3829 [Edge16S106.data25_20, Edge16S106.data25_21]
noncomputable def data0_9 : Block := childBatch 16 0 3002 3830 [Edge16S106.data25_21, Edge16S106.data25_22]
noncomputable def data0_10 : Block := childBatch 16 0 2134 3829 [Edge16S106.data25_22, Edge16S106.data25_23]
noncomputable def data0_11 : Block := childBatch 16 0 1321 3829 [Edge16S106.data25_23, Edge16S106.data25_24]
noncomputable def data0_12 : Block := childBatch 16 0 387 3830 [Edge16S106.data25_24]

noncomputable def data1_0 : Block := childBatch 16 0 0 3747 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 693 3748 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1253 3748 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1829 3747 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2488 3748 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 3067 3748 [data0_5, data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 205 3747 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 301 3748 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 295 3748 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 211 3747 [data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 185 3748 [data0_11, data0_12]
noncomputable def data1_11 : Block := childBatch 16 0 87 3748 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3684 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1363 3685 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 319 3684 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 1545 3685 [data1_4, data1_5, data1_6]
noncomputable def data2_4 : Block := childBatch 16 0 88 3684 [data1_6, data1_7]
noncomputable def data2_5 : Block := childBatch 16 0 859 3685 [data1_7, data1_8]
noncomputable def data2_6 : Block := childBatch 16 0 1562 3684 [data1_8, data1_9]
noncomputable def data2_7 : Block := childBatch 16 0 2246 3685 [data1_9, data1_10]
noncomputable def data2_8 : Block := childBatch 16 0 2918 3685 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3514 [data2_0, data2_1, data2_2]
noncomputable def data3_1 : Block := childBatch 16 0 464 3515 [data2_2, data2_3, data2_4]
noncomputable def data3_2 : Block := childBatch 16 0 549 3514 [data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 1925 3515 [data2_5, data2_6, data2_7]
noncomputable def data3_4 : Block := childBatch 16 0 1166 3515 [data2_7, data2_8]

noncomputable def data4_0 : Block := childBatch 16 0 0 2789 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1333 2789 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 785 2789 [data3_3, data3_4]

noncomputable def data5_0 : Block := childBatch 16 0 0 2113 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 663 2113 [data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 1976 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 646 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 557 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 325 [data8_0]

