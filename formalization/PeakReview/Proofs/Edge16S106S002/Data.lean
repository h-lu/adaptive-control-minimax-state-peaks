module

public import PeakReview.Proofs.Edge16S106.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4217 3829 [Edge16S106.data25_24, Edge16S106.data25_25]
noncomputable def data0_1 : Block := childBatch 16 0 3185 3829 [Edge16S106.data25_25, Edge16S106.data25_26]
noncomputable def data0_2 : Block := childBatch 16 0 2194 3829 [Edge16S106.data25_26, Edge16S106.data25_27]
noncomputable def data0_3 : Block := childBatch 16 0 1053 3830 [Edge16S106.data25_27, Edge16S106.data25_28]
noncomputable def data0_4 : Block := childBatch 16 0 3 3829 [Edge16S106.data25_28]
noncomputable def data0_5 : Block := childBatch 16 0 3832 3829 [Edge16S106.data25_28, Edge16S106.data25_29]
noncomputable def data0_6 : Block := childBatch 16 0 2858 3830 [Edge16S106.data25_29, Edge16S106.data25_30]
noncomputable def data0_7 : Block := childBatch 16 0 1939 3829 [Edge16S106.data25_30, Edge16S106.data25_31]
noncomputable def data0_8 : Block := childBatch 16 0 1067 3829 [Edge16S106.data25_31, Edge16S106.data25_32]
noncomputable def data0_9 : Block := childBatch 16 0 291 3830 [Edge16S106.data25_32]
noncomputable def data0_10 : Block := childBatch 16 0 4121 3829 [Edge16S106.data25_32, Edge16S106.data25_33]
noncomputable def data0_11 : Block := childBatch 16 0 3391 3829 [Edge16S106.data25_33, Edge16S106.data25_34]
noncomputable def data0_12 : Block := childBatch 16 0 2622 3830 [Edge16S106.data25_34, Edge16S106.data25_35]

noncomputable def data1_0 : Block := childBatch 16 0 0 3776 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 82 3777 [data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3859 3777 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3761 3777 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3647 3777 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3379 3777 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3345 3777 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 3197 3777 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3148 3777 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 3194 3777 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 3226 3777 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 3497 3777 [data0_10, data0_11, data0_12]
noncomputable def data1_12 : Block := childBatch 16 0 37 3777 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3808 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 663 3808 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1085 3809 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1503 3808 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1814 3809 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2122 3808 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2513 3809 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2869 3808 [data1_7, data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 141 3809 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 1013 3808 [data1_10, data1_11]
noncomputable def data2_10 : Block := childBatch 16 0 1980 3809 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3716 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1334 3717 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 349 3717 [data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 1738 3717 [data2_4, data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 738 3717 [data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 2074 3717 [data2_7, data2_8, data2_9]
noncomputable def data3_6 : Block := childBatch 16 0 1010 3717 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 3550 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1379 3551 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 1028 3551 [data3_3, data3_4, data3_5]
noncomputable def data4_3 : Block := childBatch 16 0 601 3551 [data3_5, data3_6]

noncomputable def data5_0 : Block := childBatch 16 0 0 3040 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1192 3040 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 1867 3041 [data4_2, data4_3]

noncomputable def data6_0 : Block := childBatch 16 0 0 2510 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1352 2511 [data5_1, data5_2]

noncomputable def data7_0 : Block := childBatch 16 0 0 1965 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 1203 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 395 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 1 [data9_0]

