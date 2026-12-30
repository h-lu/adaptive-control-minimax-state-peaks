module

public import PeakReview.Proofs.Edge16S102.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 868 3948 [Edge16S102.data25_38, Edge16S102.data25_39]
noncomputable def data0_1 : Block := childBatch 16 0 45 3948 [Edge16S102.data25_39]
noncomputable def data0_2 : Block := childBatch 16 0 3993 3948 [Edge16S102.data25_39, Edge16S102.data25_40]
noncomputable def data0_3 : Block := childBatch 16 0 3422 3948 [Edge16S102.data25_40, Edge16S102.data25_41]
noncomputable def data0_4 : Block := childBatch 16 0 2447 3948 [Edge16S102.data25_41, Edge16S102.data25_42]
noncomputable def data0_5 : Block := childBatch 16 0 1624 3948 [Edge16S102.data25_42, Edge16S102.data25_43]
noncomputable def data0_6 : Block := childBatch 16 0 848 3949 [Edge16S102.data25_43, Edge16S102.data25_44]
noncomputable def data0_7 : Block := childBatch 16 0 115 3948 [Edge16S102.data25_44]
noncomputable def data0_8 : Block := childBatch 16 0 4063 3948 [Edge16S102.data25_44, Edge16S102.data25_45]
noncomputable def data0_9 : Block := childBatch 16 0 3067 3948 [Edge16S102.data25_45, Edge16S102.data25_46]
noncomputable def data0_10 : Block := childBatch 16 0 2163 3948 [Edge16S102.data25_46, Edge16S102.data25_47]
noncomputable def data0_11 : Block := childBatch 16 0 1268 3948 [Edge16S102.data25_47, Edge16S102.data25_48]
noncomputable def data0_12 : Block := childBatch 16 0 393 3949 [Edge16S102.data25_48]

noncomputable def data1_0 : Block := childBatch 16 0 0 3832 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3832 3832 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3228 3832 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2730 3832 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2047 3833 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 1431 3832 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 831 3832 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 251 3832 [data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 4083 3832 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 3571 3833 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 2930 3832 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 2252 3832 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 1788 3832 [data0_10, data0_11]
noncomputable def data1_13 : Block := childBatch 16 0 1279 3832 [data0_11, data0_12]
noncomputable def data1_14 : Block := childBatch 16 0 687 3833 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3761 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 507 3761 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 878 3761 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1668 3762 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2539 3761 [data1_4, data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 274 3761 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 901 3761 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 1586 3762 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 2305 3761 [data1_9, data1_10, data1_11]
noncomputable def data2_9 : Block := childBatch 16 0 323 3761 [data1_11, data1_12]
noncomputable def data2_10 : Block := childBatch 16 0 1244 3761 [data1_12, data1_13]
noncomputable def data2_11 : Block := childBatch 16 0 1969 3762 [data1_13, data1_14]

noncomputable def data3_0 : Block := childBatch 16 0 0 3829 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1594 3830 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 980 3830 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 511 3830 [data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 2181 3830 [data2_6, data2_7, data2_8]
noncomputable def data3_5 : Block := childBatch 16 0 1518 3830 [data2_8, data2_9, data2_10]
noncomputable def data3_6 : Block := childBatch 16 0 698 3830 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3171 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1408 3171 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 992 3171 [data3_3, data3_4, data3_5]
noncomputable def data4_3 : Block := childBatch 16 0 681 3172 [data3_5, data3_6]

noncomputable def data5_0 : Block := childBatch 16 0 0 2278 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 47 2279 [data4_2, data4_3]

noncomputable def data6_0 : Block := childBatch 16 0 0 2010 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 669 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 16 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 1 [data8_0]

