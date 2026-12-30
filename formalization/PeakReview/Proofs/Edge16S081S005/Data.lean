module

public import PeakReview.Proofs.Edge16S081.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3361 3731 [Edge16S081.data25_55, Edge16S081.data25_56]
noncomputable def data0_1 : Block := childBatch 16 0 1932 3731 [Edge16S081.data25_56, Edge16S081.data25_57]
noncomputable def data0_2 : Block := childBatch 16 0 392 3731 [Edge16S081.data25_57]
noncomputable def data0_3 : Block := childBatch 16 0 4123 3731 [Edge16S081.data25_57, Edge16S081.data25_58]
noncomputable def data0_4 : Block := childBatch 16 0 2590 3731 [Edge16S081.data25_58, Edge16S081.data25_59]
noncomputable def data0_5 : Block := childBatch 16 0 1212 3731 [Edge16S081.data25_59]
noncomputable def data0_6 : Block := childBatch 16 0 4943 3732 [Edge16S081.data25_59, Edge16S081.data25_60]
noncomputable def data0_7 : Block := childBatch 16 0 3387 3731 [Edge16S081.data25_60, Edge16S081.data25_61]
noncomputable def data0_8 : Block := childBatch 16 0 1824 3731 [Edge16S081.data25_61, Edge16S081.data25_62]
noncomputable def data0_9 : Block := childBatch 16 0 211 3731 [Edge16S081.data25_62]
noncomputable def data0_10 : Block := childBatch 16 0 3942 3731 [Edge16S081.data25_62, Edge16S081.data25_63]
noncomputable def data0_11 : Block := childBatch 16 0 2391 3731 [Edge16S081.data25_63, Edge16S081.data25_64]
noncomputable def data0_12 : Block := childBatch 16 0 926 3732 [Edge16S081.data25_64]

noncomputable def data1_0 : Block := childBatch 16 0 0 3865 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3865 3865 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3492 3865 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3173 3865 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2792 3866 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2458 3865 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2114 3865 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1821 3865 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1806 3865 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1677 3866 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1479 3865 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 1244 3865 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 844 3865 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 493 3866 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3852 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 246 3853 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 407 3853 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 368 3853 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 346 3853 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 399 3853 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 444 3853 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 348 3852 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 299 3853 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 406 3853 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 291 3853 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 69 3853 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 34 3853 [data1_12, data1_13]
noncomputable def data2_13 : Block := childBatch 16 0 74 3853 [data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3662 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1142 3662 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2221 3662 [data2_2, data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 607 3662 [data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 1560 3662 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 2544 3662 [data2_6, data2_7, data2_8]
noncomputable def data3_6 : Block := childBatch 16 0 423 3662 [data2_8, data2_9]
noncomputable def data3_7 : Block := childBatch 16 0 1566 3662 [data2_9, data2_10]
noncomputable def data3_8 : Block := childBatch 16 0 2557 3662 [data2_10, data2_11, data2_12]
noncomputable def data3_9 : Block := childBatch 16 0 1159 3662 [data2_12, data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3493 [data3_0, data3_1, data3_2, data3_3]
noncomputable def data4_1 : Block := childBatch 16 0 111 3493 [data3_3, data3_4, data3_5, data3_6]
noncomputable def data4_2 : Block := childBatch 16 0 467 3493 [data3_6, data3_7, data3_8, data3_9]

noncomputable def data5_0 : Block := childBatch 16 0 0 3004 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 1061 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 437 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 241 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 91 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 56 [data9_0]

