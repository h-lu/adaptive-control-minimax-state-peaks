module

public import PeakReview.Proofs.Edge16S029.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1455 3951 [Edge16S029.data24_13, Edge16S029.data24_14]
noncomputable def data0_1 : Block := childBatch 16 0 1024 3951 [Edge16S029.data24_14, Edge16S029.data24_15]
noncomputable def data0_2 : Block := childBatch 16 0 499 3951 [Edge16S029.data24_15]
noncomputable def data0_3 : Block := childBatch 16 0 4450 3952 [Edge16S029.data24_15, Edge16S029.data24_16]
noncomputable def data0_4 : Block := childBatch 16 0 3735 3951 [Edge16S029.data24_16, Edge16S029.data24_17]
noncomputable def data0_5 : Block := childBatch 16 0 2796 3951 [Edge16S029.data24_17, Edge16S029.data24_18]
noncomputable def data0_6 : Block := childBatch 16 0 1755 3952 [Edge16S029.data24_18, Edge16S029.data24_19]
noncomputable def data0_7 : Block := childBatch 16 0 686 3951 [Edge16S029.data24_19]
noncomputable def data0_8 : Block := childBatch 16 0 4637 3951 [Edge16S029.data24_19, Edge16S029.data24_20]
noncomputable def data0_9 : Block := childBatch 16 0 3655 3952 [Edge16S029.data24_20, Edge16S029.data24_21]
noncomputable def data0_10 : Block := childBatch 16 0 2846 3951 [Edge16S029.data24_21, Edge16S029.data24_22]
noncomputable def data0_11 : Block := childBatch 16 0 1950 3951 [Edge16S029.data24_22, Edge16S029.data24_23]
noncomputable def data0_12 : Block := childBatch 16 0 871 3952 [Edge16S029.data24_23]

noncomputable def data1_0 : Block := childBatch 16 0 0 3940 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 216 3941 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 253 3941 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 98 3941 [data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 4039 3941 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3614 3940 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2924 3941 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2187 3941 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1442 3941 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 793 3941 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 3 3940 [data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 3943 3941 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 3165 3941 [data0_10, data0_11]
noncomputable def data1_13 : Block := childBatch 16 0 2115 3941 [data0_11, data0_12]
noncomputable def data1_14 : Block := childBatch 16 0 1088 3941 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3902 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 831 3902 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1300 3903 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1540 3902 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1723 3903 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1671 3902 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1767 3903 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 1752 3902 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 1806 3903 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2134 3902 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 2076 3903 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 1956 3902 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 1591 3903 [data1_12, data1_13]
noncomputable def data2_13 : Block := childBatch 16 0 1155 3902 [data1_13, data1_14]
noncomputable def data2_14 : Block := childBatch 16 0 714 3903 [data1_14]

noncomputable def data3_0 : Block := childBatch 16 0 0 4015 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1419 4015 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2399 4015 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 3129 4015 [data2_3, data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 595 4015 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 1270 4015 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 1942 4015 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 2616 4015 [data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 3221 4015 [data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 3591 4015 [data2_10, data2_11]
noncomputable def data3_10 : Block := childBatch 16 0 3754 4015 [data2_11, data2_12]
noncomputable def data3_11 : Block := childBatch 16 0 3869 4015 [data2_12, data2_13, data2_14]
noncomputable def data3_12 : Block := childBatch 16 0 2 4016 [data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3866 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1745 3867 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 477 3867 [data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 1805 3866 [data3_4, data3_5, data3_6]
noncomputable def data4_4 : Block := childBatch 16 0 969 3867 [data3_6, data3_7]
noncomputable def data4_5 : Block := childBatch 16 0 2333 3867 [data3_7, data3_8, data3_9]
noncomputable def data4_6 : Block := childBatch 16 0 262 3866 [data3_9, data3_10]
noncomputable def data4_7 : Block := childBatch 16 0 1096 3867 [data3_10, data3_11]
noncomputable def data4_8 : Block := childBatch 16 0 2030 3867 [data3_11, data3_12]

noncomputable def data5_0 : Block := childBatch 16 0 0 3276 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 688 3277 [data4_2, data4_3, data4_4, data4_5]
noncomputable def data5_2 : Block := childBatch 16 0 49 3276 [data4_5, data4_6]
noncomputable def data5_3 : Block := childBatch 16 0 1449 3277 [data4_6, data4_7, data4_8]

noncomputable def data6_0 : Block := childBatch 16 0 0 2760 [data5_0, data5_1, data5_2, data5_3]

noncomputable def data7_0 : Block := childBatch 16 0 0 287 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 7 [data7_0]

