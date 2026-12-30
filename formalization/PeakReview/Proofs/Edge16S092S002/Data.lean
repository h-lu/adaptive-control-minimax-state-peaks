module

public import PeakReview.Proofs.Edge16S092.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2619 3918 [Edge16S092.data25_25, Edge16S092.data25_26]
noncomputable def data0_1 : Block := childBatch 16 0 2275 3918 [Edge16S092.data25_26, Edge16S092.data25_27]
noncomputable def data0_2 : Block := childBatch 16 0 2060 3919 [Edge16S092.data25_27, Edge16S092.data25_28]
noncomputable def data0_3 : Block := childBatch 16 0 1840 3918 [Edge16S092.data25_28, Edge16S092.data25_29]
noncomputable def data0_4 : Block := childBatch 16 0 1744 3919 [Edge16S092.data25_29, Edge16S092.data25_30]
noncomputable def data0_5 : Block := childBatch 16 0 1527 3918 [Edge16S092.data25_30, Edge16S092.data25_31]
noncomputable def data0_6 : Block := childBatch 16 0 1018 3919 [Edge16S092.data25_31, Edge16S092.data25_32]
noncomputable def data0_7 : Block := childBatch 16 0 554 3918 [Edge16S092.data25_32, Edge16S092.data25_33]
noncomputable def data0_8 : Block := childBatch 16 0 167 3919 [Edge16S092.data25_33]
noncomputable def data0_9 : Block := childBatch 16 0 4086 3918 [Edge16S092.data25_33, Edge16S092.data25_34]
noncomputable def data0_10 : Block := childBatch 16 0 3846 3919 [Edge16S092.data25_34, Edge16S092.data25_35]

noncomputable def data1_0 : Block := childBatch 16 0 0 3930 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 465 3930 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1134 3930 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1801 3930 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2344 3930 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2628 3930 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2586 3930 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2639 3930 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 2958 3930 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3228 3930 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3599 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 297 3599 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 901 3599 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1493 3599 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2065 3600 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2261 3599 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2383 3599 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2571 3599 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2921 3600 [data1_8, data1_9]

noncomputable def data3_0 : Block := childBatch 16 0 0 3944 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1015 3945 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2303 3944 [data2_2, data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 1136 3945 [data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 2375 3944 [data2_5, data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 927 3945 [data2_7, data2_8]

noncomputable def data4_0 : Block := childBatch 16 0 0 3159 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1253 3159 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 257 3159 [data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 1061 3159 [data3_4, data3_5]

noncomputable def data5_0 : Block := childBatch 16 0 0 2094 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 251 2094 [data4_2, data4_3]

noncomputable def data6_0 : Block := childBatch 16 0 0 1610 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 391 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 47 [data7_0]

