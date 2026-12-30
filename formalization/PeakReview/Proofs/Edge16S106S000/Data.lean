module

public import PeakReview.Proofs.Edge16S106.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3829 [Edge16S106.data25_0, Edge16S106.data25_1]
noncomputable def data0_1 : Block := childBatch 16 0 349 3829 [Edge16S106.data25_1, Edge16S106.data25_2]
noncomputable def data0_2 : Block := childBatch 16 0 903 3829 [Edge16S106.data25_2, Edge16S106.data25_3]
noncomputable def data0_3 : Block := childBatch 16 0 1346 3830 [Edge16S106.data25_3, Edge16S106.data25_4]
noncomputable def data0_4 : Block := childBatch 16 0 1861 3829 [Edge16S106.data25_4, Edge16S106.data25_5]
noncomputable def data0_5 : Block := childBatch 16 0 2349 3829 [Edge16S106.data25_5, Edge16S106.data25_6]
noncomputable def data0_6 : Block := childBatch 16 0 2963 3830 [Edge16S106.data25_6, Edge16S106.data25_7]
noncomputable def data0_7 : Block := childBatch 16 0 3333 3829 [Edge16S106.data25_7, Edge16S106.data25_8]
noncomputable def data0_8 : Block := childBatch 16 0 3444 3829 [Edge16S106.data25_8, Edge16S106.data25_9]
noncomputable def data0_9 : Block := childBatch 16 0 3241 3830 [Edge16S106.data25_9, Edge16S106.data25_10]
noncomputable def data0_10 : Block := childBatch 16 0 3086 3829 [Edge16S106.data25_10, Edge16S106.data25_11]
noncomputable def data0_11 : Block := childBatch 16 0 2945 3829 [Edge16S106.data25_11, Edge16S106.data25_12]
noncomputable def data0_12 : Block := childBatch 16 0 2926 3830 [Edge16S106.data25_12, Edge16S106.data25_13]

noncomputable def data1_0 : Block := childBatch 16 0 0 3977 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 912 3977 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 2091 3977 [data0_2, data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 1353 3977 [data0_4, data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 1392 3977 [data0_6, data0_7]
noncomputable def data1_5 : Block := childBatch 16 0 2867 3977 [data0_7, data0_8, data0_9]
noncomputable def data1_6 : Block := childBatch 16 0 887 3977 [data0_9, data0_10]
noncomputable def data1_7 : Block := childBatch 16 0 1626 3977 [data0_10, data0_11]
noncomputable def data1_8 : Block := childBatch 16 0 2358 3978 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3446 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1179 3447 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 951 3447 [data1_3, data1_4, data1_5]
noncomputable def data2_3 : Block := childBatch 16 0 294 3447 [data1_5, data1_6]
noncomputable def data2_4 : Block := childBatch 16 0 996 3447 [data1_6, data1_7]
noncomputable def data2_5 : Block := childBatch 16 0 1525 3447 [data1_7, data1_8]

noncomputable def data3_0 : Block := childBatch 16 0 0 3936 [data2_0, data2_1, data2_2, data2_3]
noncomputable def data3_1 : Block := childBatch 16 0 1253 3937 [data2_3, data2_4, data2_5]

noncomputable def data4_0 : Block := childBatch 16 0 0 3453 [data3_0, data3_1]

noncomputable def data5_0 : Block := childBatch 16 0 0 1543 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 612 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 111 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 46 [data7_0]

