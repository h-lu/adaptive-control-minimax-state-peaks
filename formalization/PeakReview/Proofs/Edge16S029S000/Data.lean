module

public import PeakReview.Proofs.Edge16S029.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3951 [Edge16S029.data24_0, Edge16S029.data24_1]
noncomputable def data0_1 : Block := childBatch 16 0 415 3951 [Edge16S029.data24_1, Edge16S029.data24_2]
noncomputable def data0_2 : Block := childBatch 16 0 571 3951 [Edge16S029.data24_2, Edge16S029.data24_3]
noncomputable def data0_3 : Block := childBatch 16 0 956 3952 [Edge16S029.data24_3, Edge16S029.data24_4]
noncomputable def data0_4 : Block := childBatch 16 0 1358 3951 [Edge16S029.data24_4, Edge16S029.data24_5]
noncomputable def data0_5 : Block := childBatch 16 0 1792 3951 [Edge16S029.data24_5, Edge16S029.data24_6]
noncomputable def data0_6 : Block := childBatch 16 0 2281 3952 [Edge16S029.data24_6, Edge16S029.data24_7]
noncomputable def data0_7 : Block := childBatch 16 0 2589 3951 [Edge16S029.data24_7, Edge16S029.data24_8]
noncomputable def data0_8 : Block := childBatch 16 0 2688 3951 [Edge16S029.data24_8, Edge16S029.data24_9]
noncomputable def data0_9 : Block := childBatch 16 0 2721 3952 [Edge16S029.data24_9, Edge16S029.data24_10]
noncomputable def data0_10 : Block := childBatch 16 0 2557 3951 [Edge16S029.data24_10, Edge16S029.data24_11]
noncomputable def data0_11 : Block := childBatch 16 0 2454 3951 [Edge16S029.data24_11, Edge16S029.data24_12]
noncomputable def data0_12 : Block := childBatch 16 0 1824 3952 [Edge16S029.data24_12, Edge16S029.data24_13]

noncomputable def data1_0 : Block := childBatch 16 0 0 3873 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 657 3873 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1195 3873 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 2166 3873 [data0_3, data0_4, data0_5]
noncomputable def data1_4 : Block := childBatch 16 0 379 3873 [data0_5, data0_6]
noncomputable def data1_5 : Block := childBatch 16 0 1089 3873 [data0_6, data0_7]
noncomputable def data1_6 : Block := childBatch 16 0 1609 3873 [data0_7, data0_8]
noncomputable def data1_7 : Block := childBatch 16 0 2249 3873 [data0_8, data0_9]
noncomputable def data1_8 : Block := childBatch 16 0 2769 3873 [data0_9, data0_10]
noncomputable def data1_9 : Block := childBatch 16 0 3163 3873 [data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 3421 3873 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3917 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1296 3917 [data1_1, data1_2, data1_3]
noncomputable def data2_2 : Block := childBatch 16 0 604 3917 [data1_3, data1_4]
noncomputable def data2_3 : Block := childBatch 16 0 2208 3917 [data1_4, data1_5, data1_6]
noncomputable def data2_4 : Block := childBatch 16 0 1397 3917 [data1_6, data1_7, data1_8]
noncomputable def data2_5 : Block := childBatch 16 0 570 3917 [data1_8, data1_9]
noncomputable def data2_6 : Block := childBatch 16 0 1856 3917 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3982 [data2_0, data2_1, data2_2, data2_3]
noncomputable def data3_1 : Block := childBatch 16 0 824 3982 [data2_3, data2_4, data2_5]
noncomputable def data3_2 : Block := childBatch 16 0 713 3983 [data2_5, data2_6]

noncomputable def data4_0 : Block := childBatch 16 0 0 2156 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1523 2157 [data3_1, data3_2]

noncomputable def data5_0 : Block := childBatch 16 0 0 1027 [data4_0, data4_1]

noncomputable def data6_0 : Block := childBatch 16 0 0 223 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 20 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 1 [data7_0]

