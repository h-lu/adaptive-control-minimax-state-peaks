module

public import PeakReview.Proofs.Edge16S080.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4656 3929 [Edge16S080.data24_28, Edge16S080.data24_29]
noncomputable def data0_1 : Block := childBatch 16 0 3875 3930 [Edge16S080.data24_29, Edge16S080.data24_30]
noncomputable def data0_2 : Block := childBatch 16 0 3029 3929 [Edge16S080.data24_30, Edge16S080.data24_31]
noncomputable def data0_3 : Block := childBatch 16 0 2055 3930 [Edge16S080.data24_31, Edge16S080.data24_32]
noncomputable def data0_4 : Block := childBatch 16 0 882 3929 [Edge16S080.data24_32]
noncomputable def data0_5 : Block := childBatch 16 0 4811 3930 [Edge16S080.data24_32, Edge16S080.data24_33]
noncomputable def data0_6 : Block := childBatch 16 0 3614 3929 [Edge16S080.data24_33, Edge16S080.data24_34]
noncomputable def data0_7 : Block := childBatch 16 0 2419 3930 [Edge16S080.data24_34, Edge16S080.data24_35]
noncomputable def data0_8 : Block := childBatch 16 0 1295 3929 [Edge16S080.data24_35, Edge16S080.data24_36]
noncomputable def data0_9 : Block := childBatch 16 0 210 3930 [Edge16S080.data24_36]
noncomputable def data0_10 : Block := childBatch 16 0 4140 3930 [Edge16S080.data24_36, Edge16S080.data24_37]

noncomputable def data1_0 : Block := childBatch 16 0 0 3777 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3777 3777 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3244 3777 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2499 3778 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1629 3777 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 757 3777 [data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 4534 3778 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 3648 3777 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 2806 3777 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 1929 3778 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 1304 3777 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 892 3777 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 433 3778 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3909 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 508 3910 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1016 3909 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1433 3910 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1972 3909 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2339 3910 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2578 3910 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2624 3909 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2741 3910 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2880 3909 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3019 3910 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 3260 3910 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3666 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1726 3666 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1576 3666 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 1188 3666 [data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 2404 3666 [data2_6, data2_7, data2_8]
noncomputable def data3_5 : Block := childBatch 16 0 1022 3666 [data2_8, data2_9, data2_10]
noncomputable def data3_6 : Block := childBatch 16 0 193 3666 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 2902 [data3_0, data3_1, data3_2, data3_3, data3_4, data3_5, data3_6]

noncomputable def data5_0 : Block := childBatch 16 0 0 144 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 10 [data5_0]

