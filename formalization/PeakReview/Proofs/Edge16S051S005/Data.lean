module

public import PeakReview.Proofs.Edge16S051.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 246 3988 [Edge16S051.data24_46]
noncomputable def data0_1 : Block := childBatch 16 0 4234 3988 [Edge16S051.data24_46, Edge16S051.data24_47]
noncomputable def data0_2 : Block := childBatch 16 0 3904 3988 [Edge16S051.data24_47, Edge16S051.data24_48]
noncomputable def data0_3 : Block := childBatch 16 0 3612 3988 [Edge16S051.data24_48, Edge16S051.data24_49]
noncomputable def data0_4 : Block := childBatch 16 0 3388 3988 [Edge16S051.data24_49, Edge16S051.data24_50]
noncomputable def data0_5 : Block := childBatch 16 0 3097 3988 [Edge16S051.data24_50, Edge16S051.data24_51]
noncomputable def data0_6 : Block := childBatch 16 0 2721 3988 [Edge16S051.data24_51, Edge16S051.data24_52]
noncomputable def data0_7 : Block := childBatch 16 0 2416 3988 [Edge16S051.data24_52, Edge16S051.data24_53]
noncomputable def data0_8 : Block := childBatch 16 0 2290 3988 [Edge16S051.data24_53, Edge16S051.data24_54]
noncomputable def data0_9 : Block := childBatch 16 0 1878 3988 [Edge16S051.data24_54, Edge16S051.data24_55]
noncomputable def data0_10 : Block := childBatch 16 0 1135 3988 [Edge16S051.data24_55]

noncomputable def data1_0 : Block := childBatch 16 0 0 4000 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 116 4001 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 381 4001 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 596 4000 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 952 4001 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1308 4001 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 1626 4000 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2158 4001 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 2767 4001 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3242 4001 [data0_9, data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3746 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 352 3746 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 589 3747 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 809 3746 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1123 3747 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1319 3746 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1335 3746 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 1454 3747 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 1378 3746 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 907 3747 [data1_9]

noncomputable def data3_0 : Block := childBatch 16 0 0 3798 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1366 3799 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 335 3798 [data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 1557 3799 [data2_4, data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 258 3798 [data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 1479 3799 [data2_7, data2_8]
noncomputable def data3_6 : Block := childBatch 16 0 2505 3799 [data2_8, data2_9]

noncomputable def data4_0 : Block := childBatch 16 0 0 3014 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 968 3014 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 1092 3015 [data3_4, data3_5, data3_6]

noncomputable def data5_0 : Block := childBatch 16 0 0 1585 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 60 [data5_0]

