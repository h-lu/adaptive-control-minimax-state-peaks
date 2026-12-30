module

public import PeakReview.Proofs.Edge16S051.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3125 3987 [Edge16S051.data24_35, Edge16S051.data24_36]
noncomputable def data0_1 : Block := childBatch 16 0 2689 3988 [Edge16S051.data24_36, Edge16S051.data24_37]
noncomputable def data0_2 : Block := childBatch 16 0 2217 3988 [Edge16S051.data24_37, Edge16S051.data24_38]
noncomputable def data0_3 : Block := childBatch 16 0 1740 3988 [Edge16S051.data24_38, Edge16S051.data24_39]
noncomputable def data0_4 : Block := childBatch 16 0 1468 3988 [Edge16S051.data24_39, Edge16S051.data24_40]
noncomputable def data0_5 : Block := childBatch 16 0 1348 3988 [Edge16S051.data24_40, Edge16S051.data24_41]
noncomputable def data0_6 : Block := childBatch 16 0 1215 3988 [Edge16S051.data24_41, Edge16S051.data24_42]
noncomputable def data0_7 : Block := childBatch 16 0 1066 3988 [Edge16S051.data24_42, Edge16S051.data24_43]
noncomputable def data0_8 : Block := childBatch 16 0 923 3988 [Edge16S051.data24_43, Edge16S051.data24_44]
noncomputable def data0_9 : Block := childBatch 16 0 814 3988 [Edge16S051.data24_44, Edge16S051.data24_45]
noncomputable def data0_10 : Block := childBatch 16 0 485 3988 [Edge16S051.data24_45, Edge16S051.data24_46]

noncomputable def data1_0 : Block := childBatch 16 0 0 3963 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3963 3963 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3595 3963 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3411 3963 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3325 3963 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3394 3964 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3617 3963 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 3744 3963 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3827 3963 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 3883 3963 [data0_8, data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 2 3964 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3795 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 229 3795 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 543 3796 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 831 3795 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1057 3796 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1486 3795 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1953 3795 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2538 3796 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 3103 3795 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 3453 3796 [data1_9, data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 4009 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1211 4009 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2524 4009 [data2_2, data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 1326 4009 [data2_4, data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 1019 4009 [data2_6, data2_7, data2_8]
noncomputable def data3_5 : Block := childBatch 16 0 774 4009 [data2_8, data2_9]

noncomputable def data4_0 : Block := childBatch 16 0 0 2915 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1371 2915 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 1109 2915 [data3_3, data3_4, data3_5]

noncomputable def data5_0 : Block := childBatch 16 0 0 1357 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 46 [data5_0]

