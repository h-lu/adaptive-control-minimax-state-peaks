module

public import PeakReview.Proofs.Edge16S021.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1960 3933 [Edge16S021.data26_18, Edge16S021.data26_19, Edge16S021.data26_20]
noncomputable def data0_1 : Block := childBatch 16 0 993 3933 [Edge16S021.data26_20, Edge16S021.data26_21]
noncomputable def data0_2 : Block := childBatch 16 0 2288 3933 [Edge16S021.data26_21, Edge16S021.data26_22, Edge16S021.data26_23]
noncomputable def data0_3 : Block := childBatch 16 0 288 3933 [Edge16S021.data26_23, Edge16S021.data26_24]
noncomputable def data0_4 : Block := childBatch 16 0 1065 3933 [Edge16S021.data26_24, Edge16S021.data26_25]
noncomputable def data0_5 : Block := childBatch 16 0 1891 3933 [Edge16S021.data26_25, Edge16S021.data26_26]
noncomputable def data0_6 : Block := childBatch 16 0 2552 3933 [Edge16S021.data26_26, Edge16S021.data26_27]
noncomputable def data0_7 : Block := childBatch 16 0 3044 3933 [Edge16S021.data26_27, Edge16S021.data26_28]
noncomputable def data0_8 : Block := childBatch 16 0 3539 3933 [Edge16S021.data26_28, Edge16S021.data26_29]
noncomputable def data0_9 : Block := childBatch 16 0 3792 3933 [Edge16S021.data26_29, Edge16S021.data26_30]

noncomputable def data1_0 : Block := childBatch 16 0 0 3718 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1710 3719 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 794 3718 [data0_3, data0_4]
noncomputable def data1_3 : Block := childBatch 16 0 1833 3719 [data0_4, data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 441 3718 [data0_6, data0_7]
noncomputable def data1_5 : Block := childBatch 16 0 1603 3719 [data0_7, data0_8]
noncomputable def data1_6 : Block := childBatch 16 0 2702 3719 [data0_8, data0_9]

noncomputable def data2_0 : Block := childBatch 16 0 0 3778 [data1_0, data1_1, data1_2]
noncomputable def data2_1 : Block := childBatch 16 0 1477 3779 [data1_2, data1_3, data1_4, data1_5]
noncomputable def data2_2 : Block := childBatch 16 0 336 3779 [data1_5, data1_6]

noncomputable def data3_0 : Block := childBatch 16 0 0 1835 [data2_0, data2_1, data2_2]

noncomputable def data4_0 : Block := childBatch 16 0 0 22 [data3_0]

