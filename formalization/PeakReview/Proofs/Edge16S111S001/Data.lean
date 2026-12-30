module

public import PeakReview.Proofs.Edge16S111.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2404 3920 [Edge16S111.data27_16, Edge16S111.data27_17, Edge16S111.data27_18]
noncomputable def data0_1 : Block := childBatch 16 0 637 3921 [Edge16S111.data27_18, Edge16S111.data27_19]
noncomputable def data0_2 : Block := childBatch 16 0 1942 3921 [Edge16S111.data27_19, Edge16S111.data27_20, Edge16S111.data27_21]
noncomputable def data0_3 : Block := childBatch 16 0 616 3921 [Edge16S111.data27_21, Edge16S111.data27_22]
noncomputable def data0_4 : Block := childBatch 16 0 1825 3921 [Edge16S111.data27_22, Edge16S111.data27_23]
noncomputable def data0_5 : Block := childBatch 16 0 2697 3921 [Edge16S111.data27_23, Edge16S111.data27_24, Edge16S111.data27_25]
noncomputable def data0_6 : Block := childBatch 16 0 599 3921 [Edge16S111.data27_25, Edge16S111.data27_26]
noncomputable def data0_7 : Block := childBatch 16 0 1580 3921 [Edge16S111.data27_26, Edge16S111.data27_27, Edge16S111.data27_28]
noncomputable def data0_8 : Block := childBatch 16 0 336 3921 [Edge16S111.data27_28, Edge16S111.data27_29]
noncomputable def data0_9 : Block := childBatch 16 0 1553 3921 [Edge16S111.data27_29, Edge16S111.data27_30, Edge16S111.data27_31]
noncomputable def data0_10 : Block := childBatch 16 0 1213 3921 [Edge16S111.data27_31, Edge16S111.data27_32, Edge16S111.data27_33]
noncomputable def data0_11 : Block := childBatch 16 0 732 3921 [Edge16S111.data27_33, Edge16S111.data27_34]
noncomputable def data0_12 : Block := childBatch 16 0 1840 3921 [Edge16S111.data27_34, Edge16S111.data27_35]

noncomputable def data1_0 : Block := childBatch 16 0 0 3609 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 1424 3610 [data0_1, data0_2, data0_3]
noncomputable def data1_2 : Block := childBatch 16 0 941 3610 [data0_3, data0_4, data0_5]
noncomputable def data1_3 : Block := childBatch 16 0 210 3610 [data0_5, data0_6]
noncomputable def data1_4 : Block := childBatch 16 0 1439 3610 [data0_6, data0_7, data0_8]
noncomputable def data1_5 : Block := childBatch 16 0 855 3610 [data0_8, data0_9, data0_10]
noncomputable def data1_6 : Block := childBatch 16 0 950 3610 [data0_10, data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3709 [data1_0, data1_1, data1_2, data1_3]
noncomputable def data2_1 : Block := childBatch 16 0 382 3710 [data1_3, data1_4, data1_5, data1_6]

noncomputable def data3_0 : Block := childBatch 16 0 0 1733 [data2_0, data2_1]

noncomputable def data4_0 : Block := childBatch 16 0 0 406 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 227 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 56 [data5_0]

