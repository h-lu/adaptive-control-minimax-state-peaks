module

public import PeakReview.Proofs.Edge16S075.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1837 3753 [Edge16S075.data23_24, Edge16S075.data23_25]
noncomputable def data0_1 : Block := childBatch 16 0 1541 3753 [Edge16S075.data23_25, Edge16S075.data23_26]
noncomputable def data0_2 : Block := childBatch 16 0 1333 3753 [Edge16S075.data23_26, Edge16S075.data23_27]
noncomputable def data0_3 : Block := childBatch 16 0 1046 3753 [Edge16S075.data23_27, Edge16S075.data23_28]
noncomputable def data0_4 : Block := childBatch 16 0 811 3753 [Edge16S075.data23_28, Edge16S075.data23_29]
noncomputable def data0_5 : Block := childBatch 16 0 531 3753 [Edge16S075.data23_29, Edge16S075.data23_30]
noncomputable def data0_6 : Block := childBatch 16 0 226 3753 [Edge16S075.data23_30]
noncomputable def data0_7 : Block := childBatch 16 0 3979 3753 [Edge16S075.data23_30, Edge16S075.data23_31]
noncomputable def data0_8 : Block := childBatch 16 0 3676 3753 [Edge16S075.data23_31, Edge16S075.data23_32]
noncomputable def data0_9 : Block := childBatch 16 0 3302 3753 [Edge16S075.data23_32, Edge16S075.data23_33]
noncomputable def data0_10 : Block := childBatch 16 0 2831 3753 [Edge16S075.data23_33, Edge16S075.data23_34]
noncomputable def data0_11 : Block := childBatch 16 0 2349 3754 [Edge16S075.data23_34, Edge16S075.data23_35]

noncomputable def data1_0 : Block := childBatch 16 0 0 3843 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 269 3844 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 443 3844 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 643 3843 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 805 3844 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 920 3844 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 986 3843 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 879 3844 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 782 3844 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 562 3843 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 358 3844 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 188 3844 [data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 4022 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 690 4022 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1400 4023 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2277 4022 [data1_3, data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 517 4023 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 1433 4022 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 2066 4022 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 2493 4023 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 2825 4022 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 3243 4023 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3677 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 904 3678 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1835 3677 [data2_2, data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 192 3678 [data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 1110 3677 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 1962 3678 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 2517 3677 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 2756 3678 [data2_8, data2_9]

noncomputable def data4_0 : Block := childBatch 16 0 0 3202 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 257 3203 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 803 3203 [data3_4, data3_5, data3_6]
noncomputable def data4_3 : Block := childBatch 16 0 974 3203 [data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 2371 [data4_0, data4_1, data4_2, data4_3]

noncomputable def data6_0 : Block := childBatch 16 0 0 91 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2 [data6_0]

