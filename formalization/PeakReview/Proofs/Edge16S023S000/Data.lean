module

public import PeakReview.Proofs.Edge16S023.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3794 [Edge16S023.data23_0]
noncomputable def data0_1 : Block := childBatch 16 0 3794 3794 [Edge16S023.data23_0, Edge16S023.data23_1]
noncomputable def data0_2 : Block := childBatch 16 0 3091 3794 [Edge16S023.data23_1, Edge16S023.data23_2]
noncomputable def data0_3 : Block := childBatch 16 0 2447 3794 [Edge16S023.data23_2, Edge16S023.data23_3]
noncomputable def data0_4 : Block := childBatch 16 0 1730 3794 [Edge16S023.data23_3, Edge16S023.data23_4]
noncomputable def data0_5 : Block := childBatch 16 0 1198 3794 [Edge16S023.data23_4, Edge16S023.data23_5]
noncomputable def data0_6 : Block := childBatch 16 0 671 3794 [Edge16S023.data23_5, Edge16S023.data23_6]
noncomputable def data0_7 : Block := childBatch 16 0 287 3794 [Edge16S023.data23_6]
noncomputable def data0_8 : Block := childBatch 16 0 4081 3794 [Edge16S023.data23_6, Edge16S023.data23_7]
noncomputable def data0_9 : Block := childBatch 16 0 3716 3794 [Edge16S023.data23_7, Edge16S023.data23_8]
noncomputable def data0_10 : Block := childBatch 16 0 3478 3794 [Edge16S023.data23_8, Edge16S023.data23_9]
noncomputable def data0_11 : Block := childBatch 16 0 2960 3794 [Edge16S023.data23_9, Edge16S023.data23_10]
noncomputable def data0_12 : Block := childBatch 16 0 2601 3794 [Edge16S023.data23_10, Edge16S023.data23_11]

noncomputable def data1_0 : Block := childBatch 16 0 0 3846 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3846 3847 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3457 3847 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3258 3847 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2912 3846 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2533 3847 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2175 3847 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1794 3847 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1463 3847 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1112 3846 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 895 3847 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 740 3847 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 454 3847 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 141 3847 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3796 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 461 3796 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1043 3797 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1610 3796 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1976 3796 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2436 3797 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2845 3796 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 3181 3796 [data1_7, data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 434 3797 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 1043 3796 [data1_10, data1_11]
noncomputable def data2_10 : Block := childBatch 16 0 1724 3796 [data1_11, data1_12]
noncomputable def data2_11 : Block := childBatch 16 0 2493 3797 [data1_12, data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3762 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1740 3762 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1304 3763 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 588 3762 [data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 1897 3763 [data2_6, data2_7, data2_8]
noncomputable def data3_5 : Block := childBatch 16 0 933 3762 [data2_8, data2_9, data2_10]
noncomputable def data3_6 : Block := childBatch 16 0 528 3763 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3023 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 948 3024 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 1307 3024 [data3_4, data3_5, data3_6]

noncomputable def data5_0 : Block := childBatch 16 0 0 1200 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 5 [data5_0]

