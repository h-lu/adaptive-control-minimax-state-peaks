module

public import PeakReview.Proofs.Edge16S023.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2293 3794 [Edge16S023.data23_11, Edge16S023.data23_12]
noncomputable def data0_1 : Block := childBatch 16 0 1944 3794 [Edge16S023.data23_12, Edge16S023.data23_13]
noncomputable def data0_2 : Block := childBatch 16 0 1685 3794 [Edge16S023.data23_13, Edge16S023.data23_14]
noncomputable def data0_3 : Block := childBatch 16 0 1370 3794 [Edge16S023.data23_14, Edge16S023.data23_15]
noncomputable def data0_4 : Block := childBatch 16 0 886 3794 [Edge16S023.data23_15, Edge16S023.data23_16]
noncomputable def data0_5 : Block := childBatch 16 0 338 3794 [Edge16S023.data23_16]
noncomputable def data0_6 : Block := childBatch 16 0 4132 3794 [Edge16S023.data23_16, Edge16S023.data23_17]
noncomputable def data0_7 : Block := childBatch 16 0 3641 3794 [Edge16S023.data23_17, Edge16S023.data23_18]
noncomputable def data0_8 : Block := childBatch 16 0 3187 3794 [Edge16S023.data23_18, Edge16S023.data23_19]
noncomputable def data0_9 : Block := childBatch 16 0 2577 3794 [Edge16S023.data23_19, Edge16S023.data23_20]
noncomputable def data0_10 : Block := childBatch 16 0 1846 3794 [Edge16S023.data23_20, Edge16S023.data23_21]
noncomputable def data0_11 : Block := childBatch 16 0 1055 3794 [Edge16S023.data23_21, Edge16S023.data23_22]
noncomputable def data0_12 : Block := childBatch 16 0 291 3794 [Edge16S023.data23_22]

noncomputable def data1_0 : Block := childBatch 16 0 0 3855 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3855 3855 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3772 3855 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3673 3855 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3474 3855 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3193 3855 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2898 3855 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2611 3855 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 2358 3855 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 2025 3855 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1555 3855 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 1180 3855 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 872 3855 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 581 3856 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3856 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 802 3856 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1652 3856 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2543 3857 [data1_3, data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 85 3856 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 694 3856 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 1259 3856 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 1759 3857 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 2247 3856 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 2753 3856 [data1_10, data1_11]
noncomputable def data2_10 : Block := childBatch 16 0 3194 3856 [data1_11, data1_12]
noncomputable def data2_11 : Block := childBatch 16 0 3463 3857 [data1_12, data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3574 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1416 3575 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 202 3575 [data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 1303 3575 [data2_4, data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 31 3575 [data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 1202 3575 [data2_7, data2_8, data2_9]
noncomputable def data3_6 : Block := childBatch 16 0 134 3575 [data2_9, data2_10]
noncomputable def data3_7 : Block := childBatch 16 0 1325 3575 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3850 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 351 3850 [data3_2, data3_3, data3_4, data3_5]
noncomputable def data4_2 : Block := childBatch 16 0 146 3851 [data3_5, data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 1618 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 42 [data5_0]

