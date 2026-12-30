module

public import PeakReview.Proofs.Edge16S023.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4085 3794 [Edge16S023.data23_22, Edge16S023.data23_23]
noncomputable def data0_1 : Block := childBatch 16 0 3408 3794 [Edge16S023.data23_23, Edge16S023.data23_24]
noncomputable def data0_2 : Block := childBatch 16 0 2774 3794 [Edge16S023.data23_24, Edge16S023.data23_25]
noncomputable def data0_3 : Block := childBatch 16 0 2166 3794 [Edge16S023.data23_25, Edge16S023.data23_26]
noncomputable def data0_4 : Block := childBatch 16 0 1382 3794 [Edge16S023.data23_26, Edge16S023.data23_27]
noncomputable def data0_5 : Block := childBatch 16 0 540 3794 [Edge16S023.data23_27]
noncomputable def data0_6 : Block := childBatch 16 0 4334 3794 [Edge16S023.data23_27, Edge16S023.data23_28]
noncomputable def data0_7 : Block := childBatch 16 0 3608 3794 [Edge16S023.data23_28, Edge16S023.data23_29]
noncomputable def data0_8 : Block := childBatch 16 0 2839 3794 [Edge16S023.data23_29, Edge16S023.data23_30]
noncomputable def data0_9 : Block := childBatch 16 0 2120 3794 [Edge16S023.data23_30, Edge16S023.data23_31]
noncomputable def data0_10 : Block := childBatch 16 0 1269 3794 [Edge16S023.data23_31, Edge16S023.data23_32]
noncomputable def data0_11 : Block := childBatch 16 0 343 3794 [Edge16S023.data23_32]
noncomputable def data0_12 : Block := childBatch 16 0 4137 3794 [Edge16S023.data23_32, Edge16S023.data23_33]

noncomputable def data1_0 : Block := childBatch 16 0 0 3805 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3805 3805 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3297 3806 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2813 3805 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2416 3806 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2028 3805 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 1465 3805 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 888 3806 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 276 3805 [data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 4081 3806 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 3456 3805 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 2828 3805 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 2184 3806 [data0_10, data0_11]
noncomputable def data1_13 : Block := childBatch 16 0 1399 3805 [data0_11, data0_12]
noncomputable def data1_14 : Block := childBatch 16 0 719 3806 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3798 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 159 3799 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 380 3799 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 630 3799 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 666 3799 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 745 3799 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 656 3799 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 603 3799 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 740 3799 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 733 3799 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 678 3799 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 595 3799 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 500 3799 [data1_12, data1_13]
noncomputable def data2_13 : Block := childBatch 16 0 293 3799 [data1_13, data1_14]
noncomputable def data2_14 : Block := childBatch 16 0 243 3799 [data1_14]

noncomputable def data3_0 : Block := childBatch 16 0 0 3952 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1315 3952 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 228 3952 [data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 1752 3952 [data2_4, data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 289 3952 [data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 1479 3953 [data2_7, data2_8]
noncomputable def data3_6 : Block := childBatch 16 0 2593 3952 [data2_8, data2_9, data2_10]
noncomputable def data3_7 : Block := childBatch 16 0 837 3952 [data2_10, data2_11]
noncomputable def data3_8 : Block := childBatch 16 0 1740 3952 [data2_11, data2_12]
noncomputable def data3_9 : Block := childBatch 16 0 2287 3952 [data2_12, data2_13]
noncomputable def data3_10 : Block := childBatch 16 0 2915 3953 [data2_13, data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3921 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 660 3921 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 810 3921 [data3_4, data3_5, data3_6]
noncomputable def data4_3 : Block := childBatch 16 0 641 3921 [data3_6, data3_7]
noncomputable def data4_4 : Block := childBatch 16 0 2238 3921 [data3_7, data3_8, data3_9]
noncomputable def data4_5 : Block := childBatch 16 0 1390 3921 [data3_9, data3_10]

noncomputable def data5_0 : Block := childBatch 16 0 0 3493 [data4_0, data4_1, data4_2, data4_3]
noncomputable def data5_1 : Block := childBatch 16 0 660 3494 [data4_3, data4_4, data4_5]

noncomputable def data6_0 : Block := childBatch 16 0 0 1229 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 210 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 14 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 2 [data8_0]

