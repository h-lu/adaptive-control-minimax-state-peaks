module

public import PeakReview.Proofs.Edge16S023.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3391 3794 [Edge16S023.data23_33, Edge16S023.data23_34]
noncomputable def data0_1 : Block := childBatch 16 0 2638 3794 [Edge16S023.data23_34, Edge16S023.data23_35]
noncomputable def data0_2 : Block := childBatch 16 0 1785 3794 [Edge16S023.data23_35, Edge16S023.data23_36]
noncomputable def data0_3 : Block := childBatch 16 0 836 3794 [Edge16S023.data23_36, Edge16S023.data23_37]
noncomputable def data0_4 : Block := childBatch 16 0 27 3794 [Edge16S023.data23_37]
noncomputable def data0_5 : Block := childBatch 16 0 3821 3794 [Edge16S023.data23_37, Edge16S023.data23_38]
noncomputable def data0_6 : Block := childBatch 16 0 3002 3794 [Edge16S023.data23_38, Edge16S023.data23_39]
noncomputable def data0_7 : Block := childBatch 16 0 2200 3794 [Edge16S023.data23_39, Edge16S023.data23_40]
noncomputable def data0_8 : Block := childBatch 16 0 1290 3794 [Edge16S023.data23_40, Edge16S023.data23_41]
noncomputable def data0_9 : Block := childBatch 16 0 580 3794 [Edge16S023.data23_41]
noncomputable def data0_10 : Block := childBatch 16 0 4374 3794 [Edge16S023.data23_41, Edge16S023.data23_42]
noncomputable def data0_11 : Block := childBatch 16 0 3740 3794 [Edge16S023.data23_42, Edge16S023.data23_43]
noncomputable def data0_12 : Block := childBatch 16 0 3057 3794 [Edge16S023.data23_43, Edge16S023.data23_44]

noncomputable def data1_0 : Block := childBatch 16 0 0 3821 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3821 3821 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3102 3821 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2447 3821 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1799 3821 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 1327 3821 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 719 3821 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 19 3821 [data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 3840 3821 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 3114 3821 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 2352 3821 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 1671 3821 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 1259 3821 [data0_10, data0_11]
noncomputable def data1_13 : Block := childBatch 16 0 760 3821 [data0_11, data0_12]
noncomputable def data1_14 : Block := childBatch 16 0 376 3822 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3810 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3810 3810 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3448 3811 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2981 3810 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2481 3811 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2007 3810 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1502 3810 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 952 3811 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 365 3810 [data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 4175 3811 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 3503 3810 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 2899 3810 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 2313 3811 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 1754 3810 [data1_11, data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 1256 3811 [data1_12, data1_13]
noncomputable def data2_15 : Block := childBatch 16 0 720 3810 [data1_13, data1_14]
noncomputable def data2_16 : Block := childBatch 16 0 258 3811 [data1_14]

noncomputable def data3_0 : Block := childBatch 16 0 0 4016 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 423 4016 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 997 4016 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1384 4016 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1811 4016 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 2425 4016 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 3034 4016 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 3548 4016 [data2_7, data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 262 4016 [data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 616 4016 [data2_10, data2_11]
noncomputable def data3_10 : Block := childBatch 16 0 1128 4016 [data2_11, data2_12]
noncomputable def data3_11 : Block := childBatch 16 0 1663 4016 [data2_12, data2_13]
noncomputable def data3_12 : Block := childBatch 16 0 2231 4016 [data2_13, data2_14]
noncomputable def data3_13 : Block := childBatch 16 0 2678 4016 [data2_14, data2_15]
noncomputable def data3_14 : Block := childBatch 16 0 3129 4016 [data2_15, data2_16]

noncomputable def data4_0 : Block := childBatch 16 0 0 3791 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 634 3791 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1450 3791 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2304 3791 [data3_3, data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 405 3791 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 1503 3791 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 2172 3791 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 2786 3791 [data3_8, data3_9, data3_10]
noncomputable def data4_8 : Block := childBatch 16 0 334 3791 [data3_10, data3_11]
noncomputable def data4_9 : Block := childBatch 16 0 962 3791 [data3_11, data3_12]
noncomputable def data4_10 : Block := childBatch 16 0 1733 3791 [data3_12, data3_13]
noncomputable def data4_11 : Block := childBatch 16 0 2431 3792 [data3_13, data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3978 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 1143 3978 [data4_2, data4_3, data4_4, data4_5]
noncomputable def data5_2 : Block := childBatch 16 0 542 3979 [data4_5, data4_6, data4_7]
noncomputable def data5_3 : Block := childBatch 16 0 653 3978 [data4_7, data4_8, data4_9]
noncomputable def data5_4 : Block := childBatch 16 0 1093 3979 [data4_9, data4_10, data4_11]

noncomputable def data6_0 : Block := childBatch 16 0 0 2384 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 508 2385 [data5_2, data5_3, data5_4]

noncomputable def data7_0 : Block := childBatch 16 0 0 886 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 59 [data7_0]

