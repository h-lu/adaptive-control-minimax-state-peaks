module

public import PeakReview.Proofs.Edge16S023.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 386 3794 [Edge16S023.data23_56]
noncomputable def data0_1 : Block := childBatch 16 0 4180 3794 [Edge16S023.data23_56, Edge16S023.data23_57]
noncomputable def data0_2 : Block := childBatch 16 0 3532 3794 [Edge16S023.data23_57, Edge16S023.data23_58]
noncomputable def data0_3 : Block := childBatch 16 0 3091 3794 [Edge16S023.data23_58, Edge16S023.data23_59]
noncomputable def data0_4 : Block := childBatch 16 0 2743 3794 [Edge16S023.data23_59, Edge16S023.data23_60]
noncomputable def data0_5 : Block := childBatch 16 0 2439 3794 [Edge16S023.data23_60, Edge16S023.data23_61]
noncomputable def data0_6 : Block := childBatch 16 0 2262 3794 [Edge16S023.data23_61, Edge16S023.data23_62]
noncomputable def data0_7 : Block := childBatch 16 0 2022 3794 [Edge16S023.data23_62, Edge16S023.data23_63]
noncomputable def data0_8 : Block := childBatch 16 0 1604 3794 [Edge16S023.data23_63, Edge16S023.data23_64]
noncomputable def data0_9 : Block := childBatch 16 0 1109 3794 [Edge16S023.data23_64, Edge16S023.data23_65]
noncomputable def data0_10 : Block := childBatch 16 0 665 3794 [Edge16S023.data23_65, Edge16S023.data23_66]
noncomputable def data0_11 : Block := childBatch 16 0 382 3794 [Edge16S023.data23_66, Edge16S023.data23_67]
noncomputable def data0_12 : Block := childBatch 16 0 158 3795 [Edge16S023.data23_67]

noncomputable def data1_0 : Block := childBatch 16 0 0 3804 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3804 3805 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3469 3804 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3185 3805 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2740 3805 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2316 3804 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 1997 3805 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1998 3805 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1816 3804 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1504 3805 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1276 3805 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 915 3804 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 527 3805 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 159 3805 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3873 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3873 3873 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3603 3874 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3238 3873 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2716 3874 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2314 3873 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1909 3874 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1612 3873 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1318 3874 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1009 3873 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 698 3874 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 417 3873 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 166 3874 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 72 3873 [data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 3945 3874 [data1_12, data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3800 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 107 3801 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 266 3801 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 295 3801 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 164 3801 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 58 3801 [data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3859 3801 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 3748 3800 [data2_6, data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 16 3801 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 76 3801 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 32 3801 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 6 3801 [data2_11, data2_12]
noncomputable def data3_12 : Block := childBatch 16 0 58 3801 [data2_12, data2_13]
noncomputable def data3_13 : Block := childBatch 16 0 161 3801 [data2_13, data2_14]
noncomputable def data3_14 : Block := childBatch 16 0 105 3801 [data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3949 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1230 3949 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 2570 3950 [data3_2, data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 633 3949 [data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 1695 3949 [data3_5, data3_6, data3_7]
noncomputable def data4_5 : Block := childBatch 16 0 86 3950 [data3_7, data3_8]
noncomputable def data4_6 : Block := childBatch 16 0 1189 3949 [data3_8, data3_9]
noncomputable def data4_7 : Block := childBatch 16 0 2103 3949 [data3_9, data3_10, data3_11]
noncomputable def data4_8 : Block := childBatch 16 0 183 3950 [data3_11, data3_12]
noncomputable def data4_9 : Block := childBatch 16 0 1298 3949 [data3_12, data3_13]
noncomputable def data4_10 : Block := childBatch 16 0 2318 3950 [data3_13, data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3624 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 853 3624 [data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 1140 3624 [data4_4, data4_5, data4_6, data4_7]
noncomputable def data5_3 : Block := childBatch 16 0 127 3624 [data4_7, data4_8, data4_9]
noncomputable def data5_4 : Block := childBatch 16 0 249 3625 [data4_9, data4_10]

noncomputable def data6_0 : Block := childBatch 16 0 0 3018 [data5_0, data5_1, data5_2, data5_3, data5_4]

noncomputable def data7_0 : Block := childBatch 16 0 0 631 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 158 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 13 [data8_0]

