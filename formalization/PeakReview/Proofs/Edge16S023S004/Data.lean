module

public import PeakReview.Proofs.Edge16S023.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2485 3794 [Edge16S023.data23_44, Edge16S023.data23_45]
noncomputable def data0_1 : Block := childBatch 16 0 1889 3794 [Edge16S023.data23_45, Edge16S023.data23_46]
noncomputable def data0_2 : Block := childBatch 16 0 1452 3794 [Edge16S023.data23_46, Edge16S023.data23_47]
noncomputable def data0_3 : Block := childBatch 16 0 1052 3794 [Edge16S023.data23_47, Edge16S023.data23_48]
noncomputable def data0_4 : Block := childBatch 16 0 698 3794 [Edge16S023.data23_48, Edge16S023.data23_49]
noncomputable def data0_5 : Block := childBatch 16 0 241 3794 [Edge16S023.data23_49]
noncomputable def data0_6 : Block := childBatch 16 0 4035 3794 [Edge16S023.data23_49, Edge16S023.data23_50]
noncomputable def data0_7 : Block := childBatch 16 0 3624 3794 [Edge16S023.data23_50, Edge16S023.data23_51]
noncomputable def data0_8 : Block := childBatch 16 0 3179 3794 [Edge16S023.data23_51, Edge16S023.data23_52]
noncomputable def data0_9 : Block := childBatch 16 0 2791 3794 [Edge16S023.data23_52, Edge16S023.data23_53]
noncomputable def data0_10 : Block := childBatch 16 0 2220 3794 [Edge16S023.data23_53, Edge16S023.data23_54]
noncomputable def data0_11 : Block := childBatch 16 0 1635 3794 [Edge16S023.data23_54, Edge16S023.data23_55]
noncomputable def data0_12 : Block := childBatch 16 0 1007 3794 [Edge16S023.data23_55, Edge16S023.data23_56]

noncomputable def data1_0 : Block := childBatch 16 0 0 3972 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3972 3973 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3666 3973 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3315 3973 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3038 3973 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2654 3973 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2310 3973 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1930 3973 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1558 3973 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1137 3973 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 728 3973 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 480 3973 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 322 3973 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 178 3973 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3853 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3853 3854 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3165 3854 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2778 3854 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2344 3854 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 1932 3853 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1404 3854 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 842 3854 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 330 3854 [data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 4184 3854 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 3654 3853 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 3153 3854 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 2610 3854 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 1936 3854 [data1_11, data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 1213 3854 [data1_12, data1_13]
noncomputable def data2_15 : Block := childBatch 16 0 592 3854 [data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3942 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 385 3942 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 996 3943 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1417 3942 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1955 3942 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 2450 3943 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 2909 3942 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 3427 3942 [data2_7, data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 60 3943 [data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 202 3942 [data2_10, data2_11]
noncomputable def data3_10 : Block := childBatch 16 0 155 3942 [data2_11, data2_12]
noncomputable def data3_11 : Block := childBatch 16 0 73 3943 [data2_12]
noncomputable def data3_12 : Block := childBatch 16 0 4016 3942 [data2_12, data2_13]
noncomputable def data3_13 : Block := childBatch 16 0 3860 3942 [data2_13, data2_14]
noncomputable def data3_14 : Block := childBatch 16 0 3717 3943 [data2_14, data2_15]

noncomputable def data4_0 : Block := childBatch 16 0 0 4007 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 998 4008 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 2187 4007 [data3_2, data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 809 4008 [data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 2061 4008 [data3_5, data3_6, data3_7]
noncomputable def data4_5 : Block := childBatch 16 0 200 4007 [data3_7, data3_8]
noncomputable def data4_6 : Block := childBatch 16 0 1297 4008 [data3_8, data3_9]
noncomputable def data4_7 : Block := childBatch 16 0 2414 4008 [data3_9, data3_10, data3_11]
noncomputable def data4_8 : Block := childBatch 16 0 574 4007 [data3_11, data3_12]
noncomputable def data4_9 : Block := childBatch 16 0 1434 4008 [data3_12, data3_13]
noncomputable def data4_10 : Block := childBatch 16 0 2366 4008 [data3_13, data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3272 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 344 3272 [data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 1055 3273 [data4_4, data4_5, data4_6]
noncomputable def data5_3 : Block := childBatch 16 0 1558 3272 [data4_6, data4_7, data4_8]
noncomputable def data5_4 : Block := childBatch 16 0 1616 3273 [data4_8, data4_9, data4_10]

noncomputable def data6_0 : Block := childBatch 16 0 0 1973 [data5_0, data5_1, data5_2, data5_3, data5_4]

noncomputable def data7_0 : Block := childBatch 16 0 0 205 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 18 [data7_0]

