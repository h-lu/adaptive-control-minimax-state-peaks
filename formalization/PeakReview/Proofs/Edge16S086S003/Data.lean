module

public import PeakReview.Proofs.Edge16S086.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3509 3762 [Edge16S086.data21_37, Edge16S086.data21_38, Edge16S086.data21_39]
noncomputable def data0_1 : Block := childBatch 16 0 286 3763 [Edge16S086.data21_39, Edge16S086.data21_40]
noncomputable def data0_2 : Block := childBatch 16 0 724 3763 [Edge16S086.data21_40, Edge16S086.data21_41]
noncomputable def data0_3 : Block := childBatch 16 0 1225 3763 [Edge16S086.data21_41, Edge16S086.data21_42]
noncomputable def data0_4 : Block := childBatch 16 0 1769 3763 [Edge16S086.data21_42, Edge16S086.data21_43]
noncomputable def data0_5 : Block := childBatch 16 0 2351 3763 [Edge16S086.data21_43, Edge16S086.data21_44]
noncomputable def data0_6 : Block := childBatch 16 0 2700 3763 [Edge16S086.data21_44, Edge16S086.data21_45]
noncomputable def data0_7 : Block := childBatch 16 0 2910 3763 [Edge16S086.data21_45, Edge16S086.data21_46]
noncomputable def data0_8 : Block := childBatch 16 0 3087 3763 [Edge16S086.data21_46, Edge16S086.data21_47]
noncomputable def data0_9 : Block := childBatch 16 0 3210 3763 [Edge16S086.data21_47, Edge16S086.data21_48, Edge16S086.data21_49]
noncomputable def data0_10 : Block := childBatch 16 0 92 3763 [Edge16S086.data21_49, Edge16S086.data21_50]
noncomputable def data0_11 : Block := childBatch 16 0 406 3763 [Edge16S086.data21_50, Edge16S086.data21_51]

noncomputable def data1_0 : Block := childBatch 16 0 0 3938 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 396 3939 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 751 3939 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1276 3939 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1748 3939 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2224 3939 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2590 3939 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2889 3939 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 3195 3939 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3521 3939 [data0_9, data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 11 3939 [data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3935 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3935 3936 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3861 3936 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3674 3936 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3450 3936 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3145 3936 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 3007 3935 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2669 3936 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 2237 3936 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1782 3936 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1254 3936 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 699 3936 [data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3746 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3746 3747 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3278 3747 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 2944 3747 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2668 3746 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2268 3747 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 1767 3747 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 1188 3747 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 564 3747 [data2_7]
noncomputable def data3_9 : Block := childBatch 16 0 4311 3746 [data2_7, data2_8]
noncomputable def data3_10 : Block := childBatch 16 0 3463 3747 [data2_8, data2_9]
noncomputable def data3_11 : Block := childBatch 16 0 2624 3747 [data2_9, data2_10]
noncomputable def data3_12 : Block := childBatch 16 0 1795 3747 [data2_10, data2_11]
noncomputable def data3_13 : Block := childBatch 16 0 964 3747 [data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3765 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 127 3766 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 265 3765 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 329 3766 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 524 3766 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 501 3765 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 414 3766 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 359 3766 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 301 3765 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 195 3766 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 105 3766 [data3_10]
noncomputable def data4_11 : Block := childBatch 16 0 3871 3765 [data3_10, data3_11]
noncomputable def data4_12 : Block := childBatch 16 0 3740 3766 [data3_11, data3_12]
noncomputable def data4_13 : Block := childBatch 16 0 3709 3766 [data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3752 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 889 3752 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 2040 3752 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 297 3753 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 1310 3752 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 2279 3752 [data4_6, data4_7, data4_8]
noncomputable def data5_6 : Block := childBatch 16 0 192 3752 [data4_8, data4_9]
noncomputable def data5_7 : Block := childBatch 16 0 778 3753 [data4_9, data4_10]
noncomputable def data5_8 : Block := childBatch 16 0 1233 3752 [data4_10, data4_11]
noncomputable def data5_9 : Block := childBatch 16 0 1738 3752 [data4_11, data4_12]
noncomputable def data5_10 : Block := childBatch 16 0 2344 3753 [data4_12, data4_13]

noncomputable def data6_0 : Block := childBatch 16 0 0 3308 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 231 3308 [data5_2, data5_3, data5_4]
noncomputable def data6_2 : Block := childBatch 16 0 864 3308 [data5_4, data5_5, data5_6]
noncomputable def data6_3 : Block := childBatch 16 0 1136 3308 [data5_6, data5_7, data5_8]
noncomputable def data6_4 : Block := childBatch 16 0 1392 3308 [data5_8, data5_9, data5_10]

noncomputable def data7_0 : Block := childBatch 16 0 0 3480 [data6_0, data6_1, data6_2, data6_3, data6_4]

noncomputable def data8_0 : Block := childBatch 16 0 0 58 [data7_0]

