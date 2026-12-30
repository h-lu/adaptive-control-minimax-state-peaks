module

public import PeakReview.Proofs.Edge16S086.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3762 [Edge16S086.data21_0, Edge16S086.data21_1]
noncomputable def data0_1 : Block := childBatch 16 0 428 3763 [Edge16S086.data21_1, Edge16S086.data21_2]
noncomputable def data0_2 : Block := childBatch 16 0 867 3763 [Edge16S086.data21_2, Edge16S086.data21_3]
noncomputable def data0_3 : Block := childBatch 16 0 1309 3763 [Edge16S086.data21_3, Edge16S086.data21_4]
noncomputable def data0_4 : Block := childBatch 16 0 1698 3763 [Edge16S086.data21_4, Edge16S086.data21_5]
noncomputable def data0_5 : Block := childBatch 16 0 1932 3763 [Edge16S086.data21_5, Edge16S086.data21_6]
noncomputable def data0_6 : Block := childBatch 16 0 2277 3762 [Edge16S086.data21_6, Edge16S086.data21_7]
noncomputable def data0_7 : Block := childBatch 16 0 2557 3763 [Edge16S086.data21_7, Edge16S086.data21_8]
noncomputable def data0_8 : Block := childBatch 16 0 2860 3763 [Edge16S086.data21_8, Edge16S086.data21_9]
noncomputable def data0_9 : Block := childBatch 16 0 2990 3763 [Edge16S086.data21_9, Edge16S086.data21_10]
noncomputable def data0_10 : Block := childBatch 16 0 3225 3763 [Edge16S086.data21_10, Edge16S086.data21_11]
noncomputable def data0_11 : Block := childBatch 16 0 3443 3763 [Edge16S086.data21_11, Edge16S086.data21_12, Edge16S086.data21_13]

noncomputable def data1_0 : Block := childBatch 16 0 0 3973 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 542 3974 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1086 3974 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1524 3973 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1888 3974 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2220 3974 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2700 3974 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2872 3973 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 2958 3974 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3123 3974 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3371 3974 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3956 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3956 3956 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3917 3957 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3747 3956 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3526 3956 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3350 3957 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2821 3956 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2358 3956 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1828 3957 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1260 3956 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 821 3956 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 424 3957 [data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3730 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 57 3730 [data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3787 3730 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3602 3731 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3586 3730 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 3611 3730 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3522 3731 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 3127 3730 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 2466 3730 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1817 3731 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1299 3730 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 909 3730 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 484 3731 [data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3770 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 945 3770 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1685 3771 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2464 3770 [data3_3, data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 469 3771 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 995 3770 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 1365 3771 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 1719 3770 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 2051 3771 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 2466 3770 [data3_10, data3_11]
noncomputable def data4_10 : Block := childBatch 16 0 2899 3771 [data3_11, data3_12]

noncomputable def data5_0 : Block := childBatch 16 0 0 3940 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1263 3941 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 2135 3941 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 392 3941 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 975 3940 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 1255 3941 [data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 16 0 1629 3941 [data4_7, data4_8]
noncomputable def data5_7 : Block := childBatch 16 0 2151 3941 [data4_8, data4_9]
noncomputable def data5_8 : Block := childBatch 16 0 2718 3941 [data4_9, data4_10]

noncomputable def data6_0 : Block := childBatch 16 0 0 3479 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1736 3479 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 737 3479 [data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 2075 3479 [data5_4, data5_5, data5_6]
noncomputable def data6_4 : Block := childBatch 16 0 600 3479 [data5_6, data5_7]
noncomputable def data6_5 : Block := childBatch 16 0 1625 3480 [data5_7, data5_8]

noncomputable def data7_0 : Block := childBatch 16 0 0 2243 [data6_0, data6_1, data6_2, data6_3]
noncomputable def data7_1 : Block := childBatch 16 0 491 2243 [data6_3, data6_4, data6_5]

noncomputable def data8_0 : Block := childBatch 16 0 0 1180 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 441 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 25 [data9_0]

