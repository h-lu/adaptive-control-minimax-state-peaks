module

public import PeakReview.Proofs.Edge16S072.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1442 4025 [Edge16S072.data20_28, Edge16S072.data20_29]
noncomputable def data0_1 : Block := childBatch 16 0 1864 4025 [Edge16S072.data20_29, Edge16S072.data20_30]
noncomputable def data0_2 : Block := childBatch 16 0 2129 4025 [Edge16S072.data20_30, Edge16S072.data20_31]
noncomputable def data0_3 : Block := childBatch 16 0 2475 4025 [Edge16S072.data20_31, Edge16S072.data20_32]
noncomputable def data0_4 : Block := childBatch 16 0 2831 4025 [Edge16S072.data20_32, Edge16S072.data20_33]
noncomputable def data0_5 : Block := childBatch 16 0 3109 4026 [Edge16S072.data20_33, Edge16S072.data20_34]
noncomputable def data0_6 : Block := childBatch 16 0 3316 4025 [Edge16S072.data20_34, Edge16S072.data20_35]
noncomputable def data0_7 : Block := childBatch 16 0 3286 4025 [Edge16S072.data20_35, Edge16S072.data20_36]
noncomputable def data0_8 : Block := childBatch 16 0 3412 4025 [Edge16S072.data20_36, Edge16S072.data20_37]
noncomputable def data0_9 : Block := childBatch 16 0 3619 4025 [Edge16S072.data20_37, Edge16S072.data20_38]
noncomputable def data0_10 : Block := childBatch 16 0 3660 4025 [Edge16S072.data20_38, Edge16S072.data20_39]
noncomputable def data0_11 : Block := childBatch 16 0 3775 4026 [Edge16S072.data20_39, Edge16S072.data20_40, Edge16S072.data20_41]

noncomputable def data1_0 : Block := childBatch 16 0 0 3992 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 637 3992 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1333 3992 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1889 3992 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2378 3992 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2898 3993 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 3160 3992 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 3376 3992 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 3618 3992 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3775 3992 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3784 3993 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3711 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 444 3711 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 869 3712 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1310 3711 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1496 3712 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1518 3711 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1412 3712 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 1432 3711 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 1211 3712 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 773 3711 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 343 3712 [data1_10]

noncomputable def data3_0 : Block := childBatch 16 0 0 3836 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 653 3836 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1295 3837 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1915 3836 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 2138 3836 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 2198 3837 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 2162 3836 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 1976 3836 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 1787 3837 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 1295 3836 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 658 3837 [data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 3935 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 994 3935 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1975 3936 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2779 3935 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 3338 3936 [data3_4, data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 204 3935 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 430 3935 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 409 3936 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 380 3935 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 166 3936 [data3_10]

noncomputable def data5_0 : Block := childBatch 16 0 0 3752 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1375 3753 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 78 3753 [data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 1076 3753 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 2158 3753 [data4_5, data4_6, data4_7]
noncomputable def data5_5 : Block := childBatch 16 0 786 3753 [data4_7, data4_8]
noncomputable def data5_6 : Block := childBatch 16 0 2054 3753 [data4_8, data4_9]

noncomputable def data6_0 : Block := childBatch 16 0 0 3992 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 2175 3993 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 1563 3993 [data5_3, data5_4, data5_5]
noncomputable def data6_3 : Block := childBatch 16 0 1033 3993 [data5_5, data5_6]

noncomputable def data7_0 : Block := childBatch 16 0 0 3506 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 586 3506 [data6_2, data6_3]

noncomputable def data8_0 : Block := childBatch 16 0 0 2901 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 1834 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 934 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 296 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 132 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 45 [data12_0]

