module

public import PeakReview.Proofs.Edge16S020.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2268 3751 [Edge16S020.data22_60, Edge16S020.data22_61]
noncomputable def data0_1 : Block := childBatch 16 0 2138 3751 [Edge16S020.data22_61, Edge16S020.data22_62]
noncomputable def data0_2 : Block := childBatch 16 0 2081 3751 [Edge16S020.data22_62, Edge16S020.data22_63]
noncomputable def data0_3 : Block := childBatch 16 0 2011 3751 [Edge16S020.data22_63, Edge16S020.data22_64]
noncomputable def data0_4 : Block := childBatch 16 0 1857 3751 [Edge16S020.data22_64, Edge16S020.data22_65]
noncomputable def data0_5 : Block := childBatch 16 0 1821 3751 [Edge16S020.data22_65, Edge16S020.data22_66]
noncomputable def data0_6 : Block := childBatch 16 0 1775 3752 [Edge16S020.data22_66, Edge16S020.data22_67]
noncomputable def data0_7 : Block := childBatch 16 0 1806 3751 [Edge16S020.data22_67, Edge16S020.data22_68]
noncomputable def data0_8 : Block := childBatch 16 0 1867 3751 [Edge16S020.data22_68, Edge16S020.data22_69]
noncomputable def data0_9 : Block := childBatch 16 0 2011 3751 [Edge16S020.data22_69, Edge16S020.data22_70]
noncomputable def data0_10 : Block := childBatch 16 0 2245 3751 [Edge16S020.data22_70, Edge16S020.data22_71]
noncomputable def data0_11 : Block := childBatch 16 0 2372 3751 [Edge16S020.data22_71, Edge16S020.data22_72]
noncomputable def data0_12 : Block := childBatch 16 0 2546 3752 [Edge16S020.data22_72, Edge16S020.data22_73]

noncomputable def data1_0 : Block := childBatch 16 0 0 3752 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3752 3752 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3437 3753 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3067 3752 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2718 3753 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2475 3752 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2266 3753 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2037 3752 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 2029 3753 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 2054 3752 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 2286 3753 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 2290 3752 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 2445 3753 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3812 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3812 3812 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3538 3812 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3302 3812 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2874 3812 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2249 3812 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1715 3812 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1222 3812 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 701 3812 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 396 3812 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 123 3812 [data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 3935 3812 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 3703 3812 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 3525 3813 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3758 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 19 3758 [data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3777 3758 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3696 3759 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3577 3758 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 3375 3758 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3273 3759 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 3286 3758 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 3328 3758 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 3303 3758 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 3132 3759 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 3068 3758 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 3142 3758 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 3233 3759 [data2_12, data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3853 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 82 3854 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 151 3853 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 65 3854 [data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 3919 3853 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 3781 3854 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 3728 3853 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 3709 3854 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 3602 3853 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 16 0 3408 3854 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 16 0 3308 3853 [data3_9, data3_10]
noncomputable def data4_11 : Block := childBatch 16 0 3248 3854 [data3_10, data3_11]
noncomputable def data4_12 : Block := childBatch 16 0 3308 3853 [data3_11, data3_12]
noncomputable def data4_13 : Block := childBatch 16 0 3385 3854 [data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3707 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1020 3707 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 1587 3708 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 2105 3707 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 2688 3707 [data4_4, data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 190 3708 [data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 16 0 713 3707 [data4_7, data4_8]
noncomputable def data5_7 : Block := childBatch 16 0 1421 3707 [data4_8, data4_9]
noncomputable def data5_8 : Block := childBatch 16 0 2379 3708 [data4_9, data4_10, data4_11]
noncomputable def data5_9 : Block := childBatch 16 0 782 3707 [data4_11, data4_12]
noncomputable def data5_10 : Block := childBatch 16 0 1467 3708 [data4_12, data4_13]

noncomputable def data6_0 : Block := childBatch 16 0 0 3817 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1728 3818 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 398 3818 [data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 1601 3817 [data5_4, data5_5, data5_6]
noncomputable def data6_4 : Block := childBatch 16 0 784 3818 [data5_6, data5_7, data5_8]
noncomputable def data6_5 : Block := childBatch 16 0 709 3818 [data5_8, data5_9, data5_10]

noncomputable def data7_0 : Block := childBatch 16 0 0 3757 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 742 3757 [data6_2, data6_3, data6_4, data6_5]

noncomputable def data8_0 : Block := childBatch 16 0 0 2070 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 274 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 22 [data9_0]

