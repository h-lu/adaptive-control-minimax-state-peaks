module

public import PeakReview.Proofs.Edge16S084.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3828 [Edge16S084.data21_0, Edge16S084.data21_1]
noncomputable def data0_1 : Block := childBatch 16 0 292 3828 [Edge16S084.data21_1, Edge16S084.data21_2]
noncomputable def data0_2 : Block := childBatch 16 0 707 3828 [Edge16S084.data21_2, Edge16S084.data21_3]
noncomputable def data0_3 : Block := childBatch 16 0 1114 3828 [Edge16S084.data21_3, Edge16S084.data21_4]
noncomputable def data0_4 : Block := childBatch 16 0 1524 3828 [Edge16S084.data21_4, Edge16S084.data21_5]
noncomputable def data0_5 : Block := childBatch 16 0 1859 3828 [Edge16S084.data21_5, Edge16S084.data21_6]
noncomputable def data0_6 : Block := childBatch 16 0 2075 3828 [Edge16S084.data21_6, Edge16S084.data21_7]
noncomputable def data0_7 : Block := childBatch 16 0 2330 3828 [Edge16S084.data21_7, Edge16S084.data21_8]
noncomputable def data0_8 : Block := childBatch 16 0 2584 3828 [Edge16S084.data21_8, Edge16S084.data21_9]
noncomputable def data0_9 : Block := childBatch 16 0 2713 3828 [Edge16S084.data21_9, Edge16S084.data21_10]
noncomputable def data0_10 : Block := childBatch 16 0 2817 3828 [Edge16S084.data21_10, Edge16S084.data21_11]
noncomputable def data0_11 : Block := childBatch 16 0 3008 3828 [Edge16S084.data21_11, Edge16S084.data21_12]
noncomputable def data0_12 : Block := childBatch 16 0 3156 3829 [Edge16S084.data21_12, Edge16S084.data21_13]

noncomputable def data1_0 : Block := childBatch 16 0 0 3791 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 704 3792 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1273 3792 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1610 3792 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2049 3792 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2483 3792 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2864 3791 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 3218 3792 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 3352 3792 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3457 3792 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3515 3792 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 3563 3792 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3735 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 182 3735 [data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3917 3735 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3722 3735 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3387 3735 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3261 3735 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 3137 3735 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2920 3735 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 2301 3735 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1699 3735 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1262 3735 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 752 3735 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 333 3735 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3848 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 359 3848 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 389 3849 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 212 3848 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 11 3848 [data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 3859 3849 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3741 3848 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 3813 3848 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 3465 3849 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 2934 3848 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 2301 3848 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1668 3849 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 1129 3848 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 526 3849 [data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3965 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 861 3965 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1469 3965 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1902 3965 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 2321 3965 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2963 3965 [data3_5, data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 361 3965 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 958 3965 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 1500 3965 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 2144 3965 [data3_10, data3_11]
noncomputable def data4_10 : Block := childBatch 16 0 2689 3965 [data3_11, data3_12]
noncomputable def data4_11 : Block := childBatch 16 0 3198 3966 [data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3887 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 800 3887 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 1157 3887 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 1249 3888 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 1570 3887 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 2025 3887 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 2457 3887 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 2729 3888 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 2939 3887 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 3153 3887 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 16 0 3465 3888 [data4_10, data4_11]

noncomputable def data6_0 : Block := childBatch 16 0 0 3656 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 2054 3657 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 146 3657 [data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 1001 3657 [data5_4, data5_5]
noncomputable def data6_4 : Block := childBatch 16 0 1759 3656 [data5_5, data5_6, data5_7]
noncomputable def data6_5 : Block := childBatch 16 0 61 3657 [data5_7, data5_8]
noncomputable def data6_6 : Block := childBatch 16 0 1202 3657 [data5_8, data5_9]
noncomputable def data6_7 : Block := childBatch 16 0 2158 3657 [data5_9, data5_10]

noncomputable def data7_0 : Block := childBatch 16 0 0 3650 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 871 3651 [data6_2, data6_3, data6_4]
noncomputable def data7_2 : Block := childBatch 16 0 673 3650 [data6_4, data6_5, data6_6]
noncomputable def data7_3 : Block := childBatch 16 0 585 3651 [data6_6, data6_7]

noncomputable def data8_0 : Block := childBatch 16 0 0 3453 [data7_0, data7_1, data7_2]
noncomputable def data8_1 : Block := childBatch 16 0 246 3453 [data7_2, data7_3]

noncomputable def data9_0 : Block := childBatch 16 0 0 3367 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 959 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 453 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 159 [data11_0]

