module

public import PeakReview.Proofs.Edge16S069.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3098 4001 [Edge16S069.data22_13, Edge16S069.data22_14]
noncomputable def data0_1 : Block := childBatch 16 0 3426 4002 [Edge16S069.data22_14, Edge16S069.data22_15, Edge16S069.data22_16]
noncomputable def data0_2 : Block := childBatch 16 0 24 4001 [Edge16S069.data22_16]
noncomputable def data0_3 : Block := childBatch 16 0 4025 4002 [Edge16S069.data22_16, Edge16S069.data22_17, Edge16S069.data22_18]
noncomputable def data0_4 : Block := childBatch 16 0 66 4001 [Edge16S069.data22_18, Edge16S069.data22_19]
noncomputable def data0_5 : Block := childBatch 16 0 306 4002 [Edge16S069.data22_19, Edge16S069.data22_20]
noncomputable def data0_6 : Block := childBatch 16 0 306 4001 [Edge16S069.data22_20, Edge16S069.data22_21]
noncomputable def data0_7 : Block := childBatch 16 0 412 4002 [Edge16S069.data22_21, Edge16S069.data22_22]
noncomputable def data0_8 : Block := childBatch 16 0 629 4001 [Edge16S069.data22_22, Edge16S069.data22_23]
noncomputable def data0_9 : Block := childBatch 16 0 840 4002 [Edge16S069.data22_23, Edge16S069.data22_24]
noncomputable def data0_10 : Block := childBatch 16 0 914 4002 [Edge16S069.data22_24, Edge16S069.data22_25]

noncomputable def data1_0 : Block := childBatch 16 0 0 3876 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3876 3876 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3639 3877 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3229 3876 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2740 3876 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2404 3877 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2299 3876 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1991 3876 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1554 3877 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1134 3876 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 980 3876 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 601 3877 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3850 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 367 3850 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 475 3850 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 524 3850 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 587 3850 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 590 3851 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 630 3850 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 531 3850 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 511 3850 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 499 3850 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 563 3850 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 464 3851 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3791 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 955 3792 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2159 3791 [data2_2, data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 450 3792 [data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 1447 3791 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 2429 3792 [data2_6, data2_7, data2_8]
noncomputable def data3_6 : Block := childBatch 16 0 190 3791 [data2_8, data2_9]
noncomputable def data3_7 : Block := childBatch 16 0 1090 3792 [data2_9, data2_10]
noncomputable def data3_8 : Block := childBatch 16 0 2078 3792 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3912 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1488 3912 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 501 3912 [data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 1763 3912 [data3_4, data3_5, data3_6]
noncomputable def data4_4 : Block := childBatch 16 0 288 3912 [data3_6, data3_7]
noncomputable def data4_5 : Block := childBatch 16 0 1355 3913 [data3_7, data3_8]

noncomputable def data5_0 : Block := childBatch 16 0 0 3677 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 680 3677 [data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 661 3678 [data4_4, data4_5]

noncomputable def data6_0 : Block := childBatch 16 0 0 2145 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 922 2146 [data5_1, data5_2]

noncomputable def data7_0 : Block := childBatch 16 0 0 1752 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 713 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 186 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 54 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 7 [data10_0]

