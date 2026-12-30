module

public import PeakReview.Proofs.Edge16S075.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1738 3753 [Edge16S075.data23_46, Edge16S075.data23_47]
noncomputable def data0_1 : Block := childBatch 16 0 1323 3753 [Edge16S075.data23_47, Edge16S075.data23_48]
noncomputable def data0_2 : Block := childBatch 16 0 849 3753 [Edge16S075.data23_48, Edge16S075.data23_49]
noncomputable def data0_3 : Block := childBatch 16 0 345 3753 [Edge16S075.data23_49]
noncomputable def data0_4 : Block := childBatch 16 0 4098 3753 [Edge16S075.data23_49, Edge16S075.data23_50]
noncomputable def data0_5 : Block := childBatch 16 0 3694 3753 [Edge16S075.data23_50, Edge16S075.data23_51]
noncomputable def data0_6 : Block := childBatch 16 0 3279 3753 [Edge16S075.data23_51, Edge16S075.data23_52]
noncomputable def data0_7 : Block := childBatch 16 0 2847 3753 [Edge16S075.data23_52, Edge16S075.data23_53]
noncomputable def data0_8 : Block := childBatch 16 0 2489 3753 [Edge16S075.data23_53, Edge16S075.data23_54]
noncomputable def data0_9 : Block := childBatch 16 0 1894 3753 [Edge16S075.data23_54, Edge16S075.data23_55]
noncomputable def data0_10 : Block := childBatch 16 0 1210 3753 [Edge16S075.data23_55, Edge16S075.data23_56]
noncomputable def data0_11 : Block := childBatch 16 0 681 3754 [Edge16S075.data23_56]

noncomputable def data1_0 : Block := childBatch 16 0 0 3890 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3890 3890 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3652 3890 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3343 3890 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3054 3890 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2838 3890 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2430 3890 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2078 3890 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1866 3890 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1661 3890 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1428 3890 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 1113 3890 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 683 3891 [data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3982 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 364 3982 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 699 3982 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 930 3982 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1079 3982 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1339 3982 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1625 3982 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 1939 3982 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2284 3982 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2726 3982 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3050 3982 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 3335 3983 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3831 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 841 3831 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1767 3832 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 2635 3831 [data2_3, data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 446 3832 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 1328 3831 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 2367 3832 [data2_7, data2_8, data2_9]
noncomputable def data3_7 : Block := childBatch 16 0 854 3831 [data2_9, data2_10]
noncomputable def data3_8 : Block := childBatch 16 0 2011 3832 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3700 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 331 3701 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 1194 3701 [data3_4, data3_5, data3_6, data3_7]
noncomputable def data4_3 : Block := childBatch 16 0 84 3701 [data3_7, data3_8]

noncomputable def data5_0 : Block := childBatch 16 0 0 1725 [data4_0, data4_1, data4_2, data4_3]

noncomputable def data6_0 : Block := childBatch 16 0 0 28 [data5_0]

