module

public import PeakReview.Proofs.Edge16S069.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2513 4001 [Edge16S069.data22_35, Edge16S069.data22_36]
noncomputable def data0_1 : Block := childBatch 16 0 2340 4002 [Edge16S069.data22_36, Edge16S069.data22_37]
noncomputable def data0_2 : Block := childBatch 16 0 2187 4001 [Edge16S069.data22_37, Edge16S069.data22_38]
noncomputable def data0_3 : Block := childBatch 16 0 2075 4002 [Edge16S069.data22_38, Edge16S069.data22_39]
noncomputable def data0_4 : Block := childBatch 16 0 1776 4001 [Edge16S069.data22_39, Edge16S069.data22_40]
noncomputable def data0_5 : Block := childBatch 16 0 1407 4002 [Edge16S069.data22_40, Edge16S069.data22_41]
noncomputable def data0_6 : Block := childBatch 16 0 1119 4001 [Edge16S069.data22_41, Edge16S069.data22_42]
noncomputable def data0_7 : Block := childBatch 16 0 856 4002 [Edge16S069.data22_42, Edge16S069.data22_43]
noncomputable def data0_8 : Block := childBatch 16 0 527 4001 [Edge16S069.data22_43, Edge16S069.data22_44]
noncomputable def data0_9 : Block := childBatch 16 0 195 4002 [Edge16S069.data22_44]
noncomputable def data0_10 : Block := childBatch 16 0 4197 4002 [Edge16S069.data22_44, Edge16S069.data22_45]

noncomputable def data1_0 : Block := childBatch 16 0 0 3883 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3883 3884 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3331 3884 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2661 3883 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1890 3884 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 1184 3884 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 636 3883 [data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 4519 3884 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 3772 3884 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 3003 3883 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 2331 3884 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 1684 3884 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 809 3884 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3962 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3962 3962 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3651 3963 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3244 3962 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2709 3962 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2049 3963 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1504 3962 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 978 3962 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 325 3963 [data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 4288 3962 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 3706 3962 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 3147 3963 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 2532 3962 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 1789 3962 [data1_11, data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 909 3963 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3819 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 196 3819 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 217 3820 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 191 3819 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 224 3819 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 107 3820 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 107 3819 [data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 3926 3820 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 3750 3819 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 3506 3819 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 3211 3820 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 2783 3819 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 2496 3819 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 1901 3820 [data2_12, data2_13]
noncomputable def data3_14 : Block := childBatch 16 0 1331 3819 [data2_13, data2_14]
noncomputable def data3_15 : Block := childBatch 16 0 697 3820 [data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3770 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 735 3771 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1421 3771 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1999 3771 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 2648 3771 [data3_4, data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 536 3771 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 1360 3771 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 1950 3771 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 2561 3771 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 2935 3771 [data3_10, data3_11]
noncomputable def data4_10 : Block := childBatch 16 0 3289 3771 [data3_11, data3_12]
noncomputable def data4_11 : Block := childBatch 16 0 3560 3771 [data3_12, data3_13, data3_14]
noncomputable def data4_12 : Block := childBatch 16 0 113 3771 [data3_14, data3_15]
noncomputable def data4_13 : Block := childBatch 16 0 137 3771 [data3_15]

noncomputable def data5_0 : Block := childBatch 16 0 0 3938 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1672 3938 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 1394 3938 [data4_3, data4_4, data4_5]
noncomputable def data5_3 : Block := childBatch 16 0 1480 3939 [data4_5, data4_6, data4_7]
noncomputable def data5_4 : Block := childBatch 16 0 1805 3938 [data4_7, data4_8, data4_9]
noncomputable def data5_5 : Block := childBatch 16 0 1614 3938 [data4_9, data4_10, data4_11]
noncomputable def data5_6 : Block := childBatch 16 0 488 3938 [data4_11, data4_12]
noncomputable def data5_7 : Block := childBatch 16 0 1766 3939 [data4_12, data4_13]

noncomputable def data6_0 : Block := childBatch 16 0 0 3295 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1428 3296 [data5_1, data5_2, data5_3, data5_4]
noncomputable def data6_2 : Block := childBatch 16 0 394 3296 [data5_4, data5_5, data5_6]
noncomputable def data6_3 : Block := childBatch 16 0 126 3296 [data5_6, data5_7]

noncomputable def data7_0 : Block := childBatch 16 0 0 3542 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 132 3542 [data6_2, data6_3]

noncomputable def data8_0 : Block := childBatch 16 0 0 3780 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 1071 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 292 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 55 [data10_0]

