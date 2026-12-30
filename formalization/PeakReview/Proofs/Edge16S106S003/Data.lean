module

public import PeakReview.Proofs.Edge16S106.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1829 3829 [Edge16S106.data25_35, Edge16S106.data25_36]
noncomputable def data0_1 : Block := childBatch 16 0 969 3829 [Edge16S106.data25_36, Edge16S106.data25_37]
noncomputable def data0_2 : Block := childBatch 16 0 117 3830 [Edge16S106.data25_37]
noncomputable def data0_3 : Block := childBatch 16 0 3947 3829 [Edge16S106.data25_37, Edge16S106.data25_38]
noncomputable def data0_4 : Block := childBatch 16 0 2758 3829 [Edge16S106.data25_38, Edge16S106.data25_39]
noncomputable def data0_5 : Block := childBatch 16 0 1467 3830 [Edge16S106.data25_39, Edge16S106.data25_40]
noncomputable def data0_6 : Block := childBatch 16 0 307 3829 [Edge16S106.data25_40]
noncomputable def data0_7 : Block := childBatch 16 0 4136 3830 [Edge16S106.data25_40, Edge16S106.data25_41]
noncomputable def data0_8 : Block := childBatch 16 0 3110 3829 [Edge16S106.data25_41, Edge16S106.data25_42]
noncomputable def data0_9 : Block := childBatch 16 0 2015 3829 [Edge16S106.data25_42, Edge16S106.data25_43]
noncomputable def data0_10 : Block := childBatch 16 0 929 3830 [Edge16S106.data25_43]
noncomputable def data0_11 : Block := childBatch 16 0 4759 3829 [Edge16S106.data25_43, Edge16S106.data25_44]
noncomputable def data0_12 : Block := childBatch 16 0 3657 3830 [Edge16S106.data25_44, Edge16S106.data25_45]

noncomputable def data1_0 : Block := childBatch 16 0 0 3768 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3768 3769 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3708 3769 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3439 3768 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3185 3769 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2776 3769 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2356 3769 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1973 3768 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1521 3769 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1179 3769 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 905 3768 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 668 3769 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 416 3769 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 231 3769 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3733 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 462 3733 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 828 3733 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1123 3734 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1366 3733 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1657 3733 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1858 3734 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2144 3733 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2416 3733 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2706 3734 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 2969 3733 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 3276 3733 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 3465 3734 [data1_12, data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3759 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1419 3759 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2502 3760 [data2_2, data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 994 3759 [data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 2207 3760 [data2_5, data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 871 3759 [data2_7, data2_8]
noncomputable def data3_6 : Block := childBatch 16 0 2091 3760 [data2_8, data2_9, data2_10]
noncomputable def data3_7 : Block := childBatch 16 0 720 3759 [data2_10, data2_11]
noncomputable def data3_8 : Block := childBatch 16 0 1731 3760 [data2_11, data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3747 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1619 3748 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 937 3748 [data3_3, data3_4, data3_5]
noncomputable def data4_3 : Block := childBatch 16 0 624 3748 [data3_5, data3_6, data3_7]
noncomputable def data4_4 : Block := childBatch 16 0 220 3748 [data3_7, data3_8]

noncomputable def data5_0 : Block := childBatch 16 0 0 3049 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1048 3049 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 166 3049 [data4_3, data4_4]

noncomputable def data6_0 : Block := childBatch 16 0 0 3749 [data5_0, data5_1, data5_2]

noncomputable def data7_0 : Block := childBatch 16 0 0 1395 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 823 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 281 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 4 [data9_0]

