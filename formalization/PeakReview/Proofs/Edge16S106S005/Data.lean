module

public import PeakReview.Proofs.Edge16S106.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2922 3829 [Edge16S106.data25_55, Edge16S106.data25_56]
noncomputable def data0_1 : Block := childBatch 16 0 1534 3829 [Edge16S106.data25_56, Edge16S106.data25_57]
noncomputable def data0_2 : Block := childBatch 16 0 163 3829 [Edge16S106.data25_57]
noncomputable def data0_3 : Block := childBatch 16 0 3992 3830 [Edge16S106.data25_57, Edge16S106.data25_58]
noncomputable def data0_4 : Block := childBatch 16 0 2570 3829 [Edge16S106.data25_58, Edge16S106.data25_59]
noncomputable def data0_5 : Block := childBatch 16 0 1160 3829 [Edge16S106.data25_59]
noncomputable def data0_6 : Block := childBatch 16 0 4989 3830 [Edge16S106.data25_59, Edge16S106.data25_60]
noncomputable def data0_7 : Block := childBatch 16 0 3414 3829 [Edge16S106.data25_60, Edge16S106.data25_61]
noncomputable def data0_8 : Block := childBatch 16 0 2025 3829 [Edge16S106.data25_61, Edge16S106.data25_62]
noncomputable def data0_9 : Block := childBatch 16 0 617 3830 [Edge16S106.data25_62]
noncomputable def data0_10 : Block := childBatch 16 0 4447 3829 [Edge16S106.data25_62, Edge16S106.data25_63]
noncomputable def data0_11 : Block := childBatch 16 0 2881 3829 [Edge16S106.data25_63, Edge16S106.data25_64]
noncomputable def data0_12 : Block := childBatch 16 0 1283 3830 [Edge16S106.data25_64]

noncomputable def data1_0 : Block := childBatch 16 0 0 3836 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3836 3837 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3337 3837 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2922 3837 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2496 3837 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 1907 3837 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 1338 3837 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 622 3836 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 145 3837 [data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 3982 3837 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 3369 3837 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 2721 3837 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 2093 3837 [data0_10, data0_11]
noncomputable def data1_13 : Block := childBatch 16 0 1417 3837 [data0_11, data0_12]
noncomputable def data1_14 : Block := childBatch 16 0 691 3837 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3843 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 138 3843 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 213 3844 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 201 3843 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 142 3844 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 140 3843 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 150 3843 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 71 3844 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 210 3843 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 170 3844 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 252 3843 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 347 3843 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 278 3844 [data1_12, data1_13]
noncomputable def data2_13 : Block := childBatch 16 0 306 3843 [data1_13, data1_14]
noncomputable def data2_14 : Block := childBatch 16 0 203 3844 [data1_14]

noncomputable def data3_0 : Block := childBatch 16 0 0 3933 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 957 3933 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1858 3933 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 2951 3933 [data2_3, data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 974 3933 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 1984 3933 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 3017 3933 [data2_7, data2_8, data2_9]
noncomputable def data3_7 : Block := childBatch 16 0 1037 3933 [data2_9, data2_10]
noncomputable def data3_8 : Block := childBatch 16 0 2149 3933 [data2_10, data2_11, data2_12]
noncomputable def data3_9 : Block := childBatch 16 0 392 3933 [data2_12, data2_13]
noncomputable def data3_10 : Block := childBatch 16 0 1654 3934 [data2_13, data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3733 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1287 3733 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 2418 3733 [data3_2, data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 1244 3733 [data3_4, data3_5, data3_6]
noncomputable def data4_4 : Block := childBatch 16 0 402 3733 [data3_6, data3_7]
noncomputable def data4_5 : Block := childBatch 16 0 1798 3733 [data3_7, data3_8, data3_9]
noncomputable def data4_6 : Block := childBatch 16 0 916 3733 [data3_9, data3_10]

noncomputable def data5_0 : Block := childBatch 16 0 0 3872 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1641 3873 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 902 3873 [data4_3, data4_4, data4_5]
noncomputable def data5_3 : Block := childBatch 16 0 176 3873 [data4_5, data4_6]

noncomputable def data6_0 : Block := childBatch 16 0 0 3411 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1426 3412 [data5_1, data5_2, data5_3]

noncomputable def data7_0 : Block := childBatch 16 0 0 2215 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 1286 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 424 [data8_0]

