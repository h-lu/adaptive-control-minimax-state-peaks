module

public import PeakReview.Proofs.Edge16S078.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1185 3777 [Edge16S078.data20_25, Edge16S078.data20_26]
noncomputable def data0_1 : Block := childBatch 16 0 697 3778 [Edge16S078.data20_26, Edge16S078.data20_27]
noncomputable def data0_2 : Block := childBatch 16 0 380 3777 [Edge16S078.data20_27, Edge16S078.data20_28]
noncomputable def data0_3 : Block := childBatch 16 0 196 3778 [Edge16S078.data20_28, Edge16S078.data20_29]
noncomputable def data0_4 : Block := childBatch 16 0 184 3777 [Edge16S078.data20_29, Edge16S078.data20_30]
noncomputable def data0_5 : Block := childBatch 16 0 144 3778 [Edge16S078.data20_30, Edge16S078.data20_31]
noncomputable def data0_6 : Block := childBatch 16 0 137 3777 [Edge16S078.data20_31, Edge16S078.data20_32]
noncomputable def data0_7 : Block := childBatch 16 0 232 3778 [Edge16S078.data20_32, Edge16S078.data20_33]
noncomputable def data0_8 : Block := childBatch 16 0 66 3777 [Edge16S078.data20_33]
noncomputable def data0_9 : Block := childBatch 16 0 3843 3778 [Edge16S078.data20_33, Edge16S078.data20_34]
noncomputable def data0_10 : Block := childBatch 16 0 3602 3777 [Edge16S078.data20_34, Edge16S078.data20_35]
noncomputable def data0_11 : Block := childBatch 16 0 3408 3778 [Edge16S078.data20_35, Edge16S078.data20_36]
noncomputable def data0_12 : Block := childBatch 16 0 3240 3778 [Edge16S078.data20_36, Edge16S078.data20_37]

noncomputable def data1_0 : Block := childBatch 16 0 0 3873 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 199 3874 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 471 3874 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 906 3874 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1312 3874 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1752 3874 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2045 3873 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2400 3874 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 2747 3874 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 2952 3874 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3106 3874 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 3342 3874 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3829 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3829 3829 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3574 3829 [data1_1, data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 29 3829 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 317 3829 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 496 3829 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 568 3829 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 566 3829 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 608 3829 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 367 3829 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 219 3829 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 45 3830 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3908 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3908 3909 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3687 3908 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3741 3909 [data2_2, data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 11 3908 [data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 3919 3909 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3903 3908 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 3759 3909 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 3679 3908 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 3710 3909 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 3720 3908 [data2_9, data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 39 3909 [data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3967 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 65 3967 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 301 3968 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 934 3967 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1450 3967 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 1527 3968 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 1713 3967 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 1934 3967 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 2520 3968 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 2994 3967 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 3271 3968 [data3_10, data3_11]

noncomputable def data5_0 : Block := childBatch 16 0 0 3615 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1095 3616 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 2179 3616 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 224 3616 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 1005 3616 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 2067 3616 [data4_6, data4_7, data4_8]
noncomputable def data5_6 : Block := childBatch 16 0 768 3616 [data4_8, data4_9]
noncomputable def data5_7 : Block := childBatch 16 0 1840 3616 [data4_9, data4_10]

noncomputable def data6_0 : Block := childBatch 16 0 0 3604 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1377 3604 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 429 3604 [data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 1566 3604 [data5_4, data5_5, data5_6]
noncomputable def data6_4 : Block := childBatch 16 0 858 3605 [data5_6, data5_7]

noncomputable def data7_0 : Block := childBatch 16 0 0 2769 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1213 2769 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 93 2769 [data6_3, data6_4]

noncomputable def data8_0 : Block := childBatch 16 0 0 3568 [data7_0, data7_1, data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 2024 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 973 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 238 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 86 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 12 [data12_0]

