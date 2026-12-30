module

public import PeakReview.Proofs.Edge16S106.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2380 3829 [Edge16S106.data25_45, Edge16S106.data25_46]
noncomputable def data0_1 : Block := childBatch 16 0 1176 3829 [Edge16S106.data25_46, Edge16S106.data25_47]
noncomputable def data0_2 : Block := childBatch 16 0 86 3829 [Edge16S106.data25_47]
noncomputable def data0_3 : Block := childBatch 16 0 3915 3830 [Edge16S106.data25_47, Edge16S106.data25_48]
noncomputable def data0_4 : Block := childBatch 16 0 2872 3829 [Edge16S106.data25_48, Edge16S106.data25_49]
noncomputable def data0_5 : Block := childBatch 16 0 1799 3829 [Edge16S106.data25_49, Edge16S106.data25_50]
noncomputable def data0_6 : Block := childBatch 16 0 654 3830 [Edge16S106.data25_50]
noncomputable def data0_7 : Block := childBatch 16 0 4484 3829 [Edge16S106.data25_50, Edge16S106.data25_51]
noncomputable def data0_8 : Block := childBatch 16 0 3454 3829 [Edge16S106.data25_51, Edge16S106.data25_52]
noncomputable def data0_9 : Block := childBatch 16 0 2483 3830 [Edge16S106.data25_52, Edge16S106.data25_53]
noncomputable def data0_10 : Block := childBatch 16 0 1396 3829 [Edge16S106.data25_53, Edge16S106.data25_54]
noncomputable def data0_11 : Block := childBatch 16 0 286 3829 [Edge16S106.data25_54]
noncomputable def data0_12 : Block := childBatch 16 0 4115 3830 [Edge16S106.data25_54, Edge16S106.data25_55]

noncomputable def data1_0 : Block := childBatch 16 0 0 3932 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3932 3932 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3778 3933 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3869 3932 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3796 3933 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3852 3932 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3816 3933 [data0_5, data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 70 3932 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 211 3933 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 437 3932 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 600 3933 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 606 3932 [data0_11, data0_12]
noncomputable def data1_12 : Block := childBatch 16 0 407 3933 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3943 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 13 3943 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 198 3943 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 465 3943 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 506 3943 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 732 3943 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1214 3943 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 1469 3943 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 1841 3943 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2334 3943 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 2921 3943 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 3486 3943 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3921 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1123 3922 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2060 3922 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 2919 3921 [data2_3, data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 862 3922 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 1907 3922 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 2791 3921 [data2_7, data2_8, data2_9]
noncomputable def data3_7 : Block := childBatch 16 0 722 3922 [data2_9, data2_10]
noncomputable def data3_8 : Block := childBatch 16 0 1868 3922 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3574 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1486 3574 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 407 3574 [data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 1580 3574 [data3_4, data3_5, data3_6]
noncomputable def data4_4 : Block := childBatch 16 0 17 3574 [data3_6, data3_7]
noncomputable def data4_5 : Block := childBatch 16 0 1158 3575 [data3_7, data3_8]

noncomputable def data5_0 : Block := childBatch 16 0 0 3468 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 117 3468 [data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 329 3468 [data4_4, data4_5]

noncomputable def data6_0 : Block := childBatch 16 0 0 3935 [data5_0, data5_1, data5_2]

noncomputable def data7_0 : Block := childBatch 16 0 0 1037 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 602 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 153 [data8_0]

