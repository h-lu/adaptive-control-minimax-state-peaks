module

public import PeakReview.Proofs.Edge16S020.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1484 3751 [Edge16S020.data22_24, Edge16S020.data22_25]
noncomputable def data0_1 : Block := childBatch 16 0 1396 3751 [Edge16S020.data22_25, Edge16S020.data22_26]
noncomputable def data0_2 : Block := childBatch 16 0 1119 3751 [Edge16S020.data22_26, Edge16S020.data22_27]
noncomputable def data0_3 : Block := childBatch 16 0 911 3751 [Edge16S020.data22_27, Edge16S020.data22_28]
noncomputable def data0_4 : Block := childBatch 16 0 665 3751 [Edge16S020.data22_28, Edge16S020.data22_29]
noncomputable def data0_5 : Block := childBatch 16 0 533 3751 [Edge16S020.data22_29, Edge16S020.data22_30]
noncomputable def data0_6 : Block := childBatch 16 0 380 3752 [Edge16S020.data22_30, Edge16S020.data22_31]
noncomputable def data0_7 : Block := childBatch 16 0 218 3751 [Edge16S020.data22_31, Edge16S020.data22_32]
noncomputable def data0_8 : Block := childBatch 16 0 58 3751 [Edge16S020.data22_32]
noncomputable def data0_9 : Block := childBatch 16 0 3809 3751 [Edge16S020.data22_32, Edge16S020.data22_33]
noncomputable def data0_10 : Block := childBatch 16 0 3550 3751 [Edge16S020.data22_33, Edge16S020.data22_34]
noncomputable def data0_11 : Block := childBatch 16 0 3216 3751 [Edge16S020.data22_34, Edge16S020.data22_35]
noncomputable def data0_12 : Block := childBatch 16 0 2811 3752 [Edge16S020.data22_35, Edge16S020.data22_36]

noncomputable def data1_0 : Block := childBatch 16 0 0 3744 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 92 3744 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 133 3745 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 197 3744 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 199 3744 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 398 3745 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 556 3744 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 619 3745 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 684 3744 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 706 3744 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 592 3745 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 470 3744 [data0_11, data0_12]
noncomputable def data1_12 : Block := childBatch 16 0 192 3745 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 4011 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 79 4011 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 176 4011 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 342 4012 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 445 4011 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 495 4011 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 650 4012 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 814 4011 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 860 4011 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 868 4012 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 595 4011 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 408 4011 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 168 4012 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3782 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3782 3783 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3504 3782 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3193 3783 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2973 3782 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2779 3783 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2612 3782 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2467 3783 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 2202 3782 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 2032 3783 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1850 3782 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1526 3783 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 1145 3782 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 606 3783 [data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3739 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 778 3739 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1553 3739 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2363 3740 [data3_3, data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 537 3739 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 1397 3739 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 2149 3739 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 2984 3740 [data3_8, data3_9, data3_10]
noncomputable def data4_8 : Block := childBatch 16 0 829 3739 [data3_10, data3_11]
noncomputable def data4_9 : Block := childBatch 16 0 1624 3739 [data3_11, data3_12]
noncomputable def data4_10 : Block := childBatch 16 0 2367 3740 [data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3637 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1658 3638 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 1182 3637 [data4_3, data4_4, data4_5]
noncomputable def data5_3 : Block := childBatch 16 0 847 3638 [data4_5, data4_6, data4_7]
noncomputable def data5_4 : Block := childBatch 16 0 567 3637 [data4_7, data4_8, data4_9]
noncomputable def data5_5 : Block := childBatch 16 0 219 3638 [data4_9, data4_10]

noncomputable def data6_0 : Block := childBatch 16 0 0 2988 [data5_0, data5_1, data5_2, data5_3]
noncomputable def data6_1 : Block := childBatch 16 0 383 2988 [data5_3, data5_4, data5_5]

noncomputable def data7_0 : Block := childBatch 16 0 0 1157 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 114 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 3 [data8_0]

