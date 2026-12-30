module

public import PeakReview.Proofs.Edge16S069.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 867 4001 [Edge16S069.data22_25, Edge16S069.data22_26]
noncomputable def data0_1 : Block := childBatch 16 0 586 4002 [Edge16S069.data22_26, Edge16S069.data22_27]
noncomputable def data0_2 : Block := childBatch 16 0 465 4001 [Edge16S069.data22_27, Edge16S069.data22_28]
noncomputable def data0_3 : Block := childBatch 16 0 151 4002 [Edge16S069.data22_28]
noncomputable def data0_4 : Block := childBatch 16 0 4153 4002 [Edge16S069.data22_28, Edge16S069.data22_29]
noncomputable def data0_5 : Block := childBatch 16 0 3733 4001 [Edge16S069.data22_29, Edge16S069.data22_30]
noncomputable def data0_6 : Block := childBatch 16 0 3365 4002 [Edge16S069.data22_30, Edge16S069.data22_31]
noncomputable def data0_7 : Block := childBatch 16 0 3158 4002 [Edge16S069.data22_31, Edge16S069.data22_32]
noncomputable def data0_8 : Block := childBatch 16 0 2863 4001 [Edge16S069.data22_32, Edge16S069.data22_33]
noncomputable def data0_9 : Block := childBatch 16 0 2735 4002 [Edge16S069.data22_33, Edge16S069.data22_34]
noncomputable def data0_10 : Block := childBatch 16 0 2645 4002 [Edge16S069.data22_34, Edge16S069.data22_35]

noncomputable def data1_0 : Block := childBatch 16 0 0 3811 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3811 3811 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3207 3811 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2445 3811 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1643 3811 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 583 3811 [data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 4394 3811 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 3363 3811 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 2587 3811 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 1767 3811 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 1239 3811 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 844 3811 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 453 3812 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3799 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3799 3800 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3077 3799 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2387 3800 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 1731 3799 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 975 3800 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 81 3799 [data1_5]
noncomputable def data2_7 : Block := childBatch 16 0 3880 3800 [data1_5, data1_6]
noncomputable def data2_8 : Block := childBatch 16 0 2919 3799 [data1_6, data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 2341 3800 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 1774 3799 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 1361 3800 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 975 3799 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 641 3800 [data1_11, data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 382 3800 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3994 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 432 3995 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 777 3995 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1084 3995 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1388 3995 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 1494 3995 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 1506 3995 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 1340 3994 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 1317 3995 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 1321 3995 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 1590 3995 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 1959 3995 [data2_11, data2_12]
noncomputable def data3_12 : Block := childBatch 16 0 2536 3995 [data2_12, data2_13]
noncomputable def data3_13 : Block := childBatch 16 0 3014 3995 [data2_13, data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3952 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 947 3952 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1676 3953 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2540 3952 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 3214 3952 [data3_4, data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 166 3953 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 424 3952 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 764 3952 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 1231 3953 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 1760 3952 [data3_10, data3_11]
noncomputable def data4_10 : Block := childBatch 16 0 2320 3952 [data3_11, data3_12]
noncomputable def data4_11 : Block := childBatch 16 0 2791 3953 [data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3820 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1688 3820 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 435 3820 [data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 1665 3821 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 2719 3820 [data4_5, data4_6, data4_7]
noncomputable def data5_5 : Block := childBatch 16 0 682 3820 [data4_7, data4_8]
noncomputable def data5_6 : Block := childBatch 16 0 1616 3820 [data4_8, data4_9, data4_10]
noncomputable def data5_7 : Block := childBatch 16 0 728 3821 [data4_10, data4_11]

noncomputable def data6_0 : Block := childBatch 16 0 0 3760 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1812 3760 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 636 3760 [data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 1829 3760 [data5_4, data5_5, data5_6]
noncomputable def data6_4 : Block := childBatch 16 0 722 3760 [data5_6, data5_7]

noncomputable def data7_0 : Block := childBatch 16 0 0 3708 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1952 3709 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 706 3709 [data6_3, data6_4]

noncomputable def data8_0 : Block := childBatch 16 0 0 2929 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1279 2929 [data7_1, data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 1959 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 1115 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 531 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 4 [data11_0]

