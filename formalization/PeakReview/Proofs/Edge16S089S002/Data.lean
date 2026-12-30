module

public import PeakReview.Proofs.Edge16S089.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2099 3847 [Edge16S089.data22_23, Edge16S089.data22_24]
noncomputable def data0_1 : Block := childBatch 16 0 2201 3847 [Edge16S089.data22_24, Edge16S089.data22_25]
noncomputable def data0_2 : Block := childBatch 16 0 2268 3847 [Edge16S089.data22_25, Edge16S089.data22_26]
noncomputable def data0_3 : Block := childBatch 16 0 2268 3847 [Edge16S089.data22_26, Edge16S089.data22_27]
noncomputable def data0_4 : Block := childBatch 16 0 2408 3847 [Edge16S089.data22_27, Edge16S089.data22_28]
noncomputable def data0_5 : Block := childBatch 16 0 2474 3847 [Edge16S089.data22_28, Edge16S089.data22_29]
noncomputable def data0_6 : Block := childBatch 16 0 2549 3847 [Edge16S089.data22_29, Edge16S089.data22_30]
noncomputable def data0_7 : Block := childBatch 16 0 2531 3847 [Edge16S089.data22_30, Edge16S089.data22_31]
noncomputable def data0_8 : Block := childBatch 16 0 2554 3847 [Edge16S089.data22_31, Edge16S089.data22_32]
noncomputable def data0_9 : Block := childBatch 16 0 2694 3847 [Edge16S089.data22_32, Edge16S089.data22_33]
noncomputable def data0_10 : Block := childBatch 16 0 3026 3848 [Edge16S089.data22_33, Edge16S089.data22_34]

noncomputable def data1_0 : Block := childBatch 16 0 0 4006 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 4006 4006 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3624 4006 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3293 4006 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3003 4006 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2760 4006 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2245 4006 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1700 4006 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1224 4006 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 749 4006 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 364 4006 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 239 4007 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3974 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3974 3975 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3789 3975 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3710 3974 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3627 3975 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3388 3975 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 3080 3974 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2690 3975 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 2326 3975 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1868 3974 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1333 3975 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 767 3975 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 434 3975 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 4008 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 417 4009 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 730 4009 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 962 4009 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1321 4008 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 1694 4009 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 1927 4009 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 2113 4009 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 2182 4008 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 2271 4009 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 2346 4009 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 2643 4009 [data2_11, data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3674 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 588 3675 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1026 3674 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1397 3675 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1826 3675 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2194 3674 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 2458 3675 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 2664 3675 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 2709 3674 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 2651 3675 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 2591 3675 [data3_10, data3_11]

noncomputable def data5_0 : Block := childBatch 16 0 0 3798 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1899 3799 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 1802 3799 [data4_3, data4_4, data4_5]
noncomputable def data5_3 : Block := childBatch 16 0 1405 3798 [data4_5, data4_6, data4_7]
noncomputable def data5_4 : Block := childBatch 16 0 251 3799 [data4_7, data4_8]
noncomputable def data5_5 : Block := childBatch 16 0 1499 3799 [data4_8, data4_9, data4_10]

noncomputable def data6_0 : Block := childBatch 16 0 0 3603 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 815 3603 [data5_2, data5_3, data5_4]
noncomputable def data6_2 : Block := childBatch 16 0 142 3603 [data5_4, data5_5]

noncomputable def data7_0 : Block := childBatch 16 0 0 2321 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1394 2321 [data6_1, data6_2]

noncomputable def data8_0 : Block := childBatch 16 0 0 2891 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 1559 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 473 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 198 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 60 [data11_0]

