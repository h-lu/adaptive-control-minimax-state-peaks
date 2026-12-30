module

public import PeakReview.Proofs.Edge16S110.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4288 3937 [Edge16S110.data19_11, Edge16S110.data19_12]
noncomputable def data0_1 : Block := childBatch 16 0 3470 3938 [Edge16S110.data19_12, Edge16S110.data19_13]
noncomputable def data0_2 : Block := childBatch 16 0 2848 3938 [Edge16S110.data19_13, Edge16S110.data19_14]
noncomputable def data0_3 : Block := childBatch 16 0 2261 3938 [Edge16S110.data19_14, Edge16S110.data19_15]
noncomputable def data0_4 : Block := childBatch 16 0 1895 3938 [Edge16S110.data19_15, Edge16S110.data19_16]
noncomputable def data0_5 : Block := childBatch 16 0 1543 3938 [Edge16S110.data19_16, Edge16S110.data19_17]
noncomputable def data0_6 : Block := childBatch 16 0 1108 3937 [Edge16S110.data19_17, Edge16S110.data19_18]
noncomputable def data0_7 : Block := childBatch 16 0 581 3938 [Edge16S110.data19_18, Edge16S110.data19_19]
noncomputable def data0_8 : Block := childBatch 16 0 113 3938 [Edge16S110.data19_19]
noncomputable def data0_9 : Block := childBatch 16 0 4051 3938 [Edge16S110.data19_19, Edge16S110.data19_20]
noncomputable def data0_10 : Block := childBatch 16 0 3584 3938 [Edge16S110.data19_20, Edge16S110.data19_21]
noncomputable def data0_11 : Block := childBatch 16 0 3013 3938 [Edge16S110.data19_21, Edge16S110.data19_22]
noncomputable def data0_12 : Block := childBatch 16 0 2550 3938 [Edge16S110.data19_22, Edge16S110.data19_23]

noncomputable def data1_0 : Block := childBatch 16 0 0 3741 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3741 3742 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3564 3742 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3555 3742 [data0_2, data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 159 3742 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 334 3742 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 442 3741 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 362 3742 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 252 3742 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 198 3742 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 106 3742 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 52 3742 [data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 3794 3742 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3819 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 94 3820 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 474 3819 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 837 3820 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1172 3819 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1483 3820 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1880 3819 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2284 3820 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2625 3819 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2862 3820 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3152 3819 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 3361 3820 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3797 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3797 3797 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3633 3797 [data2_1, data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 15 3797 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 130 3797 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 123 3797 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 79 3797 [data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 3876 3797 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 3708 3797 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 3713 3797 [data2_8, data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 49 3797 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 39 3798 [data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3865 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3865 3866 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3830 3865 [data3_1, data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 97 3866 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 207 3865 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 199 3866 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 222 3865 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 184 3866 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 161 3865 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 44 3866 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 62 3865 [data3_10, data3_11]
noncomputable def data4_11 : Block := childBatch 16 0 35 3866 [data3_11]

noncomputable def data5_0 : Block := childBatch 16 0 0 3863 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 3863 3863 [data4_0, data4_1]
noncomputable def data5_2 : Block := childBatch 16 0 3715 3863 [data4_1, data4_2]
noncomputable def data5_3 : Block := childBatch 16 0 3677 3863 [data4_2, data4_3]
noncomputable def data5_4 : Block := childBatch 16 0 3849 3863 [data4_3, data4_4]
noncomputable def data5_5 : Block := childBatch 16 0 3849 3864 [data4_4, data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 62 3863 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 135 3863 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 195 3863 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 238 3863 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 16 0 257 3863 [data4_10, data4_11]
noncomputable def data5_11 : Block := childBatch 16 0 136 3864 [data4_11]

noncomputable def data6_0 : Block := childBatch 16 0 0 3692 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 735 3693 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1502 3693 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 2242 3693 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 2906 3693 [data5_4, data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 16 0 133 3692 [data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 698 3693 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 1265 3693 [data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 1962 3693 [data5_9, data5_10]
noncomputable def data6_9 : Block := childBatch 16 0 2592 3693 [data5_10, data5_11]

noncomputable def data7_0 : Block := childBatch 16 0 0 3961 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 370 3962 [data6_2, data6_3, data6_4]
noncomputable def data7_2 : Block := childBatch 16 0 562 3962 [data6_4, data6_5, data6_6]
noncomputable def data7_3 : Block := childBatch 16 0 752 3962 [data6_6, data6_7, data6_8]
noncomputable def data7_4 : Block := childBatch 16 0 506 3962 [data6_8, data6_9]

noncomputable def data8_0 : Block := childBatch 16 0 0 3706 [data7_0, data7_1, data7_2]
noncomputable def data8_1 : Block := childBatch 16 0 1107 3707 [data7_2, data7_3, data7_4]

noncomputable def data9_0 : Block := childBatch 16 0 0 2317 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 530 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 171 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 31 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 20 [data12_0]

