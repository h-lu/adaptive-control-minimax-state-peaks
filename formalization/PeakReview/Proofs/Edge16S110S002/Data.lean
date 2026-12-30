module

public import PeakReview.Proofs.Edge16S110.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2015 3937 [Edge16S110.data19_23, Edge16S110.data19_24]
noncomputable def data0_1 : Block := childBatch 16 0 1536 3938 [Edge16S110.data19_24, Edge16S110.data19_25]
noncomputable def data0_2 : Block := childBatch 16 0 956 3938 [Edge16S110.data19_25, Edge16S110.data19_26]
noncomputable def data0_3 : Block := childBatch 16 0 232 3938 [Edge16S110.data19_26]
noncomputable def data0_4 : Block := childBatch 16 0 4170 3938 [Edge16S110.data19_26, Edge16S110.data19_27]
noncomputable def data0_5 : Block := childBatch 16 0 3547 3938 [Edge16S110.data19_27, Edge16S110.data19_28]
noncomputable def data0_6 : Block := childBatch 16 0 2736 3937 [Edge16S110.data19_28, Edge16S110.data19_29]
noncomputable def data0_7 : Block := childBatch 16 0 2167 3938 [Edge16S110.data19_29, Edge16S110.data19_30]
noncomputable def data0_8 : Block := childBatch 16 0 1603 3938 [Edge16S110.data19_30, Edge16S110.data19_31]
noncomputable def data0_9 : Block := childBatch 16 0 1001 3938 [Edge16S110.data19_31, Edge16S110.data19_32]
noncomputable def data0_10 : Block := childBatch 16 0 467 3938 [Edge16S110.data19_32]
noncomputable def data0_11 : Block := childBatch 16 0 4405 3938 [Edge16S110.data19_32, Edge16S110.data19_33]
noncomputable def data0_12 : Block := childBatch 16 0 3914 3938 [Edge16S110.data19_33, Edge16S110.data19_34]

noncomputable def data1_0 : Block := childBatch 16 0 0 3851 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 82 3852 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 126 3852 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 107 3852 [data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3959 3851 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3774 3852 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3652 3852 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 3563 3852 [data0_6, data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 8 3851 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 185 3852 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 224 3852 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 150 3852 [data0_11, data0_12]
noncomputable def data1_12 : Block := childBatch 16 0 80 3852 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 4000 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 278 4001 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 596 4000 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 786 4001 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1024 4000 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1384 4001 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1651 4001 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 1951 4000 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2353 4001 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2833 4000 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3280 4001 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 3527 4001 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3849 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3849 3849 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3669 3849 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3449 3849 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3201 3849 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2892 3849 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2493 3849 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2088 3849 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 1753 3849 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 1412 3849 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 956 3849 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 540 3849 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 266 3850 [data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3749 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3749 3750 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3607 3750 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 3444 3749 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 3090 3750 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 2756 3750 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 2323 3750 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 1890 3749 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 1644 3750 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 16 0 1623 3750 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 16 0 1339 3749 [data3_9, data3_10]
noncomputable def data4_11 : Block := childBatch 16 0 982 3750 [data3_10, data3_11]
noncomputable def data4_12 : Block := childBatch 16 0 642 3750 [data3_11, data3_12]
noncomputable def data4_13 : Block := childBatch 16 0 343 3750 [data3_12]

noncomputable def data5_0 : Block := childBatch 16 0 0 3880 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 330 3880 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 389 3880 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 388 3880 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 660 3881 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 742 3880 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 665 3880 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 667 3880 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 703 3880 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 779 3881 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 16 0 711 3880 [data4_10, data4_11]
noncomputable def data5_11 : Block := childBatch 16 0 512 3880 [data4_11, data4_12]
noncomputable def data5_12 : Block := childBatch 16 0 281 3880 [data4_12, data4_13]
noncomputable def data5_13 : Block := childBatch 16 0 147 3881 [data4_13]

noncomputable def data6_0 : Block := childBatch 16 0 0 3916 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 904 3917 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1550 3917 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 2263 3917 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 3098 3917 [data5_4, data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 16 0 512 3917 [data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 1108 3916 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 1542 3917 [data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 1975 3917 [data5_9, data5_10]
noncomputable def data6_9 : Block := childBatch 16 0 2392 3917 [data5_10, data5_11]
noncomputable def data6_10 : Block := childBatch 16 0 2818 3917 [data5_11, data5_12]
noncomputable def data6_11 : Block := childBatch 16 0 3204 3917 [data5_12, data5_13]

noncomputable def data7_0 : Block := childBatch 16 0 0 3906 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1492 3906 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 895 3906 [data6_3, data6_4, data6_5]
noncomputable def data7_3 : Block := childBatch 16 0 77 3906 [data6_5, data6_6]
noncomputable def data7_4 : Block := childBatch 16 0 1262 3906 [data6_6, data6_7]
noncomputable def data7_5 : Block := childBatch 16 0 2397 3906 [data6_7, data6_8, data6_9]
noncomputable def data7_6 : Block := childBatch 16 0 727 3906 [data6_9, data6_10]
noncomputable def data7_7 : Block := childBatch 16 0 1975 3906 [data6_10, data6_11]

noncomputable def data8_0 : Block := childBatch 16 0 0 3414 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1638 3415 [data7_1, data7_2, data7_3]
noncomputable def data8_2 : Block := childBatch 16 0 780 3415 [data7_3, data7_4, data7_5]
noncomputable def data8_3 : Block := childBatch 16 0 1 3415 [data7_5, data7_6]
noncomputable def data8_4 : Block := childBatch 16 0 1234 3415 [data7_6, data7_7]

noncomputable def data9_0 : Block := childBatch 16 0 0 3190 [data8_0, data8_1, data8_2]
noncomputable def data9_1 : Block := childBatch 16 0 696 3190 [data8_2, data8_3, data8_4]

noncomputable def data10_0 : Block := childBatch 16 0 0 1731 [data9_0, data9_1]

noncomputable def data11_0 : Block := childBatch 16 0 0 415 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 48 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 9 [data12_0]

noncomputable def data14_0 : Block := childBatch 16 0 0 4 [data13_0]

