module

public import PeakReview.Proofs.Edge16S069.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3869 4001 [Edge16S069.data22_45, Edge16S069.data22_46]
noncomputable def data0_1 : Block := childBatch 16 0 3591 4002 [Edge16S069.data22_46, Edge16S069.data22_47]
noncomputable def data0_2 : Block := childBatch 16 0 3186 4001 [Edge16S069.data22_47, Edge16S069.data22_48]
noncomputable def data0_3 : Block := childBatch 16 0 2755 4002 [Edge16S069.data22_48, Edge16S069.data22_49]
noncomputable def data0_4 : Block := childBatch 16 0 2326 4002 [Edge16S069.data22_49, Edge16S069.data22_50]
noncomputable def data0_5 : Block := childBatch 16 0 2035 4001 [Edge16S069.data22_50, Edge16S069.data22_51]
noncomputable def data0_6 : Block := childBatch 16 0 1889 4002 [Edge16S069.data22_51, Edge16S069.data22_52]
noncomputable def data0_7 : Block := childBatch 16 0 1687 4002 [Edge16S069.data22_52, Edge16S069.data22_53]
noncomputable def data0_8 : Block := childBatch 16 0 1296 4001 [Edge16S069.data22_53, Edge16S069.data22_54]
noncomputable def data0_9 : Block := childBatch 16 0 870 4002 [Edge16S069.data22_54, Edge16S069.data22_55]
noncomputable def data0_10 : Block := childBatch 16 0 369 4002 [Edge16S069.data22_55]

noncomputable def data1_0 : Block := childBatch 16 0 0 3980 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3980 3981 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3104 3981 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2234 3981 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1259 3981 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 426 3981 [data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 4407 3980 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 3671 3981 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 3204 3981 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 2691 3981 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 2155 3981 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 1615 3981 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 900 3981 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3935 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3935 3935 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 2952 3936 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 1903 3935 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 838 3936 [data1_3]
noncomputable def data2_5 : Block := childBatch 16 0 4774 3935 [data1_3, data1_4]
noncomputable def data2_6 : Block := childBatch 16 0 3517 3936 [data1_4, data1_5]
noncomputable def data2_7 : Block := childBatch 16 0 2189 3935 [data1_5, data1_6]
noncomputable def data2_8 : Block := childBatch 16 0 798 3936 [data1_6]
noncomputable def data2_9 : Block := childBatch 16 0 4734 3935 [data1_6, data1_7]
noncomputable def data2_10 : Block := childBatch 16 0 3584 3936 [data1_7, data1_8]
noncomputable def data2_11 : Block := childBatch 16 0 2499 3935 [data1_8, data1_9]
noncomputable def data2_12 : Block := childBatch 16 0 1375 3936 [data1_9, data1_10]
noncomputable def data2_13 : Block := childBatch 16 0 186 3935 [data1_10]
noncomputable def data2_14 : Block := childBatch 16 0 4121 3936 [data1_10, data1_11]
noncomputable def data2_15 : Block := childBatch 16 0 2879 3935 [data1_11, data1_12]
noncomputable def data2_16 : Block := childBatch 16 0 1405 3936 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3998 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3998 3998 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3693 3998 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3296 3998 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2705 3998 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 1971 3998 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 1107 3999 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 371 3998 [data2_6]
noncomputable def data3_8 : Block := childBatch 16 0 4369 3998 [data2_6, data2_7]
noncomputable def data3_9 : Block := childBatch 16 0 3595 3998 [data2_7, data2_8]
noncomputable def data3_10 : Block := childBatch 16 0 2825 3998 [data2_8, data2_9]
noncomputable def data3_11 : Block := childBatch 16 0 2283 3998 [data2_9, data2_10]
noncomputable def data3_12 : Block := childBatch 16 0 1696 3998 [data2_10, data2_11]
noncomputable def data3_13 : Block := childBatch 16 0 1143 3999 [data2_11, data2_12]
noncomputable def data3_14 : Block := childBatch 16 0 557 3998 [data2_12]
noncomputable def data3_15 : Block := childBatch 16 0 4555 3998 [data2_12, data2_13]
noncomputable def data3_16 : Block := childBatch 16 0 3851 3998 [data2_13, data2_14]
noncomputable def data3_17 : Block := childBatch 16 0 3110 3998 [data2_14, data2_15]
noncomputable def data3_18 : Block := childBatch 16 0 2125 3998 [data2_15, data2_16]
noncomputable def data3_19 : Block := childBatch 16 0 1098 3999 [data2_16]

noncomputable def data4_0 : Block := childBatch 16 0 0 3995 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 223 3995 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 400 3995 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 655 3995 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 851 3995 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 1013 3995 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 1006 3995 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 1087 3995 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 1086 3995 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 1079 3995 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 1078 3995 [data3_10, data3_11]
noncomputable def data4_11 : Block := childBatch 16 0 1154 3995 [data3_11, data3_12]
noncomputable def data4_12 : Block := childBatch 16 0 1337 3995 [data3_12, data3_13]
noncomputable def data4_13 : Block := childBatch 16 0 1648 3995 [data3_13, data3_14]
noncomputable def data4_14 : Block := childBatch 16 0 1841 3995 [data3_14, data3_15]
noncomputable def data4_15 : Block := childBatch 16 0 1878 3995 [data3_15, data3_16]
noncomputable def data4_16 : Block := childBatch 16 0 1884 3995 [data3_16, data3_17]
noncomputable def data4_17 : Block := childBatch 16 0 1652 3995 [data3_17, data3_18]
noncomputable def data4_18 : Block := childBatch 16 0 1302 3995 [data3_18, data3_19]
noncomputable def data4_19 : Block := childBatch 16 0 795 3995 [data3_19]

noncomputable def data5_0 : Block := childBatch 16 0 0 3931 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1396 3932 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 242 3931 [data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 1571 3932 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 2765 3931 [data4_5, data4_6, data4_7]
noncomputable def data5_5 : Block := childBatch 16 0 890 3932 [data4_7, data4_8]
noncomputable def data5_6 : Block := childBatch 16 0 1991 3931 [data4_8, data4_9, data4_10]
noncomputable def data5_7 : Block := childBatch 16 0 399 3932 [data4_10, data4_11]
noncomputable def data5_8 : Block := childBatch 16 0 1532 3931 [data4_11, data4_12]
noncomputable def data5_9 : Block := childBatch 16 0 2633 3932 [data4_12, data4_13, data4_14]
noncomputable def data5_10 : Block := childBatch 16 0 866 3931 [data4_14, data4_15]
noncomputable def data5_11 : Block := childBatch 16 0 1735 3932 [data4_15, data4_16]
noncomputable def data5_12 : Block := childBatch 16 0 2563 3931 [data4_16, data4_17]
noncomputable def data5_13 : Block := childBatch 16 0 3153 3932 [data4_17, data4_18]
noncomputable def data5_14 : Block := childBatch 16 0 3544 3932 [data4_18, data4_19]

noncomputable def data6_0 : Block := childBatch 16 0 0 3815 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 303 3816 [data5_2, data5_3, data5_4]
noncomputable def data6_2 : Block := childBatch 16 0 660 3816 [data5_4, data5_5, data5_6]
noncomputable def data6_3 : Block := childBatch 16 0 310 3816 [data5_6, data5_7, data5_8]
noncomputable def data6_4 : Block := childBatch 16 0 269 3816 [data5_8, data5_9, data5_10]
noncomputable def data6_5 : Block := childBatch 16 0 605 3816 [data5_10, data5_11, data5_12]
noncomputable def data6_6 : Block := childBatch 16 0 1125 3816 [data5_12, data5_13, data5_14]

noncomputable def data7_0 : Block := childBatch 16 0 0 3303 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 355 3304 [data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 1561 3304 [data6_3, data6_4, data6_5]
noncomputable def data7_3 : Block := childBatch 16 0 647 3304 [data6_5, data6_6]

noncomputable def data8_0 : Block := childBatch 16 0 0 3577 [data7_0, data7_1, data7_2]
noncomputable def data8_1 : Block := childBatch 16 0 253 3578 [data7_2, data7_3]

noncomputable def data9_0 : Block := childBatch 16 0 0 2364 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 652 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 148 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 25 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 1 [data12_0]

