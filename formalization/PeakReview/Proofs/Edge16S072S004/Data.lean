module

public import PeakReview.Proofs.Edge16S072.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1621 4025 [Edge16S072.data20_53, Edge16S072.data20_54]
noncomputable def data0_1 : Block := childBatch 16 0 1749 4025 [Edge16S072.data20_54, Edge16S072.data20_55]
noncomputable def data0_2 : Block := childBatch 16 0 1595 4025 [Edge16S072.data20_55, Edge16S072.data20_56]
noncomputable def data0_3 : Block := childBatch 16 0 1571 4026 [Edge16S072.data20_56, Edge16S072.data20_57]
noncomputable def data0_4 : Block := childBatch 16 0 1568 4025 [Edge16S072.data20_57, Edge16S072.data20_58]
noncomputable def data0_5 : Block := childBatch 16 0 1673 4025 [Edge16S072.data20_58, Edge16S072.data20_59]
noncomputable def data0_6 : Block := childBatch 16 0 1842 4025 [Edge16S072.data20_59, Edge16S072.data20_60]
noncomputable def data0_7 : Block := childBatch 16 0 1880 4026 [Edge16S072.data20_60, Edge16S072.data20_61]
noncomputable def data0_8 : Block := childBatch 16 0 1919 4025 [Edge16S072.data20_61, Edge16S072.data20_62]
noncomputable def data0_9 : Block := childBatch 16 0 1944 4025 [Edge16S072.data20_62, Edge16S072.data20_63]
noncomputable def data0_10 : Block := childBatch 16 0 1921 4025 [Edge16S072.data20_63, Edge16S072.data20_64]
noncomputable def data0_11 : Block := childBatch 16 0 1829 4026 [Edge16S072.data20_64, Edge16S072.data20_65]

noncomputable def data1_0 : Block := childBatch 16 0 0 3829 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3829 3830 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3566 3830 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3194 3830 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2905 3830 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2620 3830 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2361 3829 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2028 3830 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1625 3830 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1253 3830 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 979 3830 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 722 3830 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 356 3830 [data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3773 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3773 3773 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3490 3773 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3208 3773 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2970 3773 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2820 3773 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2695 3773 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2321 3773 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1929 3773 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1513 3773 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1182 3773 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 913 3773 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 603 3773 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 288 3773 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3865 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3865 3865 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3502 3866 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3302 3865 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2933 3866 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2828 3865 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2810 3865 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2772 3866 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 2475 3865 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 2124 3866 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1773 3865 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1455 3865 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 1137 3866 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 860 3865 [data2_12, data2_13]
noncomputable def data3_14 : Block := childBatch 16 0 444 3866 [data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3799 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3799 3799 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3488 3799 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 3115 3799 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 2849 3799 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 2402 3799 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 2071 3799 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 1712 3799 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 1367 3799 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 16 0 955 3799 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 16 0 264 3799 [data3_9]
noncomputable def data4_11 : Block := childBatch 16 0 4063 3799 [data3_9, data3_10]
noncomputable def data4_12 : Block := childBatch 16 0 3273 3799 [data3_10, data3_11]
noncomputable def data4_13 : Block := childBatch 16 0 2469 3799 [data3_11, data3_12]
noncomputable def data4_14 : Block := childBatch 16 0 1864 3799 [data3_12, data3_13]
noncomputable def data4_15 : Block := childBatch 16 0 1253 3799 [data3_13, data3_14]
noncomputable def data4_16 : Block := childBatch 16 0 650 3799 [data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3972 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 819 3973 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 1509 3972 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 2257 3973 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 3000 3973 [data4_4, data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 556 3972 [data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 16 0 1243 3973 [data4_7, data4_8]
noncomputable def data5_7 : Block := childBatch 16 0 1867 3972 [data4_8, data4_9]
noncomputable def data5_8 : Block := childBatch 16 0 2256 3973 [data4_9, data4_10]
noncomputable def data5_9 : Block := childBatch 16 0 2501 3973 [data4_10, data4_11]
noncomputable def data5_10 : Block := childBatch 16 0 2750 3972 [data4_11, data4_12]
noncomputable def data5_11 : Block := childBatch 16 0 2969 3973 [data4_12, data4_13]
noncomputable def data5_12 : Block := childBatch 16 0 3072 3972 [data4_13, data4_14]
noncomputable def data5_13 : Block := childBatch 16 0 3209 3973 [data4_14, data4_15]
noncomputable def data5_14 : Block := childBatch 16 0 3333 3973 [data4_15, data4_16]

noncomputable def data6_0 : Block := childBatch 16 0 0 3936 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 875 3937 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1627 3936 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 2700 3937 [data5_3, data5_4, data5_5]
noncomputable def data6_4 : Block := childBatch 16 0 792 3937 [data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 16 0 1722 3936 [data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 2477 3937 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 3010 3936 [data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 3304 3937 [data5_9, data5_10]
noncomputable def data6_9 : Block := childBatch 16 0 3545 3937 [data5_10, data5_11]
noncomputable def data6_10 : Block := childBatch 16 0 3640 3936 [data5_11, data5_12]
noncomputable def data6_11 : Block := childBatch 16 0 3736 3937 [data5_12, data5_13]
noncomputable def data6_12 : Block := childBatch 16 0 3797 3937 [data5_13, data5_14]

noncomputable def data7_0 : Block := childBatch 16 0 0 3658 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1394 3659 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 289 3658 [data6_3, data6_4]
noncomputable def data7_3 : Block := childBatch 16 0 1476 3659 [data6_4, data6_5, data6_6]
noncomputable def data7_4 : Block := childBatch 16 0 442 3658 [data6_6, data6_7]
noncomputable def data7_5 : Block := childBatch 16 0 1873 3659 [data6_7, data6_8, data6_9]
noncomputable def data7_6 : Block := childBatch 16 0 459 3658 [data6_9, data6_10]
noncomputable def data7_7 : Block := childBatch 16 0 1429 3659 [data6_10, data6_11]
noncomputable def data7_8 : Block := childBatch 16 0 2355 3659 [data6_11, data6_12]

noncomputable def data8_0 : Block := childBatch 16 0 0 3535 [data7_0, data7_1, data7_2]
noncomputable def data8_1 : Block := childBatch 16 0 190 3535 [data7_2, data7_3, data7_4]
noncomputable def data8_2 : Block := childBatch 16 0 242 3535 [data7_4, data7_5]
noncomputable def data8_3 : Block := childBatch 16 0 1955 3535 [data7_5, data7_6, data7_7]
noncomputable def data8_4 : Block := childBatch 16 0 1117 3535 [data7_7, data7_8]

noncomputable def data9_0 : Block := childBatch 16 0 0 3765 [data8_0, data8_1, data8_2]
noncomputable def data9_1 : Block := childBatch 16 0 404 3765 [data8_2, data8_3]
noncomputable def data9_2 : Block := childBatch 16 0 2110 3766 [data8_3, data8_4]

noncomputable def data10_0 : Block := childBatch 16 0 0 3270 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 1732 3270 [data9_1, data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3403 [data10_0, data10_1]

noncomputable def data12_0 : Block := childBatch 16 0 0 1205 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 433 [data12_0]

noncomputable def data14_0 : Block := childBatch 16 0 0 33 [data13_0]

