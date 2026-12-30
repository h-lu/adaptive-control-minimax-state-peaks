module

public import PeakReview.Proofs.Edge16S104.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2775 3741 [Edge16S104.data19_33, Edge16S104.data19_34]
noncomputable def data0_1 : Block := childBatch 16 0 2017 3741 [Edge16S104.data19_34, Edge16S104.data19_35]
noncomputable def data0_2 : Block := childBatch 16 0 1084 3741 [Edge16S104.data19_35, Edge16S104.data19_36]
noncomputable def data0_3 : Block := childBatch 16 0 242 3741 [Edge16S104.data19_36]
noncomputable def data0_4 : Block := childBatch 16 0 3983 3742 [Edge16S104.data19_36, Edge16S104.data19_37]
noncomputable def data0_5 : Block := childBatch 16 0 3227 3741 [Edge16S104.data19_37, Edge16S104.data19_38]
noncomputable def data0_6 : Block := childBatch 16 0 2524 3741 [Edge16S104.data19_38, Edge16S104.data19_39]
noncomputable def data0_7 : Block := childBatch 16 0 1733 3741 [Edge16S104.data19_39, Edge16S104.data19_40]
noncomputable def data0_8 : Block := childBatch 16 0 800 3742 [Edge16S104.data19_40]
noncomputable def data0_9 : Block := childBatch 16 0 4542 3741 [Edge16S104.data19_40, Edge16S104.data19_41]
noncomputable def data0_10 : Block := childBatch 16 0 3658 3741 [Edge16S104.data19_41, Edge16S104.data19_42]
noncomputable def data0_11 : Block := childBatch 16 0 2631 3741 [Edge16S104.data19_42, Edge16S104.data19_43]
noncomputable def data0_12 : Block := childBatch 16 0 1550 3742 [Edge16S104.data19_43, Edge16S104.data19_44]

noncomputable def data1_0 : Block := childBatch 16 0 0 3924 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 71 3924 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 127 3924 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 132 3925 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 320 3924 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 589 3924 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 826 3925 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 976 3924 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 888 3924 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 721 3925 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 514 3924 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 341 3924 [data0_11, data0_12]
noncomputable def data1_12 : Block := childBatch 16 0 145 3925 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3920 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 77 3920 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 279 3921 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 374 3920 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 562 3920 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 711 3921 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 959 3920 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 1023 3921 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 863 3920 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 717 3920 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 496 3921 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 304 3920 [data1_11, data1_12]
noncomputable def data2_12 : Block := childBatch 16 0 72 3921 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3803 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3803 3803 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3539 3803 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3373 3803 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3128 3803 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 2976 3803 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 2800 3803 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2621 3803 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 2348 3803 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 2074 3803 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 1730 3803 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1343 3803 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 981 3803 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 510 3803 [data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3943 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 173 3943 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 361 3944 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 476 3943 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 597 3943 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 865 3944 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 920 3943 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 968 3943 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 970 3944 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 835 3943 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 688 3943 [data3_10, data3_11]
noncomputable def data4_11 : Block := childBatch 16 0 565 3944 [data3_11, data3_12]
noncomputable def data4_12 : Block := childBatch 16 0 413 3943 [data3_12, data3_13]
noncomputable def data4_13 : Block := childBatch 16 0 270 3944 [data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3775 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 3775 3775 [data4_0, data4_1]
noncomputable def data5_2 : Block := childBatch 16 0 3718 3776 [data4_1, data4_2]
noncomputable def data5_3 : Block := childBatch 16 0 3580 3775 [data4_2, data4_3]
noncomputable def data5_4 : Block := childBatch 16 0 3467 3776 [data4_3, data4_4]
noncomputable def data5_5 : Block := childBatch 16 0 3396 3775 [data4_4, data4_5]
noncomputable def data5_6 : Block := childBatch 16 0 3350 3776 [data4_5, data4_6]
noncomputable def data5_7 : Block := childBatch 16 0 3225 3775 [data4_6, data4_7]
noncomputable def data5_8 : Block := childBatch 16 0 2899 3776 [data4_7, data4_8]
noncomputable def data5_9 : Block := childBatch 16 0 2581 3775 [data4_8, data4_9]
noncomputable def data5_10 : Block := childBatch 16 0 2325 3776 [data4_9, data4_10]
noncomputable def data5_11 : Block := childBatch 16 0 1865 3775 [data4_10, data4_11]
noncomputable def data5_12 : Block := childBatch 16 0 1274 3776 [data4_11, data4_12]
noncomputable def data5_13 : Block := childBatch 16 0 715 3775 [data4_12, data4_13]
noncomputable def data5_14 : Block := childBatch 16 0 256 3776 [data4_13]

noncomputable def data6_0 : Block := childBatch 16 0 0 3814 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 659 3815 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1133 3814 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 1584 3815 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 2259 3815 [data5_4, data5_5]
noncomputable def data6_5 : Block := childBatch 16 0 3007 3814 [data5_5, data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 441 3815 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 847 3814 [data5_8, data5_9]
noncomputable def data6_8 : Block := childBatch 16 0 1311 3815 [data5_9, data5_10]
noncomputable def data6_9 : Block := childBatch 16 0 1815 3815 [data5_10, data5_11]
noncomputable def data6_10 : Block := childBatch 16 0 2339 3814 [data5_11, data5_12]
noncomputable def data6_11 : Block := childBatch 16 0 2858 3815 [data5_12, data5_13]
noncomputable def data6_12 : Block := childBatch 16 0 3252 3815 [data5_13, data5_14]

noncomputable def data7_0 : Block := childBatch 16 0 0 3936 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1175 3937 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 10 3937 [data6_3, data6_4]
noncomputable def data7_3 : Block := childBatch 16 0 1517 3936 [data6_4, data6_5, data6_6]
noncomputable def data7_4 : Block := childBatch 16 0 259 3937 [data6_6, data6_7]
noncomputable def data7_5 : Block := childBatch 16 0 1437 3937 [data6_7, data6_8]
noncomputable def data7_6 : Block := childBatch 16 0 2549 3936 [data6_8, data6_9, data6_10]
noncomputable def data7_7 : Block := childBatch 16 0 772 3937 [data6_10, data6_11]
noncomputable def data7_8 : Block := childBatch 16 0 1903 3937 [data6_11, data6_12]

noncomputable def data8_0 : Block := childBatch 16 0 0 3939 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1282 3939 [data7_1, data7_2, data7_3]
noncomputable def data8_2 : Block := childBatch 16 0 484 3940 [data7_3, data7_4]
noncomputable def data8_3 : Block := childBatch 16 0 1969 3939 [data7_4, data7_5, data7_6]
noncomputable def data8_4 : Block := childBatch 16 0 311 3939 [data7_6, data7_7]
noncomputable def data8_5 : Block := childBatch 16 0 1349 3940 [data7_7, data7_8]

noncomputable def data9_0 : Block := childBatch 16 0 0 3065 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 665 3065 [data8_1, data8_2, data8_3]
noncomputable def data9_2 : Block := childBatch 16 0 352 3065 [data8_3, data8_4]
noncomputable def data9_3 : Block := childBatch 16 0 1316 3065 [data8_4, data8_5]

noncomputable def data10_0 : Block := childBatch 16 0 0 3103 [data9_0, data9_1, data9_2, data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 434 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 84 [data11_0]

noncomputable def data13_0 : Block := childBatch 16 0 0 8 [data12_0]

