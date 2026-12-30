module

public import PeakReview.Proofs.Edge16S104.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2104 3741 [Edge16S104.data19_22, Edge16S104.data19_23]
noncomputable def data0_1 : Block := childBatch 16 0 1526 3741 [Edge16S104.data19_23, Edge16S104.data19_24]
noncomputable def data0_2 : Block := childBatch 16 0 922 3741 [Edge16S104.data19_24, Edge16S104.data19_25]
noncomputable def data0_3 : Block := childBatch 16 0 338 3741 [Edge16S104.data19_25]
noncomputable def data0_4 : Block := childBatch 16 0 4079 3742 [Edge16S104.data19_25, Edge16S104.data19_26]
noncomputable def data0_5 : Block := childBatch 16 0 3500 3741 [Edge16S104.data19_26, Edge16S104.data19_27]
noncomputable def data0_6 : Block := childBatch 16 0 2800 3741 [Edge16S104.data19_27, Edge16S104.data19_28]
noncomputable def data0_7 : Block := childBatch 16 0 2214 3741 [Edge16S104.data19_28, Edge16S104.data19_29]
noncomputable def data0_8 : Block := childBatch 16 0 1716 3742 [Edge16S104.data19_29, Edge16S104.data19_30]
noncomputable def data0_9 : Block := childBatch 16 0 1140 3741 [Edge16S104.data19_30, Edge16S104.data19_31]
noncomputable def data0_10 : Block := childBatch 16 0 468 3741 [Edge16S104.data19_31]
noncomputable def data0_11 : Block := childBatch 16 0 4209 3741 [Edge16S104.data19_31, Edge16S104.data19_32]
noncomputable def data0_12 : Block := childBatch 16 0 3525 3742 [Edge16S104.data19_32, Edge16S104.data19_33]

noncomputable def data1_0 : Block := childBatch 16 0 0 3841 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 241 3841 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 600 3841 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 888 3841 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1183 3841 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1561 3841 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 1894 3841 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2241 3841 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 2699 3841 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3066 3841 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3324 3841 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 3614 3841 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3867 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 289 3867 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 503 3867 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 971 3867 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1382 3867 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1705 3867 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2038 3867 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2252 3867 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2551 3867 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2908 3867 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3352 3867 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3817 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 34 3817 [data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3851 3817 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3762 3817 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3597 3817 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 3515 3818 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3487 3817 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 3409 3817 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 3433 3817 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 3546 3817 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 3650 3818 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 4006 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 520 4007 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 976 4007 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1299 4006 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1709 4007 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2091 4007 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 2316 4006 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 2599 4007 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 2953 4007 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 3384 4007 [data3_9, data3_10]

noncomputable def data5_0 : Block := childBatch 16 0 0 3764 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 262 3765 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 327 3764 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 389 3765 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 316 3764 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 179 3765 [data4_5]
noncomputable def data5_6 : Block := childBatch 16 0 3944 3764 [data4_5, data4_6]
noncomputable def data5_7 : Block := childBatch 16 0 3726 3765 [data4_6, data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 34 3764 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 49 3765 [data4_9]

noncomputable def data6_0 : Block := childBatch 16 0 0 3753 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 696 3753 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 1353 3753 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 2204 3753 [data5_3, data5_4, data5_5]
noncomputable def data6_4 : Block := childBatch 16 0 274 3753 [data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 16 0 1101 3753 [data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 1772 3753 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 2400 3754 [data5_8, data5_9]

noncomputable def data7_0 : Block := childBatch 16 0 0 4013 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1558 4014 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 721 4013 [data6_3, data6_4, data6_5]
noncomputable def data7_3 : Block := childBatch 16 0 225 4014 [data6_5, data6_6]
noncomputable def data7_4 : Block := childBatch 16 0 1534 4014 [data6_6, data6_7]

noncomputable def data8_0 : Block := childBatch 16 0 0 3653 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 778 3653 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 16 0 1809 3653 [data7_2, data7_3]
noncomputable def data8_3 : Block := childBatch 16 0 2590 3653 [data7_3, data7_4]

noncomputable def data9_0 : Block := childBatch 16 0 0 3820 [data8_0, data8_1, data8_2]
noncomputable def data9_1 : Block := childBatch 16 0 348 3820 [data8_2, data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 1244 [data9_0, data9_1]

noncomputable def data11_0 : Block := childBatch 16 0 0 50 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 2 [data11_0]

