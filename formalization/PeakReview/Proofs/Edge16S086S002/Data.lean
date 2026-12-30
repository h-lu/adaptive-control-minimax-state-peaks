module

public import PeakReview.Proofs.Edge16S086.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1464 3762 [Edge16S086.data21_25, Edge16S086.data21_26]
noncomputable def data0_1 : Block := childBatch 16 0 1415 3763 [Edge16S086.data21_26, Edge16S086.data21_27]
noncomputable def data0_2 : Block := childBatch 16 0 1301 3763 [Edge16S086.data21_27, Edge16S086.data21_28]
noncomputable def data0_3 : Block := childBatch 16 0 1188 3763 [Edge16S086.data21_28, Edge16S086.data21_29]
noncomputable def data0_4 : Block := childBatch 16 0 1122 3763 [Edge16S086.data21_29, Edge16S086.data21_30]
noncomputable def data0_5 : Block := childBatch 16 0 1203 3763 [Edge16S086.data21_30, Edge16S086.data21_31]
noncomputable def data0_6 : Block := childBatch 16 0 1380 3763 [Edge16S086.data21_31, Edge16S086.data21_32]
noncomputable def data0_7 : Block := childBatch 16 0 1708 3763 [Edge16S086.data21_32, Edge16S086.data21_33]
noncomputable def data0_8 : Block := childBatch 16 0 2174 3763 [Edge16S086.data21_33, Edge16S086.data21_34]
noncomputable def data0_9 : Block := childBatch 16 0 2618 3763 [Edge16S086.data21_34, Edge16S086.data21_35]
noncomputable def data0_10 : Block := childBatch 16 0 2950 3763 [Edge16S086.data21_35, Edge16S086.data21_36]
noncomputable def data0_11 : Block := childBatch 16 0 3239 3763 [Edge16S086.data21_36, Edge16S086.data21_37]

noncomputable def data1_0 : Block := childBatch 16 0 0 3724 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3724 3724 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3587 3724 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3461 3724 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3269 3724 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3063 3725 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2941 3724 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2927 3724 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3073 3724 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 3139 3724 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 3334 3724 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 3474 3725 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 4030 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 4030 4030 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3840 4030 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3649 4030 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3573 4030 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3532 4031 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 3502 4030 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 3557 4030 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 3487 4030 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 3682 4030 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 3777 4030 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 3792 4031 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3762 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3762 3762 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3096 3762 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 2437 3762 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 1754 3763 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 1121 3762 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 435 3762 [data2_5]
noncomputable def data3_7 : Block := childBatch 16 0 4197 3762 [data2_5, data2_6]
noncomputable def data3_8 : Block := childBatch 16 0 3700 3762 [data2_6, data2_7]
noncomputable def data3_9 : Block := childBatch 16 0 3153 3763 [data2_7, data2_8]
noncomputable def data3_10 : Block := childBatch 16 0 2585 3762 [data2_8, data2_9]
noncomputable def data3_11 : Block := childBatch 16 0 2029 3762 [data2_9, data2_10]
noncomputable def data3_12 : Block := childBatch 16 0 1438 3762 [data2_10, data2_11]
noncomputable def data3_13 : Block := childBatch 16 0 663 3763 [data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3772 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 397 3772 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 854 3773 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1290 3772 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1627 3773 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2015 3772 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 2600 3773 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 3045 3772 [data3_7, data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 85 3773 [data3_9, data3_10]
noncomputable def data4_9 : Block := childBatch 16 0 26 3772 [data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 3798 3773 [data3_10, data3_11]
noncomputable def data4_11 : Block := childBatch 16 0 3655 3772 [data3_11, data3_12]
noncomputable def data4_12 : Block := childBatch 16 0 3697 3773 [data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 3879 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1007 3879 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 1981 3879 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 111 3880 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 1200 3879 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 2364 3879 [data4_6, data4_7, data4_8]
noncomputable def data5_6 : Block := childBatch 16 0 512 3880 [data4_8, data4_9]
noncomputable def data5_7 : Block := childBatch 16 0 1030 3879 [data4_9, data4_10]
noncomputable def data5_8 : Block := childBatch 16 0 1625 3879 [data4_10, data4_11]
noncomputable def data5_9 : Block := childBatch 16 0 2438 3880 [data4_11, data4_12]

noncomputable def data6_0 : Block := childBatch 16 0 0 3972 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1832 3972 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 1649 3972 [data5_3, data5_4, data5_5, data5_6]
noncomputable def data6_3 : Block := childBatch 16 0 451 3972 [data5_6, data5_7, data5_8]
noncomputable def data6_4 : Block := childBatch 16 0 334 3973 [data5_8, data5_9]

noncomputable def data7_0 : Block := childBatch 16 0 0 2344 [data6_0, data6_1, data6_2, data6_3]
noncomputable def data7_1 : Block := childBatch 16 0 153 2345 [data6_3, data6_4]

noncomputable def data8_0 : Block := childBatch 16 0 0 461 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 85 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 9 [data9_0]

