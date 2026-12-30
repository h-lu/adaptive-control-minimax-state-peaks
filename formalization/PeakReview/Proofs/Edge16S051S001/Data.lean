module

public import PeakReview.Proofs.Edge16S051.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2580 3987 [Edge16S051.data24_8, Edge16S051.data24_9]
noncomputable def data0_1 : Block := childBatch 16 0 1318 3988 [Edge16S051.data24_9, Edge16S051.data24_10]
noncomputable def data0_2 : Block := childBatch 16 0 127 3988 [Edge16S051.data24_10]
noncomputable def data0_3 : Block := childBatch 16 0 4115 3988 [Edge16S051.data24_10, Edge16S051.data24_11]
noncomputable def data0_4 : Block := childBatch 16 0 2855 3988 [Edge16S051.data24_11, Edge16S051.data24_12]
noncomputable def data0_5 : Block := childBatch 16 0 1640 3988 [Edge16S051.data24_12, Edge16S051.data24_13]
noncomputable def data0_6 : Block := childBatch 16 0 484 3988 [Edge16S051.data24_13]
noncomputable def data0_7 : Block := childBatch 16 0 4472 3988 [Edge16S051.data24_13, Edge16S051.data24_14]
noncomputable def data0_8 : Block := childBatch 16 0 3327 3988 [Edge16S051.data24_14, Edge16S051.data24_15]
noncomputable def data0_9 : Block := childBatch 16 0 2135 3988 [Edge16S051.data24_15, Edge16S051.data24_16]
noncomputable def data0_10 : Block := childBatch 16 0 1010 3988 [Edge16S051.data24_16]

noncomputable def data1_0 : Block := childBatch 16 0 0 3902 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3902 3903 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 2890 3902 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 1900 3903 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 819 3902 [data0_3]
noncomputable def data1_5 : Block := childBatch 16 0 4721 3903 [data0_3, data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 3734 3903 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 2630 3902 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 1536 3903 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 512 3902 [data0_7]
noncomputable def data1_10 : Block := childBatch 16 0 4414 3903 [data0_7, data0_8]
noncomputable def data1_11 : Block := childBatch 16 0 3362 3902 [data0_8, data0_9]
noncomputable def data1_12 : Block := childBatch 16 0 2252 3903 [data0_9, data0_10]
noncomputable def data1_13 : Block := childBatch 16 0 1107 3903 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 4018 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 144 4019 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 141 4019 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 20 4019 [data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 4039 4019 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3914 4019 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 3648 4019 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 3453 4018 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 3231 4019 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 2949 4019 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 2597 4019 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 1994 4019 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 1539 4019 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 951 4019 [data1_12, data1_13]
noncomputable def data2_14 : Block := childBatch 16 0 292 4019 [data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3987 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 297 3988 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 610 3987 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 751 3988 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 723 3987 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 598 3988 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 460 3987 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 314 3988 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 316 3987 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 206 3988 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 25 3987 [data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 4012 3988 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 3823 3987 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 3814 3988 [data2_12, data2_13]
noncomputable def data3_14 : Block := childBatch 16 0 3816 3988 [data2_13, data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3989 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1608 3990 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 393 3990 [data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 1741 3989 [data3_4, data3_5, data3_6]
noncomputable def data4_4 : Block := childBatch 16 0 276 3990 [data3_6, data3_7]
noncomputable def data4_5 : Block := childBatch 16 0 1519 3990 [data3_7, data3_8]
noncomputable def data4_6 : Block := childBatch 16 0 2790 3989 [data3_8, data3_9, data3_10]
noncomputable def data4_7 : Block := childBatch 16 0 1109 3990 [data3_10, data3_11]
noncomputable def data4_8 : Block := childBatch 16 0 2307 3990 [data3_11, data3_12, data3_13]
noncomputable def data4_9 : Block := childBatch 16 0 1143 3990 [data3_13, data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3837 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 746 3838 [data4_2, data4_3, data4_4]
noncomputable def data5_2 : Block := childBatch 16 0 1201 3837 [data4_4, data4_5, data4_6, data4_7]
noncomputable def data5_3 : Block := childBatch 16 0 294 3838 [data4_7, data4_8, data4_9]

noncomputable def data6_0 : Block := childBatch 16 0 0 3421 [data5_0, data5_1, data5_2, data5_3]

noncomputable def data7_0 : Block := childBatch 16 0 0 484 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 66 [data7_0]

