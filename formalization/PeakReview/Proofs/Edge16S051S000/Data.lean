module

public import PeakReview.Proofs.Edge16S051.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3987 [Edge16S051.data24_0]
noncomputable def data0_1 : Block := childBatch 16 0 3987 3988 [Edge16S051.data24_0, Edge16S051.data24_1]
noncomputable def data0_2 : Block := childBatch 16 0 2553 3988 [Edge16S051.data24_1, Edge16S051.data24_2]
noncomputable def data0_3 : Block := childBatch 16 0 1310 3988 [Edge16S051.data24_2, Edge16S051.data24_3]
noncomputable def data0_4 : Block := childBatch 16 0 176 3988 [Edge16S051.data24_3]
noncomputable def data0_5 : Block := childBatch 16 0 4164 3988 [Edge16S051.data24_3, Edge16S051.data24_4]
noncomputable def data0_6 : Block := childBatch 16 0 3080 3988 [Edge16S051.data24_4, Edge16S051.data24_5]
noncomputable def data0_7 : Block := childBatch 16 0 2105 3988 [Edge16S051.data24_5, Edge16S051.data24_6]
noncomputable def data0_8 : Block := childBatch 16 0 1025 3988 [Edge16S051.data24_6]
noncomputable def data0_9 : Block := childBatch 16 0 5013 3988 [Edge16S051.data24_6, Edge16S051.data24_7]
noncomputable def data0_10 : Block := childBatch 16 0 3879 3988 [Edge16S051.data24_7, Edge16S051.data24_8]

noncomputable def data1_0 : Block := childBatch 16 0 0 4018 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 4018 4019 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3109 4018 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2147 4019 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1306 4019 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 690 4018 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 94 4019 [data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 4113 4018 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 3560 4019 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 3021 4019 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 2360 4018 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 1568 4019 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 899 4019 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3986 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3986 3986 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3645 3986 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3494 3987 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3411 3986 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3295 3986 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 3292 3987 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 3254 3986 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 3242 3986 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 3128 3987 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 3229 3986 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 3356 3986 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 3544 3987 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3994 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 514 3994 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 879 3995 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1228 3994 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 1581 3995 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 1865 3994 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 2252 3994 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 2560 3995 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 2588 3994 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 2704 3995 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 3027 3994 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 3379 3995 [data2_11, data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3727 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1786 3727 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 889 3727 [data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 2238 3727 [data3_4, data3_5, data3_6]
noncomputable def data4_4 : Block := childBatch 16 0 878 3727 [data3_6, data3_7]
noncomputable def data4_5 : Block := childBatch 16 0 1825 3727 [data3_7, data3_8, data3_9]
noncomputable def data4_6 : Block := childBatch 16 0 13 3727 [data3_9, data3_10]
noncomputable def data4_7 : Block := childBatch 16 0 1165 3727 [data3_10, data3_11]

noncomputable def data5_0 : Block := childBatch 16 0 0 3976 [data4_0, data4_1, data4_2, data4_3]
noncomputable def data5_1 : Block := childBatch 16 0 513 3976 [data4_3, data4_4, data4_5]
noncomputable def data5_2 : Block := childBatch 16 0 589 3976 [data4_5, data4_6, data4_7]

noncomputable def data6_0 : Block := childBatch 16 0 0 2017 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 870 2018 [data5_1, data5_2]

noncomputable def data7_0 : Block := childBatch 16 0 0 1001 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 155 [data7_0]

