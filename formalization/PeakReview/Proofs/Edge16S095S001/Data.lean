module

public import PeakReview.Proofs.Edge16S095.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 765 3871 [Edge16S095.data24_16, Edge16S095.data24_17]
noncomputable def data0_1 : Block := childBatch 16 0 897 3872 [Edge16S095.data24_17, Edge16S095.data24_18]
noncomputable def data0_2 : Block := childBatch 16 0 1082 3872 [Edge16S095.data24_18, Edge16S095.data24_19]
noncomputable def data0_3 : Block := childBatch 16 0 1214 3872 [Edge16S095.data24_19, Edge16S095.data24_20]
noncomputable def data0_4 : Block := childBatch 16 0 1162 3872 [Edge16S095.data24_20, Edge16S095.data24_21]
noncomputable def data0_5 : Block := childBatch 16 0 1200 3872 [Edge16S095.data24_21, Edge16S095.data24_22]
noncomputable def data0_6 : Block := childBatch 16 0 1170 3872 [Edge16S095.data24_22, Edge16S095.data24_23]
noncomputable def data0_7 : Block := childBatch 16 0 969 3872 [Edge16S095.data24_23, Edge16S095.data24_24]
noncomputable def data0_8 : Block := childBatch 16 0 1011 3872 [Edge16S095.data24_24, Edge16S095.data24_25]
noncomputable def data0_9 : Block := childBatch 16 0 1153 3872 [Edge16S095.data24_25, Edge16S095.data24_26]
noncomputable def data0_10 : Block := childBatch 16 0 1135 3872 [Edge16S095.data24_26, Edge16S095.data24_27]
noncomputable def data0_11 : Block := childBatch 16 0 1032 3872 [Edge16S095.data24_27, Edge16S095.data24_28]
noncomputable def data0_12 : Block := childBatch 16 0 1174 3872 [Edge16S095.data24_28, Edge16S095.data24_29]

noncomputable def data1_0 : Block := childBatch 16 0 0 4014 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 575 4015 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1121 4014 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1540 4015 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1852 4014 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1952 4015 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 1838 4015 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 1690 4014 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 1775 4015 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 2125 4014 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 2492 4015 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 2970 4015 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 4005 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1012 4005 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1989 4005 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2891 4006 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 3504 4005 [data1_4, data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 224 4005 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 414 4006 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 795 4005 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 1598 4005 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 2497 4006 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3844 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1185 3845 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 2375 3845 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 3350 3845 [data2_3, data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 209 3845 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 345 3845 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 886 3845 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 1979 3845 [data2_8, data2_9]

noncomputable def data4_0 : Block := childBatch 16 0 0 3671 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1203 3672 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 2596 3672 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 3230 3672 [data3_3, data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 379 3672 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 1172 3672 [data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 3731 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 86 3732 [data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 1476 3732 [data4_3, data4_4, data4_5]

noncomputable def data6_0 : Block := childBatch 16 0 0 3491 [data5_0, data5_1, data5_2]

noncomputable def data7_0 : Block := childBatch 16 0 0 695 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 51 [data7_0]

