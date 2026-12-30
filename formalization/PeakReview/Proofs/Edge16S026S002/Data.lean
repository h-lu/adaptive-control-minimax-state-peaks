module

public import PeakReview.Proofs.Edge16S026.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3813 3730 [Edge16S026.data24_20, Edge16S026.data24_21]
noncomputable def data0_1 : Block := childBatch 16 0 2866 3730 [Edge16S026.data24_21, Edge16S026.data24_22]
noncomputable def data0_2 : Block := childBatch 16 0 1964 3731 [Edge16S026.data24_22, Edge16S026.data24_23]
noncomputable def data0_3 : Block := childBatch 16 0 1088 3730 [Edge16S026.data24_23]
noncomputable def data0_4 : Block := childBatch 16 0 4818 3730 [Edge16S026.data24_23, Edge16S026.data24_24]
noncomputable def data0_5 : Block := childBatch 16 0 3709 3731 [Edge16S026.data24_24, Edge16S026.data24_25]
noncomputable def data0_6 : Block := childBatch 16 0 2668 3730 [Edge16S026.data24_25, Edge16S026.data24_26]
noncomputable def data0_7 : Block := childBatch 16 0 1530 3730 [Edge16S026.data24_26, Edge16S026.data24_27]
noncomputable def data0_8 : Block := childBatch 16 0 444 3731 [Edge16S026.data24_27]
noncomputable def data0_9 : Block := childBatch 16 0 4175 3730 [Edge16S026.data24_27, Edge16S026.data24_28]
noncomputable def data0_10 : Block := childBatch 16 0 3225 3730 [Edge16S026.data24_28, Edge16S026.data24_29]
noncomputable def data0_11 : Block := childBatch 16 0 2186 3731 [Edge16S026.data24_29, Edge16S026.data24_30]

noncomputable def data1_0 : Block := childBatch 16 0 0 3741 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3741 3741 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3463 3742 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3151 3741 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 2921 3742 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 2625 3741 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2297 3742 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 1962 3741 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1605 3742 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1314 3741 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1190 3742 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 750 3741 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 384 3742 [data0_11]

noncomputable def data2_0 : Block := childBatch 16 0 0 3712 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 532 3713 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1022 3712 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1436 3713 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 1797 3712 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2193 3713 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 2319 3712 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2507 3713 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2785 3712 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 3010 3713 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3354 3712 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 3471 3713 [data1_11, data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3598 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1629 3599 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1041 3599 [data2_3, data2_4]
noncomputable def data3_3 : Block := childBatch 16 0 2188 3599 [data2_4, data2_5, data2_6]
noncomputable def data3_4 : Block := childBatch 16 0 791 3599 [data2_6, data2_7]
noncomputable def data3_5 : Block := childBatch 16 0 1886 3599 [data2_7, data2_8, data2_9]
noncomputable def data3_6 : Block := childBatch 16 0 366 3599 [data2_9, data2_10]
noncomputable def data3_7 : Block := childBatch 16 0 1507 3599 [data2_10, data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3423 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1548 3423 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 759 3423 [data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 16 0 1889 3423 [data3_4, data3_5, data3_6]
noncomputable def data4_4 : Block := childBatch 16 0 688 3423 [data3_6, data3_7]

noncomputable def data5_0 : Block := childBatch 16 0 0 2895 [data4_0, data4_1, data4_2]
noncomputable def data5_1 : Block := childBatch 16 0 388 2895 [data4_2, data4_3, data4_4]

noncomputable def data6_0 : Block := childBatch 16 0 0 1136 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 121 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 2 [data7_0]

