module

public import PeakReview.Proofs.Edge16S081.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1660 3731 [Edge16S081.data25_25, Edge16S081.data25_26]
noncomputable def data0_1 : Block := childBatch 16 0 1156 3731 [Edge16S081.data25_26, Edge16S081.data25_27]
noncomputable def data0_2 : Block := childBatch 16 0 570 3731 [Edge16S081.data25_27, Edge16S081.data25_28]
noncomputable def data0_3 : Block := childBatch 16 0 210 3731 [Edge16S081.data25_28]
noncomputable def data0_4 : Block := childBatch 16 0 3941 3731 [Edge16S081.data25_28, Edge16S081.data25_29]
noncomputable def data0_5 : Block := childBatch 16 0 3288 3731 [Edge16S081.data25_29, Edge16S081.data25_30]
noncomputable def data0_6 : Block := childBatch 16 0 2496 3732 [Edge16S081.data25_30, Edge16S081.data25_31]
noncomputable def data0_7 : Block := childBatch 16 0 1585 3731 [Edge16S081.data25_31, Edge16S081.data25_32]
noncomputable def data0_8 : Block := childBatch 16 0 692 3731 [Edge16S081.data25_32]
noncomputable def data0_9 : Block := childBatch 16 0 4423 3731 [Edge16S081.data25_32, Edge16S081.data25_33]
noncomputable def data0_10 : Block := childBatch 16 0 3374 3731 [Edge16S081.data25_33, Edge16S081.data25_34]
noncomputable def data0_11 : Block := childBatch 16 0 2309 3731 [Edge16S081.data25_34, Edge16S081.data25_35]
noncomputable def data0_12 : Block := childBatch 16 0 1304 3732 [Edge16S081.data25_35, Edge16S081.data25_36]

noncomputable def data1_0 : Block := childBatch 16 0 0 3926 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 774 3927 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1285 3926 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1948 3927 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 2319 3926 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2801 3927 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 3068 3926 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 3250 3927 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 3414 3926 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3457 3927 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3610 3926 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 3633 3927 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3919 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 1086 3920 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1873 3919 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 2722 3920 [data1_3, data1_4, data1_5]
noncomputable def data2_4 : Block := childBatch 16 0 309 3920 [data1_5, data1_6]
noncomputable def data2_5 : Block := childBatch 16 0 1057 3919 [data1_6, data1_7]
noncomputable def data2_6 : Block := childBatch 16 0 1618 3920 [data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 2177 3919 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 2703 3920 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 3092 3920 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3408 [data2_0, data2_1, data2_2]
noncomputable def data3_1 : Block := childBatch 16 0 89 3408 [data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1672 3409 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 1006 3408 [data2_5, data2_6, data2_7]
noncomputable def data3_4 : Block := childBatch 16 0 116 3408 [data2_7, data2_8]
noncomputable def data3_5 : Block := childBatch 16 0 1129 3409 [data2_8, data2_9]

noncomputable def data4_0 : Block := childBatch 16 0 0 2837 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 151 2838 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 141 2838 [data3_4, data3_5]

noncomputable def data5_0 : Block := childBatch 16 0 0 2634 [data4_0, data4_1, data4_2]

noncomputable def data6_0 : Block := childBatch 16 0 0 516 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 103 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 28 [data7_0]

