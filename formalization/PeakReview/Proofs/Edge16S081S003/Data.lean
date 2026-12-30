module

public import PeakReview.Proofs.Edge16S081.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 311 3731 [Edge16S081.data25_36]
noncomputable def data0_1 : Block := childBatch 16 0 4042 3731 [Edge16S081.data25_36, Edge16S081.data25_37]
noncomputable def data0_2 : Block := childBatch 16 0 3001 3731 [Edge16S081.data25_37, Edge16S081.data25_38]
noncomputable def data0_3 : Block := childBatch 16 0 1991 3731 [Edge16S081.data25_38, Edge16S081.data25_39]
noncomputable def data0_4 : Block := childBatch 16 0 1165 3731 [Edge16S081.data25_39, Edge16S081.data25_40]
noncomputable def data0_5 : Block := childBatch 16 0 324 3731 [Edge16S081.data25_40]
noncomputable def data0_6 : Block := childBatch 16 0 4055 3732 [Edge16S081.data25_40, Edge16S081.data25_41]
noncomputable def data0_7 : Block := childBatch 16 0 3080 3731 [Edge16S081.data25_41, Edge16S081.data25_42]
noncomputable def data0_8 : Block := childBatch 16 0 1923 3731 [Edge16S081.data25_42, Edge16S081.data25_43]
noncomputable def data0_9 : Block := childBatch 16 0 724 3731 [Edge16S081.data25_43]
noncomputable def data0_10 : Block := childBatch 16 0 4455 3731 [Edge16S081.data25_43, Edge16S081.data25_44]
noncomputable def data0_11 : Block := childBatch 16 0 3150 3731 [Edge16S081.data25_44, Edge16S081.data25_45]
noncomputable def data0_12 : Block := childBatch 16 0 1875 3732 [Edge16S081.data25_45, Edge16S081.data25_46]

noncomputable def data1_0 : Block := childBatch 16 0 0 3991 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 330 3991 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 685 3991 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1098 3991 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1455 3991 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 1898 3991 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2396 3991 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 2699 3991 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 3012 3991 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3113 3991 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 3294 3991 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 3432 3992 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3721 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 344 3722 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 474 3722 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 694 3721 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 976 3722 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 1507 3722 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 1964 3722 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 2442 3721 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 2655 3722 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 2894 3722 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 3092 3722 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3657 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 1749 3657 [data2_1, data2_2, data2_3]
noncomputable def data3_2 : Block := childBatch 16 0 1346 3658 [data2_3, data2_4, data2_5]
noncomputable def data3_3 : Block := childBatch 16 0 1051 3657 [data2_5, data2_6, data2_7]
noncomputable def data3_4 : Block := childBatch 16 0 772 3657 [data2_7, data2_8, data2_9]
noncomputable def data3_5 : Block := childBatch 16 0 402 3658 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 16 0 0 3853 [data3_0, data3_1, data3_2, data3_3]
noncomputable def data4_1 : Block := childBatch 16 0 130 3853 [data3_3, data3_4, data3_5]

noncomputable def data5_0 : Block := childBatch 16 0 0 1619 [data4_0, data4_1]

noncomputable def data6_0 : Block := childBatch 16 0 0 189 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 33 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 2 [data7_0]

