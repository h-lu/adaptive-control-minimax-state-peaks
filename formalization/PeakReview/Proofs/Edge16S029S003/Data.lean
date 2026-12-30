module

public import PeakReview.Proofs.Edge16S029.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1114 3951 [Edge16S029.data24_34, Edge16S029.data24_35]
noncomputable def data0_1 : Block := childBatch 16 0 368 3951 [Edge16S029.data24_35]
noncomputable def data0_2 : Block := childBatch 16 0 4319 3951 [Edge16S029.data24_35, Edge16S029.data24_36]
noncomputable def data0_3 : Block := childBatch 16 0 3524 3952 [Edge16S029.data24_36, Edge16S029.data24_37]
noncomputable def data0_4 : Block := childBatch 16 0 2577 3951 [Edge16S029.data24_37, Edge16S029.data24_38]
noncomputable def data0_5 : Block := childBatch 16 0 1698 3951 [Edge16S029.data24_38, Edge16S029.data24_39]
noncomputable def data0_6 : Block := childBatch 16 0 752 3952 [Edge16S029.data24_39]
noncomputable def data0_7 : Block := childBatch 16 0 4704 3951 [Edge16S029.data24_39, Edge16S029.data24_40]
noncomputable def data0_8 : Block := childBatch 16 0 3670 3951 [Edge16S029.data24_40, Edge16S029.data24_41]
noncomputable def data0_9 : Block := childBatch 16 0 2638 3952 [Edge16S029.data24_41, Edge16S029.data24_42]
noncomputable def data0_10 : Block := childBatch 16 0 1810 3951 [Edge16S029.data24_42, Edge16S029.data24_43]
noncomputable def data0_11 : Block := childBatch 16 0 1027 3951 [Edge16S029.data24_43, Edge16S029.data24_44]
noncomputable def data0_12 : Block := childBatch 16 0 395 3952 [Edge16S029.data24_44]

noncomputable def data1_0 : Block := childBatch 16 0 0 3994 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3994 3994 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3264 3995 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2526 3994 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1706 3994 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 773 3995 [data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 4768 3994 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 3845 3995 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 2896 3994 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 1836 3994 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 847 3995 [data0_8]
noncomputable def data1_11 : Block := childBatch 16 0 4842 3994 [data0_8, data0_9]
noncomputable def data1_12 : Block := childBatch 16 0 3850 3994 [data0_9, data0_10]
noncomputable def data1_13 : Block := childBatch 16 0 2784 3995 [data0_10, data0_11]
noncomputable def data1_14 : Block := childBatch 16 0 1798 3994 [data0_11, data0_12]
noncomputable def data1_15 : Block := childBatch 16 0 857 3995 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3955 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3955 3955 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3930 3956 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3764 3955 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3628 3956 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3398 3955 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 3231 3956 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2876 3955 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 2598 3956 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 2098 3955 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1743 3956 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 1601 3955 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 1251 3956 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 1090 3955 [data1_12, data1_13]
noncomputable def data2_14 : Block := childBatch 16 0 771 3956 [data1_13, data1_14]
noncomputable def data2_15 : Block := childBatch 16 0 585 3955 [data1_14, data1_15]
noncomputable def data2_16 : Block := childBatch 16 0 239 3956 [data1_15]

noncomputable def data3_0 : Block := childBatch 16 0 0 3958 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 934 3959 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1932 3959 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 2931 3958 [data2_3, data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 392 3959 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 857 3959 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 1215 3959 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 1673 3958 [data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 2216 3959 [data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 2827 3959 [data2_10, data2_11, data2_12]
noncomputable def data3_10 : Block := childBatch 16 0 153 3958 [data2_12, data2_13]
noncomputable def data3_11 : Block := childBatch 16 0 907 3959 [data2_13, data2_14]
noncomputable def data3_12 : Block := childBatch 16 0 1726 3959 [data2_14, data2_15]
noncomputable def data3_13 : Block := childBatch 16 0 2562 3959 [data2_15, data2_16]

noncomputable def data4_0 : Block := childBatch 16 0 0 3798 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 155 3798 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 206 3798 [data3_4, data3_5]
noncomputable def data4_3 : Block := childBatch 16 0 1887 3798 [data3_5, data3_6, data3_7]
noncomputable def data4_4 : Block := childBatch 16 0 1412 3798 [data3_7, data3_8, data3_9]
noncomputable def data4_5 : Block := childBatch 16 0 1466 3798 [data3_9, data3_10, data3_11, data3_12]
noncomputable def data4_6 : Block := childBatch 16 0 40 3798 [data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 2330 [data4_0, data4_1, data4_2, data4_3]
noncomputable def data5_1 : Block := childBatch 16 0 207 2330 [data4_3, data4_4, data4_5, data4_6]

noncomputable def data6_0 : Block := childBatch 16 0 0 313 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 11 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 1 [data7_0]

