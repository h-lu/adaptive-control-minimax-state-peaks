module

public import PeakReview.Proofs.Edge16S029.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4347 3951 [Edge16S029.data24_44, Edge16S029.data24_45]
noncomputable def data0_1 : Block := childBatch 16 0 3943 3951 [Edge16S029.data24_45, Edge16S029.data24_46]
noncomputable def data0_2 : Block := childBatch 16 0 3499 3952 [Edge16S029.data24_46, Edge16S029.data24_47]
noncomputable def data0_3 : Block := childBatch 16 0 2843 3951 [Edge16S029.data24_47, Edge16S029.data24_48]
noncomputable def data0_4 : Block := childBatch 16 0 2077 3951 [Edge16S029.data24_48, Edge16S029.data24_49]
noncomputable def data0_5 : Block := childBatch 16 0 1375 3952 [Edge16S029.data24_49, Edge16S029.data24_50]
noncomputable def data0_6 : Block := childBatch 16 0 646 3951 [Edge16S029.data24_50, Edge16S029.data24_51]
noncomputable def data0_7 : Block := childBatch 16 0 28 3952 [Edge16S029.data24_51]
noncomputable def data0_8 : Block := childBatch 16 0 3980 3951 [Edge16S029.data24_51, Edge16S029.data24_52]
noncomputable def data0_9 : Block := childBatch 16 0 3670 3951 [Edge16S029.data24_52, Edge16S029.data24_53]
noncomputable def data0_10 : Block := childBatch 16 0 3704 3952 [Edge16S029.data24_53, Edge16S029.data24_54]
noncomputable def data0_11 : Block := childBatch 16 0 3686 3951 [Edge16S029.data24_54, Edge16S029.data24_55, Edge16S029.data24_56]
noncomputable def data0_12 : Block := childBatch 16 0 29 3952 [Edge16S029.data24_56]

noncomputable def data1_0 : Block := childBatch 16 0 0 3910 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3910 3911 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 2974 3911 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2107 3911 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1050 3911 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 29 3910 [data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 3939 3911 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 2853 3911 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 1748 3911 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 798 3911 [data0_7]
noncomputable def data1_10 : Block := childBatch 16 0 4709 3910 [data0_7, data0_8]
noncomputable def data1_11 : Block := childBatch 16 0 3818 3911 [data0_8, data0_9]
noncomputable def data1_12 : Block := childBatch 16 0 2942 3911 [data0_9, data0_10]
noncomputable def data1_13 : Block := childBatch 16 0 1841 3911 [data0_10, data0_11]
noncomputable def data1_14 : Block := childBatch 16 0 1080 3911 [data0_11, data0_12]
noncomputable def data1_15 : Block := childBatch 16 0 538 3911 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3869 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3869 3870 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3621 3870 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3448 3870 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3295 3870 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3166 3870 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2755 3870 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2336 3870 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1865 3870 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1463 3870 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1298 3870 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 1055 3870 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 734 3870 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 470 3870 [data1_12, data1_13]
noncomputable def data2_14 : Block := childBatch 16 0 344 3870 [data1_13, data1_14]
noncomputable def data2_15 : Block := childBatch 16 0 489 3870 [data1_14, data1_15]
noncomputable def data2_16 : Block := childBatch 16 0 459 3870 [data1_15]

noncomputable def data3_0 : Block := childBatch 16 0 0 3863 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 810 3864 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1695 3864 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 2686 3864 [data2_3, data2_4, data2_5]
noncomputable def data3_4 : Block := childBatch 16 0 633 3864 [data2_5, data2_6]
noncomputable def data3_5 : Block := childBatch 16 0 1530 3864 [data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 2546 3864 [data2_7, data2_8, data2_9]
noncomputable def data3_7 : Block := childBatch 16 0 917 3864 [data2_9, data2_10]
noncomputable def data3_8 : Block := childBatch 16 0 2174 3864 [data2_10, data2_11, data2_12]
noncomputable def data3_9 : Block := childBatch 16 0 322 3864 [data2_12, data2_13]
noncomputable def data3_10 : Block := childBatch 16 0 1138 3864 [data2_13, data2_14]
noncomputable def data3_11 : Block := childBatch 16 0 1815 3864 [data2_14, data2_15]
noncomputable def data3_12 : Block := childBatch 16 0 2485 3864 [data2_15, data2_16]

noncomputable def data4_0 : Block := childBatch 16 0 0 3934 [data3_0, data3_1, data3_2]
noncomputable def data4_1 : Block := childBatch 16 0 25 3934 [data3_2, data3_3, data3_4]
noncomputable def data4_2 : Block := childBatch 16 0 173 3934 [data3_4, data3_5, data3_6]
noncomputable def data4_3 : Block := childBatch 16 0 36 3934 [data3_6, data3_7, data3_8]
noncomputable def data4_4 : Block := childBatch 16 0 388 3934 [data3_8, data3_9, data3_10]
noncomputable def data4_5 : Block := childBatch 16 0 987 3934 [data3_10, data3_11, data3_12]

noncomputable def data5_0 : Block := childBatch 16 0 0 3050 [data4_0, data4_1, data4_2, data4_3]
noncomputable def data5_1 : Block := childBatch 16 0 373 3051 [data4_3, data4_4, data4_5]

noncomputable def data6_0 : Block := childBatch 16 0 0 706 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 201 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 38 [data7_0]

