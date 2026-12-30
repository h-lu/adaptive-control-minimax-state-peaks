module

public import PeakReview.Proofs.Edge16S084.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1553 3828 [Edge16S084.data21_63, Edge16S084.data21_64]
noncomputable def data0_1 : Block := childBatch 16 0 1172 3828 [Edge16S084.data21_64, Edge16S084.data21_65]
noncomputable def data0_2 : Block := childBatch 16 0 813 3828 [Edge16S084.data21_65, Edge16S084.data21_66]
noncomputable def data0_3 : Block := childBatch 16 0 475 3828 [Edge16S084.data21_66, Edge16S084.data21_67]
noncomputable def data0_4 : Block := childBatch 16 0 125 3828 [Edge16S084.data21_67]
noncomputable def data0_5 : Block := childBatch 16 0 3953 3828 [Edge16S084.data21_67, Edge16S084.data21_68]
noncomputable def data0_6 : Block := childBatch 16 0 3468 3828 [Edge16S084.data21_68, Edge16S084.data21_69]
noncomputable def data0_7 : Block := childBatch 16 0 3077 3828 [Edge16S084.data21_69, Edge16S084.data21_70]
noncomputable def data0_8 : Block := childBatch 16 0 2580 3828 [Edge16S084.data21_70, Edge16S084.data21_71]
noncomputable def data0_9 : Block := childBatch 16 0 2216 3828 [Edge16S084.data21_71, Edge16S084.data21_72]
noncomputable def data0_10 : Block := childBatch 16 0 1806 3828 [Edge16S084.data21_72, Edge16S084.data21_73]
noncomputable def data0_11 : Block := childBatch 16 0 1444 3828 [Edge16S084.data21_73, Edge16S084.data21_74]
noncomputable def data0_12 : Block := childBatch 16 0 1136 3829 [Edge16S084.data21_74, Edge16S084.data21_75]

noncomputable def data1_0 : Block := childBatch 16 0 0 3864 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3864 3864 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3671 3865 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3451 3864 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3303 3864 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3109 3865 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 2734 3864 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 2352 3864 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 1939 3865 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 1583 3864 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 1242 3864 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 968 3865 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 576 3864 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 263 3865 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3800 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3800 3800 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3425 3800 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3009 3800 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2574 3800 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2103 3800 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1667 3800 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 1148 3800 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 462 3800 [data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 4262 3800 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 3679 3800 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 3109 3800 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 2489 3800 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 1959 3800 [data1_11, data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 1238 3800 [data1_12, data1_13]
noncomputable def data2_15 : Block := childBatch 16 0 567 3800 [data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3846 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3846 3847 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3358 3847 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 2788 3847 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2192 3846 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 1436 3847 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 630 3847 [data2_5]
noncomputable def data3_7 : Block := childBatch 16 0 4477 3847 [data2_5, data2_6]
noncomputable def data3_8 : Block := childBatch 16 0 3719 3847 [data2_6, data2_7]
noncomputable def data3_9 : Block := childBatch 16 0 3033 3846 [data2_7, data2_8]
noncomputable def data3_10 : Block := childBatch 16 0 2371 3847 [data2_8, data2_9]
noncomputable def data3_11 : Block := childBatch 16 0 1895 3847 [data2_9, data2_10]
noncomputable def data3_12 : Block := childBatch 16 0 1279 3847 [data2_10, data2_11]
noncomputable def data3_13 : Block := childBatch 16 0 394 3847 [data2_11]
noncomputable def data3_14 : Block := childBatch 16 0 4241 3846 [data2_11, data2_12]
noncomputable def data3_15 : Block := childBatch 16 0 3383 3847 [data2_12, data2_13]
noncomputable def data3_16 : Block := childBatch 16 0 2656 3847 [data2_13, data2_14]
noncomputable def data3_17 : Block := childBatch 16 0 1871 3847 [data2_14, data2_15]
noncomputable def data3_18 : Block := childBatch 16 0 935 3847 [data2_15]

noncomputable def data4_0 : Block := childBatch 16 0 0 3933 [data3_0]
noncomputable def data4_1 : Block := childBatch 16 0 3933 3933 [data3_0, data3_1]
noncomputable def data4_2 : Block := childBatch 16 0 3765 3933 [data3_1, data3_2]
noncomputable def data4_3 : Block := childBatch 16 0 3658 3933 [data3_2, data3_3]
noncomputable def data4_4 : Block := childBatch 16 0 3518 3933 [data3_3, data3_4]
noncomputable def data4_5 : Block := childBatch 16 0 3334 3933 [data3_4, data3_5]
noncomputable def data4_6 : Block := childBatch 16 0 3135 3933 [data3_5, data3_6]
noncomputable def data4_7 : Block := childBatch 16 0 2739 3933 [data3_6, data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 2336 3933 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 16 0 2014 3933 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 16 0 1709 3933 [data3_9, data3_10]
noncomputable def data4_11 : Block := childBatch 16 0 1475 3933 [data3_10, data3_11]
noncomputable def data4_12 : Block := childBatch 16 0 1373 3933 [data3_11, data3_12]
noncomputable def data4_13 : Block := childBatch 16 0 1206 3933 [data3_12, data3_13]
noncomputable def data4_14 : Block := childBatch 16 0 1061 3933 [data3_13, data3_14]
noncomputable def data4_15 : Block := childBatch 16 0 780 3933 [data3_14, data3_15]
noncomputable def data4_16 : Block := childBatch 16 0 723 3933 [data3_15, data3_16]
noncomputable def data4_17 : Block := childBatch 16 0 512 3933 [data3_16, data3_17]
noncomputable def data4_18 : Block := childBatch 16 0 341 3933 [data3_17, data3_18]
noncomputable def data4_19 : Block := childBatch 16 0 116 3934 [data3_18]

noncomputable def data5_0 : Block := childBatch 16 0 0 3984 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 176 3985 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 412 3984 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 432 3985 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 506 3984 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 662 3985 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 588 3984 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 376 3985 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 371 3984 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 449 3985 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 16 0 529 3984 [data4_10, data4_11]
noncomputable def data5_11 : Block := childBatch 16 0 726 3985 [data4_11, data4_12]
noncomputable def data5_12 : Block := childBatch 16 0 1116 3984 [data4_12, data4_13]
noncomputable def data5_13 : Block := childBatch 16 0 1661 3985 [data4_13, data4_14]
noncomputable def data5_14 : Block := childBatch 16 0 2197 3984 [data4_14, data4_15]
noncomputable def data5_15 : Block := childBatch 16 0 2600 3985 [data4_15, data4_16]
noncomputable def data5_16 : Block := childBatch 16 0 2912 3984 [data4_16, data4_17]
noncomputable def data5_17 : Block := childBatch 16 0 3225 3985 [data4_17, data4_18]
noncomputable def data5_18 : Block := childBatch 16 0 3498 3985 [data4_18, data4_19]

noncomputable def data6_0 : Block := childBatch 16 0 0 3988 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1093 3988 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 2237 3988 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 3191 3988 [data5_3, data5_4, data5_5]
noncomputable def data6_4 : Block := childBatch 16 0 916 3988 [data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 16 0 1806 3988 [data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 2471 3988 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 3061 3988 [data5_8, data5_9, data5_10]
noncomputable def data6_8 : Block := childBatch 16 0 365 3988 [data5_10, data5_11]
noncomputable def data6_9 : Block := childBatch 16 0 1350 3988 [data5_11, data5_12, data5_13]
noncomputable def data6_10 : Block := childBatch 16 0 184 3988 [data5_13, data5_14]
noncomputable def data6_11 : Block := childBatch 16 0 1624 3988 [data5_14, data5_15, data5_16]
noncomputable def data6_12 : Block := childBatch 16 0 415 3988 [data5_16, data5_17]
noncomputable def data6_13 : Block := childBatch 16 0 1642 3988 [data5_17, data5_18]

noncomputable def data7_0 : Block := childBatch 16 0 0 3674 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 758 3675 [data6_2, data6_3, data6_4]
noncomputable def data7_2 : Block := childBatch 16 0 849 3674 [data6_4, data6_5, data6_6]
noncomputable def data7_3 : Block := childBatch 16 0 570 3675 [data6_6, data6_7]
noncomputable def data7_4 : Block := childBatch 16 0 2120 3674 [data6_7, data6_8, data6_9]
noncomputable def data7_5 : Block := childBatch 16 0 1345 3675 [data6_9, data6_10, data6_11]
noncomputable def data7_6 : Block := childBatch 16 0 1325 3675 [data6_11, data6_12, data6_13]

noncomputable def data8_0 : Block := childBatch 16 0 0 3210 [data7_0, data7_1, data7_2, data7_3]
noncomputable def data8_1 : Block := childBatch 16 0 893 3211 [data7_3, data7_4, data7_5, data7_6]

noncomputable def data9_0 : Block := childBatch 16 0 0 761 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 88 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 23 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 16 [data11_0]

