module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S044
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1771 1042 [Edge16.data19_7]

noncomputable def data1_0 : Block := childBatch 16 0 0 1416 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1861 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2168 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2596 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3542 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2676 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2676 2677 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3974 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3974 3974 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3650 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3650 3650 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1839 3651 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3518 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3518 3519 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2294 3518 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1187 3519 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3253 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3253 3253 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2487 3253 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 1719 3253 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 947 3254 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3347 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3347 3348 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3259 3348 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3283 3348 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3302 3348 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3407 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3407 3407 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3130 3408 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 2976 3407 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 2846 3408 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3999 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3999 3999 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3938 4000 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 3917 3999 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 3910 4000 [data12_3, data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3569 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3569 3569 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2126 3569 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 716 3569 [data13_2]
noncomputable def data14_4 : Block := childBatch 16 0 4285 3569 [data13_2, data13_3]
noncomputable def data14_5 : Block := childBatch 16 0 2904 3569 [data13_3, data13_4]
noncomputable def data14_6 : Block := childBatch 16 0 1445 3569 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 3934 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3934 3934 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3364 3934 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2768 3935 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2203 3934 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1612 3934 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 1095 3934 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 597 3935 [data14_6]

noncomputable def data16_0 : Block := childBatch 16 0 0 3738 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3738 3739 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2765 3739 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 1947 3738 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 917 3739 [data15_3]
noncomputable def data16_5 : Block := childBatch 16 0 4656 3739 [data15_3, data15_4]
noncomputable def data16_6 : Block := childBatch 16 0 3736 3738 [data15_4, data15_5]
noncomputable def data16_7 : Block := childBatch 16 0 2783 3739 [data15_5, data15_6]
noncomputable def data16_8 : Block := childBatch 16 0 1911 3739 [data15_6, data15_7]
noncomputable def data16_9 : Block := childBatch 16 0 907 3739 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3749 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3749 3750 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3287 3749 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 2822 3750 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 2567 3749 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 2173 3750 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 1871 3749 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 1601 3750 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 1267 3749 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 884 3750 [data16_8, data16_9]
noncomputable def data17_10 : Block := childBatch 16 0 407 3750 [data16_9]

noncomputable def data18_0 : Block := childBatch 16 0 0 3894 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 44 3895 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 75 3895 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 219 3895 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 320 3895 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 426 3895 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 455 3895 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 321 3895 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 183 3895 [data17_8, data17_9]
noncomputable def data18_9 : Block := childBatch 16 0 93 3895 [data17_9, data17_10]
noncomputable def data18_10 : Block := childBatch 16 0 65 3895 [data17_10]

noncomputable def data19_0 : Block := childBatch 16 0 0 3845 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 329 3846 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 597 3846 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 1096 3845 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 1481 3846 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 1809 3846 [data18_5, data18_6]
noncomputable def data19_6 : Block := childBatch 16 0 2141 3845 [data18_6, data18_7]
noncomputable def data19_7 : Block := childBatch 16 0 2447 3846 [data18_7, data18_8]
noncomputable def data19_8 : Block := childBatch 16 0 2743 3846 [data18_8, data18_9]
noncomputable def data19_9 : Block := childBatch 16 0 3090 3846 [data18_9, data18_10]

noncomputable def data20_0 : Block := childBatch 16 0 0 3717 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 759 3717 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 1688 3718 [data19_2, data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 177 3717 [data19_4, data19_5]
noncomputable def data20_4 : Block := childBatch 16 0 1235 3718 [data19_5, data19_6]
noncomputable def data20_5 : Block := childBatch 16 0 2330 3717 [data19_6, data19_7, data19_8]
noncomputable def data20_6 : Block := childBatch 16 0 891 3718 [data19_8, data19_9]

noncomputable def data21_0 : Block := childBatch 16 0 0 3547 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 447 3547 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1135 3547 [data20_2, data20_3]
noncomputable def data21_3 : Block := childBatch 16 0 2041 3547 [data20_3, data20_4, data20_5]
noncomputable def data21_4 : Block := childBatch 16 0 548 3547 [data20_5, data20_6]

noncomputable def data22_0 : Block := childBatch 16 0 0 3045 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 139 3046 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 16 0 341 3045 [data21_2, data21_3]
noncomputable def data22_3 : Block := childBatch 16 0 897 3046 [data21_3, data21_4]

noncomputable def data23_0 : Block := childBatch 16 0 0 3466 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1310 3467 [data22_1, data22_2, data22_3]

noncomputable def data24_0 : Block := childBatch 16 0 0 2323 [data23_0]
noncomputable def data24_1 : Block := childBatch 16 0 2323 2324 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 2319 [data24_0, data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 980 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 131 [data26_0]

