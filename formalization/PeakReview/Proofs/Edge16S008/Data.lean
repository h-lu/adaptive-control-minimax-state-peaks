module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2087 1042 [Edge16.data19_1]

noncomputable def data1_0 : Block := childBatch 16 0 0 1455 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2116 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2726 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3216 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2076 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2076 2077 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3087 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3087 3087 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3051 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3051 3052 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1501 3052 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3227 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3227 3228 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2201 3227 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1090 3228 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3230 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3230 3230 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2467 3230 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1613 3230 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 812 3230 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3596 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 64 3596 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 59 3597 [data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 3656 3596 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 3548 3597 [data9_3, data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3664 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 14 3665 [data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3679 3665 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3641 3665 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3602 3665 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3544 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3544 3544 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3476 3544 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3492 3544 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3419 3544 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3403 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3403 3403 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2524 3404 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 1835 3403 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1077 3403 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 415 3404 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3540 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3540 3540 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2998 3540 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2363 3540 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1782 3540 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1119 3540 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 500 3541 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3581 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3581 3581 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3083 3582 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2664 3581 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2274 3581 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1724 3582 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 1113 3581 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 523 3582 [data14_6]

noncomputable def data16_0 : Block := childBatch 16 0 0 3846 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 62 3847 [data15_1, data15_2]
noncomputable def data16_2 : Block := childBatch 16 0 419 3846 [data15_2, data15_3]
noncomputable def data16_3 : Block := childBatch 16 0 429 3847 [data15_3, data15_4]
noncomputable def data16_4 : Block := childBatch 16 0 457 3847 [data15_4, data15_5]
noncomputable def data16_5 : Block := childBatch 16 0 468 3846 [data15_5, data15_6]
noncomputable def data16_6 : Block := childBatch 16 0 384 3847 [data15_6, data15_7]
noncomputable def data16_7 : Block := childBatch 16 0 232 3847 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3713 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 145 3714 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 345 3714 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 454 3714 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 601 3714 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 580 3714 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 555 3714 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 16 0 530 3714 [data16_7]

noncomputable def data18_0 : Block := childBatch 16 0 0 3691 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 991 3691 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1820 3691 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2392 3692 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2919 3691 [data17_4, data17_5, data17_6]
noncomputable def data18_5 : Block := childBatch 16 0 5 3691 [data17_6, data17_7]
noncomputable def data18_6 : Block := childBatch 16 0 173 3692 [data17_7]

noncomputable def data19_0 : Block := childBatch 16 0 0 3629 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1514 3630 [data18_1, data18_2, data18_3]
noncomputable def data19_2 : Block := childBatch 16 0 187 3630 [data18_3, data18_4]
noncomputable def data19_3 : Block := childBatch 16 0 1134 3630 [data18_4, data18_5]
noncomputable def data19_4 : Block := childBatch 16 0 1892 3630 [data18_5, data18_6]

noncomputable def data20_0 : Block := childBatch 16 0 0 2846 [data19_0, data19_1, data19_2]
noncomputable def data20_1 : Block := childBatch 16 0 322 2847 [data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 1450 2847 [data19_3, data19_4]

noncomputable def data21_0 : Block := childBatch 16 0 0 2606 [data20_0, data20_1, data20_2]

noncomputable def data22_0 : Block := childBatch 16 0 0 939 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 299 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 100 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 45 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 22 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 18 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 2 [data27_0]

