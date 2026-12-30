module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2197 1041 [Edge16.data19_2]

noncomputable def data1_0 : Block := childBatch 16 0 0 1558 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2026 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2334 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2895 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2205 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2205 2205 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3358 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 42 3359 [data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3393 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3393 3393 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1722 3394 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3511 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3511 3511 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2389 3511 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1255 3511 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3364 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3364 3364 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2665 3365 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1866 3364 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 981 3365 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3486 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 202 3487 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 428 3487 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 438 3487 [data9_3, data9_4]
noncomputable def data10_4 : Block := childBatch 16 0 193 3487 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3321 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3321 3321 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3195 3322 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3050 3321 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 2921 3322 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3358 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3358 3359 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3301 3358 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3241 3359 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3245 3359 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3453 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3453 3453 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2934 3453 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2323 3453 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1539 3453 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 790 3454 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3642 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3642 3642 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3250 3642 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2830 3642 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 2250 3642 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1604 3642 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 788 3643 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3567 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3567 3567 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3471 3568 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 3194 3567 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2740 3567 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 2229 3568 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 1567 3567 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 882 3568 [data14_6]

noncomputable def data16_0 : Block := childBatch 16 0 0 3657 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3657 3657 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3636 3658 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3537 3657 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 3309 3658 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2899 3657 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 2313 3658 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 1582 3657 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 926 3658 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3675 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 504 3675 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 715 3675 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 763 3675 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 938 3675 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 921 3675 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 778 3675 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 16 0 704 3675 [data16_7, data16_8]
noncomputable def data17_8 : Block := childBatch 16 0 471 3676 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3863 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 125 3864 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 359 3864 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 394 3863 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 454 3864 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 375 3864 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 365 3863 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 422 3864 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 365 3864 [data17_8]

noncomputable def data19_0 : Block := childBatch 16 0 0 3806 [data18_0]
noncomputable def data19_1 : Block := childBatch 16 0 3806 3806 [data18_0, data18_1]
noncomputable def data19_2 : Block := childBatch 16 0 3767 3807 [data18_1, data18_2]
noncomputable def data19_3 : Block := childBatch 16 0 3703 3806 [data18_2, data18_3]
noncomputable def data19_4 : Block := childBatch 16 0 3659 3806 [data18_3, data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 40 3807 [data18_5, data18_6]
noncomputable def data19_6 : Block := childBatch 16 0 47 3806 [data18_6, data18_7]
noncomputable def data19_7 : Block := childBatch 16 0 88 3806 [data18_7, data18_8]
noncomputable def data19_8 : Block := childBatch 16 0 57 3807 [data18_8]

noncomputable def data20_0 : Block := childBatch 16 0 0 3596 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 152 3597 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 521 3597 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 935 3597 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 1401 3596 [data19_4, data19_5]
noncomputable def data20_5 : Block := childBatch 16 0 1834 3597 [data19_5, data19_6]
noncomputable def data20_6 : Block := childBatch 16 0 2314 3597 [data19_6, data19_7]
noncomputable def data20_7 : Block := childBatch 16 0 2667 3597 [data19_7, data19_8]

noncomputable def data21_0 : Block := childBatch 16 0 0 3967 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1107 3967 [data20_1, data20_2, data20_3]
noncomputable def data21_2 : Block := childBatch 16 0 341 3968 [data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 16 0 1910 3967 [data20_4, data20_5, data20_6]
noncomputable def data21_4 : Block := childBatch 16 0 949 3968 [data20_6, data20_7]

noncomputable def data22_0 : Block := childBatch 16 0 0 3307 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1165 3307 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 16 0 2317 3307 [data21_2, data21_3, data21_4]
noncomputable def data22_3 : Block := childBatch 16 0 84 3308 [data21_4]

noncomputable def data23_0 : Block := childBatch 16 0 0 3146 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1224 3146 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 16 0 2422 3146 [data22_2, data22_3]

noncomputable def data24_0 : Block := childBatch 16 0 0 3340 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 1644 3341 [data23_1, data23_2]

noncomputable def data25_0 : Block := childBatch 16 0 0 2532 [data24_0, data24_1]
noncomputable def data25_1 : Block := childBatch 16 0 765 2533 [data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 2944 [data25_0, data25_1]

noncomputable def data27_0 : Block := childBatch 16 0 0 965 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 296 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 37 [data28_0]

