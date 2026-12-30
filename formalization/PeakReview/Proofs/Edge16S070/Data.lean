module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S070
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2974 1041 [Edge16.data19_11]

noncomputable def data1_0 : Block := childBatch 16 0 0 1437 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1923 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2352 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2682 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3642 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2752 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2752 2753 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2820 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2820 2820 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1422 2821 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3083 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3083 3084 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2048 3083 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 966 3084 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3327 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3327 3328 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2582 3328 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1806 3328 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 974 3328 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3858 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 235 3858 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 322 3858 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 279 3858 [data9_3, data9_4]
noncomputable def data10_4 : Block := childBatch 16 0 186 3859 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3783 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 91 3783 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 120 3783 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 107 3783 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 16 0 37 3784 [data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3802 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3802 3803 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3606 3802 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3507 3803 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3514 3803 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3831 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3831 3831 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2939 3831 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2034 3831 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1319 3831 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 592 3831 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3588 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3588 3588 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2553 3588 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1390 3588 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 173 3588 [data13_3]
noncomputable def data14_5 : Block := childBatch 16 0 3761 3588 [data13_3, data13_4]
noncomputable def data14_6 : Block := childBatch 16 0 2548 3588 [data13_4, data13_5]
noncomputable def data14_7 : Block := childBatch 16 0 1272 3588 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3880 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3880 3881 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3613 3881 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 3236 3880 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2782 3881 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 2266 3881 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 1801 3880 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 1283 3881 [data14_6, data14_7]
noncomputable def data15_8 : Block := childBatch 16 0 683 3881 [data14_7]

noncomputable def data16_0 : Block := childBatch 16 0 0 3880 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3880 3880 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3643 3880 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3469 3880 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 3262 3880 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2953 3880 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 2515 3880 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 1995 3880 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 1408 3880 [data15_7, data15_8]
noncomputable def data16_9 : Block := childBatch 16 0 729 3881 [data15_8]

noncomputable def data17_0 : Block := childBatch 16 0 0 3867 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 289 3868 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 570 3867 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 870 3868 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 1065 3868 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 1132 3867 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 1145 3868 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 16 0 1026 3867 [data16_7, data16_8]
noncomputable def data17_8 : Block := childBatch 16 0 780 3868 [data16_8, data16_9]
noncomputable def data17_9 : Block := childBatch 16 0 520 3868 [data16_9]

noncomputable def data18_0 : Block := childBatch 16 0 0 3849 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 547 3849 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1120 3850 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 1731 3849 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2311 3849 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 2726 3850 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 3189 3849 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 3460 3849 [data17_7, data17_8, data17_9]
noncomputable def data18_8 : Block := childBatch 16 0 113 3850 [data17_9]

noncomputable def data19_0 : Block := childBatch 16 0 0 3800 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1456 3801 [data18_1, data18_2, data18_3]
noncomputable def data19_2 : Block := childBatch 16 0 531 3801 [data18_3, data18_4]
noncomputable def data19_3 : Block := childBatch 16 0 1858 3800 [data18_4, data18_5, data18_6]
noncomputable def data19_4 : Block := childBatch 16 0 566 3801 [data18_6, data18_7]
noncomputable def data19_5 : Block := childBatch 16 0 1777 3801 [data18_7, data18_8]

noncomputable def data20_0 : Block := childBatch 16 0 0 3523 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1715 3523 [data19_1, data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 1584 3524 [data19_3, data19_4, data19_5]

noncomputable def data21_0 : Block := childBatch 16 0 0 2643 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 783 2643 [data20_1, data20_2]

noncomputable def data22_0 : Block := childBatch 16 0 0 2756 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 1356 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 577 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 278 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 68 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 16 [data26_0]

