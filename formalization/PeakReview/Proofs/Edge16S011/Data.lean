module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 5211 1042 [Edge16.data19_1, Edge16.data19_2]

noncomputable def data1_0 : Block := childBatch 16 0 0 1471 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2078 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2591 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3040 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2116 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2116 2116 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3257 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 3257 3258 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3265 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3265 3266 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1612 3266 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3406 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3406 3406 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2223 3406 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1085 3406 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3458 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3458 3458 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2611 3459 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1724 3458 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 820 3459 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3845 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 74 3845 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 108 3845 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 30 3845 [data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 3875 3846 [data9_3, data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3786 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3786 3787 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3733 3787 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3702 3787 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3702 3787 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3641 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3641 3641 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3541 3641 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3563 3641 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3498 3641 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3518 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3518 3518 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2754 3518 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2056 3518 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1344 3518 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 621 3519 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3625 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3625 3626 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3079 3626 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2560 3625 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1925 3626 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1313 3626 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 679 3626 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3776 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3776 3776 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3384 3776 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 3053 3776 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2569 3776 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 2010 3776 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 1366 3776 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 860 3777 [data14_6]

noncomputable def data16_0 : Block := childBatch 16 0 0 3783 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3783 3783 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3671 3784 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3307 3783 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2904 3784 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2643 3783 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 2191 3784 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 1589 3783 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 907 3784 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3640 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 378 3640 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 750 3640 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 957 3640 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 1042 3641 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 991 3640 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 855 3640 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 16 0 625 3640 [data16_7, data16_8]
noncomputable def data17_8 : Block := childBatch 16 0 430 3641 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 4027 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 562 4027 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1190 4027 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 1786 4027 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2363 4027 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 2798 4027 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 3252 4027 [data17_6, data17_7, data17_8]
noncomputable def data18_7 : Block := childBatch 16 0 29 4027 [data17_8]

noncomputable def data19_0 : Block := childBatch 16 0 0 3747 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1056 3747 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1855 3747 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 2538 3748 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 3200 3747 [data18_4, data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 16 0 132 3747 [data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 250 3748 [data18_7]

noncomputable def data20_0 : Block := childBatch 16 0 0 3967 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1829 3967 [data19_1, data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 1570 3967 [data19_3, data19_4, data19_5]
noncomputable def data20_3 : Block := childBatch 16 0 1214 3968 [data19_5, data19_6]

noncomputable def data21_0 : Block := childBatch 16 0 0 3701 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1624 3702 [data20_1, data20_2, data20_3]

noncomputable def data22_0 : Block := childBatch 16 0 0 3211 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 1312 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 582 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 210 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 62 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 4 [data26_0]

