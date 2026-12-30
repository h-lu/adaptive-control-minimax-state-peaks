module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S062
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1216 1042 [Edge16.data19_10]

noncomputable def data1_0 : Block := childBatch 16 0 0 1390 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1830 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2285 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2624 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3745 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2831 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2831 2832 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2844 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2844 2845 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1458 2845 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3931 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 41 3931 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 16 0 13 3931 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3535 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3535 3536 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2422 3536 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1243 3536 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3687 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 178 3688 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 216 3687 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 118 3688 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3668 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 48 3668 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 33 3668 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 41 3669 [data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3698 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3698 3698 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3466 3698 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3374 3699 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3528 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3528 3529 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2623 3528 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 1636 3529 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 724 3529 [data12_3]

noncomputable def data14_0 : Block := childBatch 16 0 0 3368 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3368 3368 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2699 3369 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2076 3368 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1380 3368 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 598 3369 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 3986 [data14_0, data14_1]
noncomputable def data15_1 : Block := childBatch 16 0 67 3987 [data14_1, data14_2]
noncomputable def data15_2 : Block := childBatch 16 0 85 3987 [data14_2, data14_3]
noncomputable def data15_3 : Block := childBatch 16 0 131 3986 [data14_3, data14_4]
noncomputable def data15_4 : Block := childBatch 16 0 48 3987 [data14_4, data14_5]
noncomputable def data15_5 : Block := childBatch 16 0 42 3987 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3903 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3903 3903 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3238 3904 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2573 3903 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 1967 3904 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 1306 3903 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 676 3904 [data15_5]

noncomputable def data17_0 : Block := childBatch 16 0 0 3608 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3608 3608 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3158 3608 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 2607 3608 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 2218 3608 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 1811 3608 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 1430 3608 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 821 3609 [data16_6]

noncomputable def data18_0 : Block := childBatch 16 0 0 3997 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 635 3997 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1004 3997 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 1354 3998 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 1790 3997 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 2269 3997 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 2795 3998 [data17_6, data17_7]

noncomputable def data19_0 : Block := childBatch 16 0 0 3719 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 871 3720 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1118 3720 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 1484 3719 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 1967 3720 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 2474 3720 [data18_5, data18_6]

noncomputable def data20_0 : Block := childBatch 16 0 0 3724 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1585 3725 [data19_1, data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 144 3725 [data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 1374 3725 [data19_4, data19_5]

noncomputable def data21_0 : Block := childBatch 16 0 0 2807 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 848 2807 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1500 2807 [data20_2, data20_3]

noncomputable def data22_0 : Block := childBatch 16 0 0 2724 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1350 2725 [data21_1, data21_2]

noncomputable def data23_0 : Block := childBatch 16 0 0 3673 [data22_0, data22_1]

noncomputable def data24_0 : Block := childBatch 16 0 0 3577 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 3490 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 2324 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 1035 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 332 [data27_0]

