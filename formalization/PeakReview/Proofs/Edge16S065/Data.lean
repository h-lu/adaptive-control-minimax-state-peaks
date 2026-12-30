module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S065
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4341 1041 [Edge16.data19_10]

noncomputable def data1_0 : Block := childBatch 16 0 0 1414 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1827 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2206 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2511 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3601 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2782 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2782 2782 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2814 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2814 2815 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1446 2815 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3961 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 26 3961 [data7_1, data7_2]
noncomputable def data8_2 : Block := childBatch 16 0 20 3961 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3664 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3664 3664 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2571 3664 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1377 3665 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3949 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 171 3950 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 216 3949 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 180 3950 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3880 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 150 3880 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 155 3880 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 25 3881 [data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3853 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3853 3854 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3660 3854 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3437 3854 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3716 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3716 3716 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2625 3717 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 1598 3716 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 688 3717 [data12_3]

noncomputable def data14_0 : Block := childBatch 16 0 0 3798 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3798 3798 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3059 3798 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2224 3798 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1465 3798 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 678 3798 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 3765 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3765 3765 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3233 3765 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2687 3765 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2058 3765 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1301 3765 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 591 3765 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3633 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3633 3633 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3396 3634 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3127 3633 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2769 3633 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2161 3634 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1472 3633 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 748 3634 [data15_6]

noncomputable def data17_0 : Block := childBatch 16 0 0 3666 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 265 3666 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 569 3667 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 649 3666 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 667 3666 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 641 3667 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 419 3666 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 16 0 168 3667 [data16_7]

noncomputable def data18_0 : Block := childBatch 16 0 0 3646 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 678 3647 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 790 3647 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 904 3647 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 848 3647 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 645 3647 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 425 3647 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 237 3647 [data17_7]

noncomputable def data19_0 : Block := childBatch 16 0 0 3901 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1715 3902 [data18_1, data18_2, data18_3]
noncomputable def data19_2 : Block := childBatch 16 0 810 3901 [data18_3, data18_4]
noncomputable def data19_3 : Block := childBatch 16 0 1795 3902 [data18_4, data18_5]
noncomputable def data19_4 : Block := childBatch 16 0 2354 3901 [data18_5, data18_6]
noncomputable def data19_5 : Block := childBatch 16 0 2825 3902 [data18_6, data18_7]

noncomputable def data20_0 : Block := childBatch 16 0 0 3338 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1177 3339 [data19_1, data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 269 3339 [data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 1506 3339 [data19_4, data19_5]

noncomputable def data21_0 : Block := childBatch 16 0 0 3834 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1881 3835 [data20_1, data20_2, data20_3]

noncomputable def data22_0 : Block := childBatch 16 0 0 3146 [data21_0]
noncomputable def data22_1 : Block := childBatch 16 0 3146 3147 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 2712 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 221 2713 [data22_1]

noncomputable def data24_0 : Block := childBatch 16 0 0 2172 [data23_0]
noncomputable def data24_1 : Block := childBatch 16 0 2172 2172 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 2986 [data24_0, data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 1113 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 375 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 67 [data27_0]

