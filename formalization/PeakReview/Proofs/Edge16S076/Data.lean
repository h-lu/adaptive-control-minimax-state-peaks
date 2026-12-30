module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S076
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2787 1042 [Edge16.data19_12]

noncomputable def data1_0 : Block := childBatch 16 0 0 1771 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2527 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2834 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3135 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3565 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2643 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2643 2644 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 4006 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 85 4007 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3804 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3804 3804 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2091 3804 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3630 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3630 3631 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2813 3630 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1484 3631 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3798 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 654 3799 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 760 3798 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 527 3799 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3429 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 660 3429 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 801 3429 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 443 3430 [data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3769 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 806 3769 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 1770 3770 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3866 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3866 3866 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3722 3867 [data12_1, data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3487 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3487 3488 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2464 3488 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1308 3488 [data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 3421 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3421 3422 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2790 3421 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1943 3422 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 1062 3422 [data14_3]

noncomputable def data16_0 : Block := childBatch 16 0 0 3698 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 233 3699 [data15_1, data15_2]
noncomputable def data16_2 : Block := childBatch 16 0 381 3699 [data15_2, data15_3]
noncomputable def data16_3 : Block := childBatch 16 0 361 3699 [data15_3, data15_4]
noncomputable def data16_4 : Block := childBatch 16 0 230 3699 [data15_4]

noncomputable def data17_0 : Block := childBatch 16 0 0 3656 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 519 3657 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 875 3657 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 753 3657 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 440 3657 [data16_4]

noncomputable def data18_0 : Block := childBatch 16 0 0 3267 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 955 3267 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1157 3267 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 878 3267 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 621 3267 [data17_4]

noncomputable def data19_0 : Block := childBatch 16 0 0 3662 [data18_0, data18_1, data18_2]
noncomputable def data19_1 : Block := childBatch 16 0 117 3662 [data18_2, data18_3]
noncomputable def data19_2 : Block := childBatch 16 0 1460 3662 [data18_3, data18_4]

noncomputable def data20_0 : Block := childBatch 16 0 0 2269 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 970 2269 [data19_1, data19_2]

noncomputable def data21_0 : Block := childBatch 16 0 0 1882 [data20_0, data20_1]

noncomputable def data22_0 : Block := childBatch 16 0 0 759 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 368 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 131 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 70 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 14 [data25_0]

