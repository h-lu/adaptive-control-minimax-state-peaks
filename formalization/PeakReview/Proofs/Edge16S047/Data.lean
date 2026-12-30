module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S047
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4895 1042 [Edge16.data19_7]

noncomputable def data1_0 : Block := childBatch 16 0 0 1345 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 1570 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 1752 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2084 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2896 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2232 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2232 2233 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3404 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3404 3405 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3166 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3166 3167 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1470 3167 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3940 [data8_0, data8_1]
noncomputable def data9_1 : Block := childBatch 16 0 35 3940 [data8_1, data8_2]
noncomputable def data9_2 : Block := childBatch 16 0 10 3941 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3131 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3131 3132 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2173 3132 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 1181 3132 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 3025 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 57 3026 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 31 3026 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 8 3026 [data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3053 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3053 3053 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 2837 3053 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 2825 3054 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3590 [data12_0, data12_1]
noncomputable def data13_1 : Block := childBatch 16 0 14 3590 [data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3604 3590 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 3574 3590 [data12_2, data12_3]

noncomputable def data14_0 : Block := childBatch 16 0 0 3580 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3580 3581 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2683 3581 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1723 3581 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 807 3581 [data13_3]

noncomputable def data15_0 : Block := childBatch 16 0 0 3605 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3605 3606 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2694 3606 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2008 3606 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 1236 3606 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 610 3606 [data14_4]

noncomputable def data16_0 : Block := childBatch 16 0 0 3588 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3588 3588 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 2855 3588 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2262 3589 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 1617 3588 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 1004 3588 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 535 3589 [data15_5]

noncomputable def data17_0 : Block := childBatch 16 0 0 3618 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3618 3619 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3564 3619 [data16_1, data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 109 3618 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 217 3619 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 213 3619 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 235 3619 [data16_6]

noncomputable def data18_0 : Block := childBatch 16 0 0 3611 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 10 3612 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 137 3611 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 230 3612 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 290 3611 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 197 3612 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 129 3612 [data17_6]

noncomputable def data19_0 : Block := childBatch 16 0 0 3937 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1427 3937 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 2569 3937 [data18_2, data18_3, data18_4]
noncomputable def data19_3 : Block := childBatch 16 0 763 3937 [data18_4, data18_5]
noncomputable def data19_4 : Block := childBatch 16 0 1772 3937 [data18_5, data18_6]

noncomputable def data20_0 : Block := childBatch 16 0 0 3076 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 780 3077 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 1343 3076 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 1849 3077 [data19_3, data19_4]

noncomputable def data21_0 : Block := childBatch 16 0 0 3961 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 2067 3961 [data20_1, data20_2, data20_3]

noncomputable def data22_0 : Block := childBatch 16 0 0 2451 [data21_0]
noncomputable def data22_1 : Block := childBatch 16 0 2451 2452 [data21_0, data21_1]

noncomputable def data23_0 : Block := childBatch 16 0 0 3538 [data22_0, data22_1]

noncomputable def data24_0 : Block := childBatch 16 0 0 2174 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 1819 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 1296 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 837 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 54 [data27_0]

