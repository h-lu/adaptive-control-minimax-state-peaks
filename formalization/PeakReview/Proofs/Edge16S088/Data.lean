module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S088
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1854 1041 [Edge16.data19_14]

noncomputable def data1_0 : Block := childBatch 16 0 0 1605 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2194 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2689 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2941 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3406 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2209 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2209 2209 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3003 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3003 3004 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3970 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 33 3971 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3182 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3182 3183 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 1675 3183 [data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 3138 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 218 3138 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 194 3139 [data9_2]

noncomputable def data11_0 : Block := childBatch 16 0 0 2771 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 207 2771 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 98 2771 [data10_2]

noncomputable def data12_0 : Block := childBatch 16 0 0 3849 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 1037 3850 [data11_1, data11_2]

noncomputable def data13_0 : Block := childBatch 16 0 0 2964 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 2964 2964 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 1452 2965 [data12_1]

noncomputable def data14_0 : Block := childBatch 16 0 0 3519 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 105 3519 [data13_1, data13_2]
noncomputable def data14_2 : Block := childBatch 16 0 75 3519 [data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 3172 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3172 3172 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2151 3172 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1148 3173 [data14_2]

noncomputable def data16_0 : Block := childBatch 16 0 0 3611 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 131 3611 [data15_1, data15_2]
noncomputable def data16_2 : Block := childBatch 16 0 176 3611 [data15_2, data15_3]
noncomputable def data16_3 : Block := childBatch 16 0 125 3611 [data15_3]

noncomputable def data17_0 : Block := childBatch 16 0 0 3815 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 200 3816 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 250 3816 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 269 3816 [data16_3]

noncomputable def data18_0 : Block := childBatch 16 0 0 3365 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3365 3366 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 16 0 2850 3365 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 16 0 2191 3366 [data17_2, data17_3]
noncomputable def data18_4 : Block := childBatch 16 0 1307 3366 [data17_3]

noncomputable def data19_0 : Block := childBatch 16 0 0 3593 [data18_0]
noncomputable def data19_1 : Block := childBatch 16 0 3593 3593 [data18_0, data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 233 3593 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 395 3593 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 392 3594 [data18_4]

noncomputable def data20_0 : Block := childBatch 16 0 0 3854 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 393 3855 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 629 3854 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 638 3855 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 376 3855 [data19_4]

noncomputable def data21_0 : Block := childBatch 16 0 0 3471 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 402 3471 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 743 3471 [data20_2, data20_3]
noncomputable def data21_3 : Block := childBatch 16 0 852 3471 [data20_3, data20_4]
noncomputable def data21_4 : Block := childBatch 16 0 521 3472 [data20_4]

noncomputable def data22_0 : Block := childBatch 16 0 0 3346 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1286 3347 [data21_1, data21_2]
noncomputable def data22_2 : Block := childBatch 16 0 2437 3346 [data21_2, data21_3]
noncomputable def data22_3 : Block := childBatch 16 0 3158 3347 [data21_3, data21_4]

noncomputable def data23_0 : Block := childBatch 16 0 0 3007 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 1187 3007 [data22_1, data22_2]
noncomputable def data23_2 : Block := childBatch 16 0 1967 3007 [data22_2, data22_3]

noncomputable def data24_0 : Block := childBatch 16 0 0 2777 [data23_0, data23_1]
noncomputable def data24_1 : Block := childBatch 16 0 1340 2778 [data23_1, data23_2]

noncomputable def data25_0 : Block := childBatch 16 0 0 3646 [data24_0, data24_1]

noncomputable def data26_0 : Block := childBatch 16 0 0 1960 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 739 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 187 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 13 [data28_0]

