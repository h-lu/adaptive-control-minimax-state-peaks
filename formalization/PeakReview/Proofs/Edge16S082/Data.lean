module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S082
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 2288 1042 [Edge16.data19_13]

noncomputable def data1_0 : Block := childBatch 16 0 0 1623 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2214 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2685 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2955 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3577 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2482 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2482 2483 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3598 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 36 3598 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3394 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3394 3394 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1698 3395 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3276 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3276 3277 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2262 3277 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1143 3277 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3589 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 171 3590 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 215 3590 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 151 3590 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3239 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 215 3240 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 229 3239 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 184 3240 [data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3976 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 877 3976 [data11_1, data11_2]
noncomputable def data12_2 : Block := childBatch 16 0 1807 3977 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3388 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3388 3389 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2330 3388 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 1138 3389 [data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3941 [data13_0, data13_1]
noncomputable def data14_1 : Block := childBatch 16 0 144 3942 [data13_1, data13_2]
noncomputable def data14_2 : Block := childBatch 16 0 232 3942 [data13_2, data13_3]
noncomputable def data14_3 : Block := childBatch 16 0 129 3942 [data13_3]

noncomputable def data15_0 : Block := childBatch 16 0 0 3755 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3755 3755 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2978 3755 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2025 3755 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 1075 3756 [data14_3]

noncomputable def data16_0 : Block := childBatch 16 0 0 3537 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3537 3537 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3307 3537 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2726 3537 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 1841 3537 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 966 3538 [data15_4]

noncomputable def data17_0 : Block := childBatch 16 0 0 3444 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 628 3444 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 797 3445 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 694 3444 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 494 3444 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 268 3445 [data16_5]

noncomputable def data18_0 : Block := childBatch 16 0 0 3851 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 1328 3851 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 2028 3851 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2499 3851 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 3017 3852 [data17_4, data17_5]

noncomputable def data19_0 : Block := childBatch 16 0 0 3299 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1169 3299 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1911 3299 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 2487 3300 [data18_3, data18_4]

noncomputable def data20_0 : Block := childBatch 16 0 0 3553 [data19_0, data19_1, data19_2]
noncomputable def data20_1 : Block := childBatch 16 0 243 3553 [data19_2, data19_3]

noncomputable def data21_0 : Block := childBatch 16 0 0 3465 [data20_0, data20_1]

noncomputable def data22_0 : Block := childBatch 16 0 0 1735 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 694 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 166 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 26 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 1 [data25_0]

