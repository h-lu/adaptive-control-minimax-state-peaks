module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S064
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3299 1042 [Edge16.data19_10]

noncomputable def data1_0 : Block := childBatch 16 0 0 1563 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2019 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2472 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2834 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3583 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2585 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2585 2585 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3700 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 43 3700 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3490 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3490 3490 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1754 3490 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3357 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3357 3358 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2239 3357 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1145 3358 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3480 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 163 3480 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 278 3480 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 182 3481 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3954 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 1090 3954 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 2138 3954 [data10_2, data10_3]

noncomputable def data12_0 : Block := childBatch 16 0 0 3481 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3481 3481 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3399 3481 [data11_1, data11_2]

noncomputable def data13_0 : Block := childBatch 16 0 0 3872 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3872 3873 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 3807 3873 [data12_1, data12_2]

noncomputable def data14_0 : Block := childBatch 16 0 0 3479 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3479 3479 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2248 3479 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 1119 3479 [data13_2]

noncomputable def data15_0 : Block := childBatch 16 0 0 3432 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3432 3432 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2517 3432 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1666 3432 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 872 3433 [data14_3]

noncomputable def data16_0 : Block := childBatch 16 0 0 3764 [data15_0, data15_1]
noncomputable def data16_1 : Block := childBatch 16 0 104 3764 [data15_1, data15_2]
noncomputable def data16_2 : Block := childBatch 16 0 111 3764 [data15_2, data15_3]
noncomputable def data16_3 : Block := childBatch 16 0 55 3764 [data15_3, data15_4]
noncomputable def data16_4 : Block := childBatch 16 0 36 3765 [data15_4]

noncomputable def data17_0 : Block := childBatch 16 0 0 3479 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 150 3479 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 126 3480 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 99 3479 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 63 3480 [data16_4]

noncomputable def data18_0 : Block := childBatch 16 0 0 3331 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 914 3332 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1592 3332 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2144 3332 [data17_3, data17_4]

noncomputable def data19_0 : Block := childBatch 16 0 0 3641 [data18_0, data18_1, data18_2]
noncomputable def data19_1 : Block := childBatch 16 0 83 3642 [data18_2, data18_3]

noncomputable def data20_0 : Block := childBatch 16 0 0 3152 [data19_0, data19_1]

noncomputable def data21_0 : Block := childBatch 16 0 0 1142 [data20_0]

noncomputable def data22_0 : Block := childBatch 16 0 0 424 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 149 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 55 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 22 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 5 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 1 [data26_0]

