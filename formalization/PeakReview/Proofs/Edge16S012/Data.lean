module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 114 1041 [Edge16.data19_2]

noncomputable def data1_0 : Block := childBatch 16 0 0 1612 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2229 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2741 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3472 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 2503 [data4_0]
noncomputable def data5_1 : Block := childBatch 16 0 2503 2503 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 3806 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 22 3806 [data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 3815 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 3815 3816 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1950 3816 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3863 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3863 3863 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2627 3863 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1353 3864 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3683 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3683 3683 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2946 3684 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 2002 3683 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 1034 3684 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3982 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 259 3982 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 422 3982 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 362 3982 [data9_3, data9_4]
noncomputable def data10_4 : Block := childBatch 16 0 233 3982 [data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3915 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3915 3915 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3376 3915 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3100 3915 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3034 3915 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3994 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3994 3995 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3683 3994 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3488 3995 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3412 3995 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3614 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3614 3614 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2682 3615 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 1794 3614 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1212 3614 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 642 3615 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3838 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3838 3839 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3252 3839 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2463 3838 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1720 3839 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1112 3839 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 493 3839 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3952 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3952 3952 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3245 3953 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2652 3952 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 1930 3952 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1309 3953 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 820 3952 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 356 3953 [data14_6]

noncomputable def data16_0 : Block := childBatch 16 0 0 3894 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3894 3894 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3486 3894 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3002 3894 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2435 3894 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 1813 3894 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1242 3894 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 738 3894 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 299 3894 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3931 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 90 3931 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 273 3931 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 345 3931 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 307 3932 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 217 3931 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 167 3931 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 16 0 93 3931 [data16_7, data16_8]
noncomputable def data17_8 : Block := childBatch 16 0 30 3932 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 4022 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 1091 4022 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 2078 4022 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 2751 4022 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 3108 4022 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 3396 4022 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 3538 4022 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 3758 4023 [data17_7, data17_8]

noncomputable def data19_0 : Block := childBatch 16 0 0 3948 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1022 3948 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1730 3948 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 2431 3948 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 2877 3948 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 3132 3948 [data18_5, data18_6]
noncomputable def data19_6 : Block := childBatch 16 0 3594 3948 [data18_6, data18_7]

noncomputable def data20_0 : Block := childBatch 16 0 0 3990 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1648 3990 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 2718 3990 [data19_2, data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 419 3990 [data19_4, data19_5]
noncomputable def data20_4 : Block := childBatch 16 0 1464 3991 [data19_5, data19_6]

noncomputable def data21_0 : Block := childBatch 16 0 0 3302 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1861 3302 [data20_1, data20_2, data20_3]
noncomputable def data21_2 : Block := childBatch 16 0 806 3303 [data20_3, data20_4]

noncomputable def data22_0 : Block := childBatch 16 0 0 1852 [data21_0, data21_1, data21_2]

noncomputable def data23_0 : Block := childBatch 16 0 0 810 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 257 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 141 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 40 [data25_0]

