module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1155 1042 [Edge16.data19_2]

noncomputable def data1_0 : Block := childBatch 16 0 0 1436 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2017 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2489 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2930 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3862 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2882 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2882 2882 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2946 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2946 2947 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1494 2947 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3167 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3167 3167 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2090 3167 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1013 3168 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3295 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3295 3296 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2503 3295 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1701 3296 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 841 3296 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3818 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 62 3819 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 62 3819 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 50 3819 [data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 3869 3819 [data9_3, data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3816 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 75 3817 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 167 3816 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 100 3817 [data10_3, data10_4]
noncomputable def data11_4 : Block := childBatch 16 0 88 3817 [data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3714 [data11_0, data11_1]
noncomputable def data12_1 : Block := childBatch 16 0 12 3714 [data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3726 3714 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3685 3714 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3578 3715 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3421 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3421 3422 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2570 3422 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 1737 3421 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1144 3422 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 505 3422 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3572 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3572 3572 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 2949 3572 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2380 3572 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1822 3572 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1212 3572 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 599 3572 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3732 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3732 3733 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 3330 3732 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 2931 3733 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 2294 3732 [data14_3, data14_4]
noncomputable def data15_5 : Block := childBatch 16 0 1658 3733 [data14_4, data14_5]
noncomputable def data15_6 : Block := childBatch 16 0 1034 3732 [data14_5, data14_6]
noncomputable def data15_7 : Block := childBatch 16 0 438 3733 [data14_6]

noncomputable def data16_0 : Block := childBatch 16 0 0 3773 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3773 3773 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3441 3773 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3128 3773 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2542 3774 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2130 3773 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1532 3773 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 974 3773 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 556 3774 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3994 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 283 3994 [data16_1, data16_2]
noncomputable def data17_2 : Block := childBatch 16 0 464 3995 [data16_2, data16_3]
noncomputable def data17_3 : Block := childBatch 16 0 461 3994 [data16_3, data16_4]
noncomputable def data17_4 : Block := childBatch 16 0 455 3994 [data16_4, data16_5]
noncomputable def data17_5 : Block := childBatch 16 0 524 3995 [data16_5, data16_6]
noncomputable def data17_6 : Block := childBatch 16 0 510 3994 [data16_6, data16_7]
noncomputable def data17_7 : Block := childBatch 16 0 391 3994 [data16_7, data16_8]
noncomputable def data17_8 : Block := childBatch 16 0 290 3995 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3609 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 767 3609 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1028 3609 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 1175 3609 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 1143 3609 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 1001 3609 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 867 3609 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 625 3609 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 475 3609 [data17_8]

noncomputable def data19_0 : Block := childBatch 16 0 0 3882 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 1884 3883 [data18_1, data18_2, data18_3]
noncomputable def data19_2 : Block := childBatch 16 0 633 3883 [data18_3, data18_4]
noncomputable def data19_3 : Block := childBatch 16 0 1945 3882 [data18_4, data18_5, data18_6]
noncomputable def data19_4 : Block := childBatch 16 0 585 3883 [data18_6, data18_7]
noncomputable def data19_5 : Block := childBatch 16 0 1788 3883 [data18_7, data18_8]

noncomputable def data20_0 : Block := childBatch 16 0 0 3724 [data19_0, data19_1, data19_2]
noncomputable def data20_1 : Block := childBatch 16 0 846 3725 [data19_2, data19_3, data19_4]
noncomputable def data20_2 : Block := childBatch 16 0 861 3725 [data19_4, data19_5]

noncomputable def data21_0 : Block := childBatch 16 0 0 3368 [data20_0, data20_1, data20_2]

noncomputable def data22_0 : Block := childBatch 16 0 0 1237 [data21_0]

noncomputable def data23_0 : Block := childBatch 16 0 0 359 [data22_0]

noncomputable def data24_0 : Block := childBatch 16 0 0 97 [data23_0]

noncomputable def data25_0 : Block := childBatch 16 0 0 21 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 4 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 2 [data26_0]

