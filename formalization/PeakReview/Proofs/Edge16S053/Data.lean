module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S053
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4863 1042 [Edge16.data19_8]

noncomputable def data1_0 : Block := childBatch 16 0 0 1586 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2060 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2546 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 2865 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3559 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2635 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2635 2635 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 3957 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 30 3957 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3837 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3837 3837 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 1972 3837 [data7_1]

noncomputable def data9_0 : Block := childBatch 16 0 0 3684 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3684 3685 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2613 3684 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1351 3685 [data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 3402 [data9_0]
noncomputable def data10_1 : Block := childBatch 16 0 3402 3402 [data9_0, data9_1]
noncomputable def data10_2 : Block := childBatch 16 0 2789 3402 [data9_1, data9_2]
noncomputable def data10_3 : Block := childBatch 16 0 1933 3402 [data9_2, data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 1013 3403 [data9_3]

noncomputable def data11_0 : Block := childBatch 16 0 0 3959 [data10_0, data10_1]
noncomputable def data11_1 : Block := childBatch 16 0 946 3959 [data10_1, data10_2]
noncomputable def data11_2 : Block := childBatch 16 0 1913 3959 [data10_2, data10_3]
noncomputable def data11_3 : Block := childBatch 16 0 2674 3960 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3904 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3904 3904 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3608 3904 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3608 3904 [data11_2, data11_3]

noncomputable def data13_0 : Block := childBatch 16 0 0 3751 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3751 3751 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2849 3751 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 1833 3751 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 895 3751 [data12_3]

noncomputable def data14_0 : Block := childBatch 16 0 0 3963 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3963 3963 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3302 3963 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2484 3963 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1693 3963 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 865 3964 [data13_4]

noncomputable def data15_0 : Block := childBatch 16 0 0 3720 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3720 3721 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2695 3721 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1358 3721 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 29 3721 [data14_3]
noncomputable def data15_5 : Block := childBatch 16 0 3750 3721 [data14_3, data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 2477 3721 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 1341 3721 [data14_5]

noncomputable def data16_0 : Block := childBatch 16 0 0 3885 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3885 3885 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3726 3885 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 3369 3885 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2835 3885 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2309 3885 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1649 3885 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 1158 3885 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 615 3886 [data15_7]

noncomputable def data17_0 : Block := childBatch 16 0 0 3686 [data16_0, data16_1]
noncomputable def data17_1 : Block := childBatch 16 0 109 3687 [data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3796 3686 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 3633 3687 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 3368 3686 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 2914 3687 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 2391 3686 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 1889 3687 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 1294 3686 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 702 3687 [data16_8]

noncomputable def data18_0 : Block := childBatch 16 0 0 3958 [data17_0, data17_1]
noncomputable def data18_1 : Block := childBatch 16 0 923 3958 [data17_1, data17_2]
noncomputable def data18_2 : Block := childBatch 16 0 1542 3958 [data17_2, data17_3]
noncomputable def data18_3 : Block := childBatch 16 0 1784 3958 [data17_3, data17_4]
noncomputable def data18_4 : Block := childBatch 16 0 2144 3958 [data17_4, data17_5]
noncomputable def data18_5 : Block := childBatch 16 0 2369 3958 [data17_5, data17_6]
noncomputable def data18_6 : Block := childBatch 16 0 2577 3958 [data17_6, data17_7]
noncomputable def data18_7 : Block := childBatch 16 0 2977 3958 [data17_7, data17_8]
noncomputable def data18_8 : Block := childBatch 16 0 3345 3958 [data17_8, data17_9]

noncomputable def data19_0 : Block := childBatch 16 0 0 3698 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 834 3699 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 1438 3698 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 1840 3699 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 2124 3698 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 2395 3699 [data18_5, data18_6]
noncomputable def data19_6 : Block := childBatch 16 0 2705 3698 [data18_6, data18_7]
noncomputable def data19_7 : Block := childBatch 16 0 3003 3699 [data18_7, data18_8]

noncomputable def data20_0 : Block := childBatch 16 0 0 3998 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 1658 3998 [data19_1, data19_2, data19_3]
noncomputable def data20_2 : Block := childBatch 16 0 508 3998 [data19_3, data19_4]
noncomputable def data20_3 : Block := childBatch 16 0 1941 3998 [data19_4, data19_5, data19_6]
noncomputable def data20_4 : Block := childBatch 16 0 938 3999 [data19_6, data19_7]

noncomputable def data21_0 : Block := childBatch 16 0 0 3120 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 869 3121 [data20_1, data20_2]
noncomputable def data21_2 : Block := childBatch 16 0 1302 3120 [data20_2, data20_3]
noncomputable def data21_3 : Block := childBatch 16 0 1662 3121 [data20_3, data20_4]

noncomputable def data22_0 : Block := childBatch 16 0 0 3829 [data21_0, data21_1, data21_2]
noncomputable def data22_1 : Block := childBatch 16 0 303 3830 [data21_2, data21_3]

noncomputable def data23_0 : Block := childBatch 16 0 0 2603 [data22_0, data22_1]
noncomputable def data23_1 : Block := childBatch 16 0 425 2603 [data22_1]

noncomputable def data24_0 : Block := childBatch 16 0 0 3465 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 2534 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 1639 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 952 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 213 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 7 [data28_0]

