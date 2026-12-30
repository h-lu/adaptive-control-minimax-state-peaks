module

public import PeakReview.Proofs.Edge16S020.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3751 [Edge16S020.data22_0]
noncomputable def data0_1 : Block := childBatch 16 0 3751 3751 [Edge16S020.data22_0, Edge16S020.data22_1]
noncomputable def data0_2 : Block := childBatch 16 0 3402 3751 [Edge16S020.data22_1, Edge16S020.data22_2]
noncomputable def data0_3 : Block := childBatch 16 0 3134 3751 [Edge16S020.data22_2, Edge16S020.data22_3]
noncomputable def data0_4 : Block := childBatch 16 0 2829 3751 [Edge16S020.data22_3, Edge16S020.data22_4]
noncomputable def data0_5 : Block := childBatch 16 0 2526 3751 [Edge16S020.data22_4, Edge16S020.data22_5]
noncomputable def data0_6 : Block := childBatch 16 0 2207 3751 [Edge16S020.data22_5, Edge16S020.data22_6]
noncomputable def data0_7 : Block := childBatch 16 0 2012 3751 [Edge16S020.data22_6, Edge16S020.data22_7]
noncomputable def data0_8 : Block := childBatch 16 0 1730 3751 [Edge16S020.data22_7, Edge16S020.data22_8]
noncomputable def data0_9 : Block := childBatch 16 0 1470 3751 [Edge16S020.data22_8, Edge16S020.data22_9]
noncomputable def data0_10 : Block := childBatch 16 0 1256 3751 [Edge16S020.data22_9, Edge16S020.data22_10]
noncomputable def data0_11 : Block := childBatch 16 0 1042 3751 [Edge16S020.data22_10, Edge16S020.data22_11]
noncomputable def data0_12 : Block := childBatch 16 0 838 3752 [Edge16S020.data22_11, Edge16S020.data22_12]

noncomputable def data1_0 : Block := childBatch 16 0 0 3796 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3796 3797 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3559 3796 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3511 3797 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3502 3796 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3449 3797 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3423 3796 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 3481 3797 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3430 3796 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 3382 3797 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 3302 3796 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 3375 3797 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 3555 3797 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 4021 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 4021 4021 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3807 4021 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3686 4021 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3464 4022 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 3020 4021 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2452 4021 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2079 4021 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1688 4021 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1401 4022 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1216 4021 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 959 4021 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 718 4021 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 421 4022 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 4011 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 289 4012 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 481 4012 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 387 4012 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 2 4012 [data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 4014 4012 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3652 4012 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 3398 4012 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 3152 4012 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 2899 4012 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 2558 4012 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 2326 4012 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 1790 4012 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 1121 4012 [data2_12, data2_13]
noncomputable def data3_14 : Block := childBatch 16 0 487 4012 [data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3756 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 862 3757 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1417 3757 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1765 3756 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 2021 3757 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2431 3757 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 2776 3757 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 3125 3756 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 3342 3757 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 3400 3757 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 3626 3756 [data3_10, data3_11]
noncomputable def data4_11 : Block := childBatch 16 0 3591 3757 [data3_11, data3_12]
noncomputable def data4_12 : Block := childBatch 16 0 3663 3757 [data3_12, data3_13]
noncomputable def data4_13 : Block := childBatch 16 0 3570 3757 [data3_13, data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3970 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1074 3971 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 2224 3971 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 251 3971 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 1253 3971 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 16 0 2250 3971 [data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 16 0 2901 3971 [data4_7, data4_8, data4_9]
noncomputable def data5_7 : Block := childBatch 16 0 70 3971 [data4_9, data4_10]
noncomputable def data5_8 : Block := childBatch 16 0 689 3971 [data4_10, data4_11]
noncomputable def data5_9 : Block := childBatch 16 0 1351 3971 [data4_11, data4_12]
noncomputable def data5_10 : Block := childBatch 16 0 2167 3971 [data4_12, data4_13]

noncomputable def data6_0 : Block := childBatch 16 0 0 3840 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1628 3840 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 1059 3841 [data5_3, data5_4, data5_5]
noncomputable def data6_3 : Block := childBatch 16 0 399 3840 [data5_5, data5_6]
noncomputable def data6_4 : Block := childBatch 16 0 1515 3841 [data5_6, data5_7]
noncomputable def data6_5 : Block := childBatch 16 0 2372 3840 [data5_7, data5_8, data5_9]
noncomputable def data6_6 : Block := childBatch 16 0 269 3841 [data5_9, data5_10]

noncomputable def data7_0 : Block := childBatch 16 0 0 3146 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 322 3146 [data6_2, data6_3, data6_4]
noncomputable def data7_2 : Block := childBatch 16 0 129 3146 [data6_4, data6_5]
noncomputable def data7_3 : Block := childBatch 16 0 743 3146 [data6_5, data6_6]

noncomputable def data8_0 : Block := childBatch 16 0 0 3873 [data7_0, data7_1, data7_2, data7_3]

noncomputable def data9_0 : Block := childBatch 16 0 0 591 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 47 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 6 [data10_0]

