module

public import PeakReview.Proofs.Edge16S020.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1973 3751 [Edge16S020.data22_48, Edge16S020.data22_49]
noncomputable def data0_1 : Block := childBatch 16 0 1773 3751 [Edge16S020.data22_49, Edge16S020.data22_50]
noncomputable def data0_2 : Block := childBatch 16 0 1546 3751 [Edge16S020.data22_50, Edge16S020.data22_51]
noncomputable def data0_3 : Block := childBatch 16 0 1287 3751 [Edge16S020.data22_51, Edge16S020.data22_52]
noncomputable def data0_4 : Block := childBatch 16 0 1129 3751 [Edge16S020.data22_52, Edge16S020.data22_53]
noncomputable def data0_5 : Block := childBatch 16 0 925 3751 [Edge16S020.data22_53, Edge16S020.data22_54]
noncomputable def data0_6 : Block := childBatch 16 0 661 3751 [Edge16S020.data22_54, Edge16S020.data22_55]
noncomputable def data0_7 : Block := childBatch 16 0 422 3751 [Edge16S020.data22_55, Edge16S020.data22_56]
noncomputable def data0_8 : Block := childBatch 16 0 45 3751 [Edge16S020.data22_56]
noncomputable def data0_9 : Block := childBatch 16 0 3796 3751 [Edge16S020.data22_56, Edge16S020.data22_57]
noncomputable def data0_10 : Block := childBatch 16 0 3412 3751 [Edge16S020.data22_57, Edge16S020.data22_58]
noncomputable def data0_11 : Block := childBatch 16 0 2997 3751 [Edge16S020.data22_58, Edge16S020.data22_59]
noncomputable def data0_12 : Block := childBatch 16 0 2626 3752 [Edge16S020.data22_59, Edge16S020.data22_60]

noncomputable def data1_0 : Block := childBatch 16 0 0 3983 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 142 3984 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 329 3983 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 723 3984 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 936 3984 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 925 3983 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 878 3984 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 771 3983 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 761 3984 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 695 3984 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 400 3983 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 184 3984 [data0_11, data0_12]
noncomputable def data1_12 : Block := childBatch 16 0 86 3984 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3881 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3881 3882 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3461 3882 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2983 3882 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2403 3882 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 1948 3882 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1481 3882 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 899 3882 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 351 3882 [data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 4233 3882 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 3771 3882 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 2969 3882 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 2199 3882 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 1472 3882 [data1_11, data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 671 3882 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3932 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 19 3933 [data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3952 3932 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 3772 3933 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 3684 3932 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 3501 3933 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 3240 3932 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 2932 3933 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 2595 3932 [data2_7, data2_8]
noncomputable def data3_9 : Block := childBatch 16 0 2389 3933 [data2_8, data2_9]
noncomputable def data3_10 : Block := childBatch 16 0 2056 3932 [data2_9, data2_10]
noncomputable def data3_11 : Block := childBatch 16 0 1630 3933 [data2_10, data2_11]
noncomputable def data3_12 : Block := childBatch 16 0 1231 3932 [data2_11, data2_12]
noncomputable def data3_13 : Block := childBatch 16 0 912 3933 [data2_12, data2_13]
noncomputable def data3_14 : Block := childBatch 16 0 532 3932 [data2_13, data2_14]
noncomputable def data3_15 : Block := childBatch 16 0 93 3933 [data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3902 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 268 3902 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 437 3903 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 597 3902 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 746 3903 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 738 3902 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 562 3902 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 178 3903 [data3_7]
noncomputable def data4_8 : Block := childBatch 16 0 4081 3902 [data3_7, data3_8]
noncomputable def data4_9 : Block := childBatch 16 0 3814 3903 [data3_8, data3_9]
noncomputable def data4_10 : Block := childBatch 16 0 3324 3902 [data3_9, data3_10]
noncomputable def data4_11 : Block := childBatch 16 0 2817 3902 [data3_10, data3_11]
noncomputable def data4_12 : Block := childBatch 16 0 2338 3903 [data3_11, data3_12]
noncomputable def data4_13 : Block := childBatch 16 0 1887 3902 [data3_12, data3_13]
noncomputable def data4_14 : Block := childBatch 16 0 1387 3903 [data3_13, data3_14]
noncomputable def data4_15 : Block := childBatch 16 0 826 3902 [data3_14, data3_15]
noncomputable def data4_16 : Block := childBatch 16 0 302 3903 [data3_15]

noncomputable def data5_0 : Block := childBatch 16 0 0 4023 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1122 4024 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 2396 4024 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 16 0 972 4024 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 16 0 2233 4024 [data4_5, data4_6, data4_7]
noncomputable def data5_5 : Block := childBatch 16 0 546 4024 [data4_7, data4_8]
noncomputable def data5_6 : Block := childBatch 16 0 1653 4024 [data4_8, data4_9]
noncomputable def data5_7 : Block := childBatch 16 0 2351 4024 [data4_9, data4_10]
noncomputable def data5_8 : Block := childBatch 16 0 2790 4024 [data4_10, data4_11, data4_12]
noncomputable def data5_9 : Block := childBatch 16 0 306 4024 [data4_12, data4_13]
noncomputable def data5_10 : Block := childBatch 16 0 1074 4024 [data4_13, data4_14]
noncomputable def data5_11 : Block := childBatch 16 0 1856 4024 [data4_14, data4_15]
noncomputable def data5_12 : Block := childBatch 16 0 2620 4024 [data4_15, data4_16]

noncomputable def data6_0 : Block := childBatch 16 0 0 3905 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 2012 3906 [data5_1, data5_2, data5_3, data5_4]
noncomputable def data6_2 : Block := childBatch 16 0 125 3906 [data5_4, data5_5]
noncomputable def data6_3 : Block := childBatch 16 0 1967 3906 [data5_5, data5_6, data5_7]
noncomputable def data6_4 : Block := childBatch 16 0 1090 3905 [data5_7, data5_8]
noncomputable def data6_5 : Block := childBatch 16 0 2345 3906 [data5_8, data5_9, data5_10]
noncomputable def data6_6 : Block := childBatch 16 0 711 3906 [data5_10, data5_11]
noncomputable def data6_7 : Block := childBatch 16 0 1725 3906 [data5_11, data5_12]

noncomputable def data7_0 : Block := childBatch 16 0 0 3029 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 688 3030 [data6_2, data6_3, data6_4]
noncomputable def data7_2 : Block := childBatch 16 0 876 3030 [data6_4, data6_5, data6_6]
noncomputable def data7_3 : Block := childBatch 16 0 392 3030 [data6_6, data6_7]

noncomputable def data8_0 : Block := childBatch 16 0 0 3272 [data7_0, data7_1, data7_2, data7_3]

noncomputable def data9_0 : Block := childBatch 16 0 0 340 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 10 [data9_0]

