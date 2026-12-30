module

public import PeakReview.Proofs.Edge16S084.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 3166 3828 [Edge16S084.data21_13, Edge16S084.data21_14]
noncomputable def data0_1 : Block := childBatch 16 0 3262 3828 [Edge16S084.data21_14, Edge16S084.data21_15]
noncomputable def data0_2 : Block := childBatch 16 0 3242 3828 [Edge16S084.data21_15, Edge16S084.data21_16]
noncomputable def data0_3 : Block := childBatch 16 0 3249 3828 [Edge16S084.data21_16, Edge16S084.data21_17]
noncomputable def data0_4 : Block := childBatch 16 0 3229 3828 [Edge16S084.data21_17, Edge16S084.data21_18]
noncomputable def data0_5 : Block := childBatch 16 0 3285 3828 [Edge16S084.data21_18, Edge16S084.data21_19]
noncomputable def data0_6 : Block := childBatch 16 0 3474 3828 [Edge16S084.data21_19, Edge16S084.data21_20]
noncomputable def data0_7 : Block := childBatch 16 0 3702 3828 [Edge16S084.data21_20, Edge16S084.data21_21]
noncomputable def data0_8 : Block := childBatch 16 0 3765 3828 [Edge16S084.data21_21, Edge16S084.data21_22]
noncomputable def data0_9 : Block := childBatch 16 0 3706 3828 [Edge16S084.data21_22, Edge16S084.data21_23]
noncomputable def data0_10 : Block := childBatch 16 0 3732 3828 [Edge16S084.data21_23, Edge16S084.data21_24]
noncomputable def data0_11 : Block := childBatch 16 0 3804 3828 [Edge16S084.data21_24, Edge16S084.data21_25, Edge16S084.data21_26]
noncomputable def data0_12 : Block := childBatch 16 0 68 3829 [Edge16S084.data21_26]

noncomputable def data1_0 : Block := childBatch 16 0 0 3768 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 45 3769 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 12 3769 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 96 3769 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 154 3769 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 193 3769 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 307 3768 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 377 3769 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 254 3769 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 145 3769 [data0_9, data0_10]
noncomputable def data1_10 : Block := childBatch 16 0 52 3769 [data0_10, data0_11]
noncomputable def data1_11 : Block := childBatch 16 0 33 3769 [data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 3802 3769 [data0_11, data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3927 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3927 3927 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3837 3927 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3342 3927 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3021 3928 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2627 3927 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2474 3927 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2324 3927 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 2093 3927 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1959 3928 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 1744 3927 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 1504 3927 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 877 3927 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 473 3928 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3945 [data2_0]
noncomputable def data3_1 : Block := childBatch 16 0 3945 3946 [data2_0, data2_1]
noncomputable def data3_2 : Block := childBatch 16 0 3579 3946 [data2_1, data2_2]
noncomputable def data3_3 : Block := childBatch 16 0 2898 3946 [data2_2, data2_3]
noncomputable def data3_4 : Block := childBatch 16 0 2405 3946 [data2_3, data2_4]
noncomputable def data3_5 : Block := childBatch 16 0 1884 3945 [data2_4, data2_5]
noncomputable def data3_6 : Block := childBatch 16 0 1404 3946 [data2_5, data2_6]
noncomputable def data3_7 : Block := childBatch 16 0 919 3946 [data2_6, data2_7]
noncomputable def data3_8 : Block := childBatch 16 0 404 3946 [data2_7]
noncomputable def data3_9 : Block := childBatch 16 0 4350 3946 [data2_7, data2_8]
noncomputable def data3_10 : Block := childBatch 16 0 3642 3945 [data2_8, data2_9]
noncomputable def data3_11 : Block := childBatch 16 0 3013 3946 [data2_9, data2_10]
noncomputable def data3_12 : Block := childBatch 16 0 2471 3946 [data2_10, data2_11]
noncomputable def data3_13 : Block := childBatch 16 0 1884 3946 [data2_11, data2_12]
noncomputable def data3_14 : Block := childBatch 16 0 1127 3946 [data2_12, data2_13]
noncomputable def data3_15 : Block := childBatch 16 0 634 3946 [data2_13]

noncomputable def data4_0 : Block := childBatch 16 0 0 3841 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 114 3842 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 501 3842 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 855 3842 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1091 3842 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 1169 3842 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 1211 3842 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 1201 3842 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 1001 3841 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 814 3842 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 612 3842 [data3_10, data3_11]
noncomputable def data4_11 : Block := childBatch 16 0 264 3842 [data3_11, data3_12]
noncomputable def data4_12 : Block := childBatch 16 0 182 3842 [data3_12, data3_13]
noncomputable def data4_13 : Block := childBatch 16 0 164 3842 [data3_13, data3_14]
noncomputable def data4_14 : Block := childBatch 16 0 117 3842 [data3_14, data3_15]
noncomputable def data4_15 : Block := childBatch 16 0 46 3842 [data3_15]

noncomputable def data5_0 : Block := childBatch 16 0 0 3937 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 372 3938 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 924 3938 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 1500 3938 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 1966 3938 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 2521 3937 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 3028 3938 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 3460 3938 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 3400 3938 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 3439 3938 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 16 0 3296 3937 [data4_10, data4_11]
noncomputable def data5_11 : Block := childBatch 16 0 3102 3938 [data4_11, data4_12]
noncomputable def data5_12 : Block := childBatch 16 0 3119 3938 [data4_12, data4_13]
noncomputable def data5_13 : Block := childBatch 16 0 3208 3938 [data4_13, data4_14]
noncomputable def data5_14 : Block := childBatch 16 0 3287 3938 [data4_14, data4_15]

noncomputable def data6_0 : Block := childBatch 16 0 0 3789 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 352 3789 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 714 3789 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 1382 3789 [data5_3, data5_4]
noncomputable def data6_4 : Block := childBatch 16 0 2329 3789 [data5_4, data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 16 0 985 3789 [data5_6, data5_7]
noncomputable def data6_6 : Block := childBatch 16 0 1923 3789 [data5_7, data5_8]
noncomputable def data6_7 : Block := childBatch 16 0 2893 3789 [data5_8, data5_9, data5_10]
noncomputable def data6_8 : Block := childBatch 16 0 347 3789 [data5_10, data5_11]
noncomputable def data6_9 : Block := childBatch 16 0 838 3789 [data5_11, data5_12]
noncomputable def data6_10 : Block := childBatch 16 0 1299 3789 [data5_12, data5_13]
noncomputable def data6_11 : Block := childBatch 16 0 1941 3790 [data5_13, data5_14]

noncomputable def data7_0 : Block := childBatch 16 0 0 3800 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1613 3801 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 1453 3801 [data6_3, data6_4, data6_5, data6_6]
noncomputable def data7_3 : Block := childBatch 16 0 421 3801 [data6_6, data6_7, data6_8]
noncomputable def data7_4 : Block := childBatch 16 0 236 3801 [data6_8, data6_9, data6_10]
noncomputable def data7_5 : Block := childBatch 16 0 84 3801 [data6_10, data6_11]

noncomputable def data8_0 : Block := childBatch 16 0 0 2954 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 933 2954 [data7_1, data7_2, data7_3]
noncomputable def data8_2 : Block := childBatch 16 0 1113 2954 [data7_3, data7_4, data7_5]

noncomputable def data9_0 : Block := childBatch 16 0 0 3711 [data8_0, data8_1, data8_2]

noncomputable def data10_0 : Block := childBatch 16 0 0 1066 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 379 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 80 [data11_0]

