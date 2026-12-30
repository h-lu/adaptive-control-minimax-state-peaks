module

public import PeakReview.Proofs.Edge16S096.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 304 4003 [Edge16S096.data23_24]
noncomputable def data0_1 : Block := childBatch 16 0 4307 4003 [Edge16S096.data23_24, Edge16S096.data23_25]
noncomputable def data0_2 : Block := childBatch 16 0 3748 4004 [Edge16S096.data23_25, Edge16S096.data23_26]
noncomputable def data0_3 : Block := childBatch 16 0 3062 4003 [Edge16S096.data23_26, Edge16S096.data23_27]
noncomputable def data0_4 : Block := childBatch 16 0 2556 4003 [Edge16S096.data23_27, Edge16S096.data23_28]
noncomputable def data0_5 : Block := childBatch 16 0 1967 4004 [Edge16S096.data23_28, Edge16S096.data23_29]
noncomputable def data0_6 : Block := childBatch 16 0 1299 4003 [Edge16S096.data23_29, Edge16S096.data23_30]
noncomputable def data0_7 : Block := childBatch 16 0 437 4003 [Edge16S096.data23_30]
noncomputable def data0_8 : Block := childBatch 16 0 4440 4004 [Edge16S096.data23_30, Edge16S096.data23_31]
noncomputable def data0_9 : Block := childBatch 16 0 3574 4003 [Edge16S096.data23_31, Edge16S096.data23_32]
noncomputable def data0_10 : Block := childBatch 16 0 2693 4004 [Edge16S096.data23_32, Edge16S096.data23_33]

noncomputable def data1_0 : Block := childBatch 16 0 0 3906 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3906 3906 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 3162 3907 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 2382 3906 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 1830 3906 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 1343 3907 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 810 3906 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 259 3907 [data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 4166 3906 [data0_6, data0_7]
noncomputable def data1_9 : Block := childBatch 16 0 3463 3906 [data0_7, data0_8]
noncomputable def data1_10 : Block := childBatch 16 0 2637 3907 [data0_8, data0_9]
noncomputable def data1_11 : Block := childBatch 16 0 1835 3906 [data0_9, data0_10]
noncomputable def data1_12 : Block := childBatch 16 0 865 3907 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3828 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3828 3829 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3345 3828 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 2848 3829 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 2327 3829 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 1923 3828 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 1518 3829 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 968 3828 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 269 3829 [data1_7]
noncomputable def data2_9 : Block := childBatch 16 0 4098 3829 [data1_7, data1_8]
noncomputable def data2_10 : Block := childBatch 16 0 3290 3828 [data1_8, data1_9]
noncomputable def data2_11 : Block := childBatch 16 0 2561 3829 [data1_9, data1_10]
noncomputable def data2_12 : Block := childBatch 16 0 2043 3828 [data1_10, data1_11]
noncomputable def data2_13 : Block := childBatch 16 0 1421 3829 [data1_11, data1_12]
noncomputable def data2_14 : Block := childBatch 16 0 716 3829 [data1_12]

noncomputable def data3_0 : Block := childBatch 16 0 0 3952 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 263 3952 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 599 3953 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 791 3952 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 884 3953 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 949 3952 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 988 3952 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 941 3953 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 830 3952 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 425 3953 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 241 3952 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 37 3952 [data2_11, data2_12]
noncomputable def data3_12 : Block := childBatch 16 0 79 3953 [data2_12, data2_13]
noncomputable def data3_13 : Block := childBatch 16 0 121 3952 [data2_13, data2_14]
noncomputable def data3_14 : Block := childBatch 16 0 18 3953 [data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3926 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 556 3926 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 1166 3926 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 1644 3926 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 1947 3926 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 2144 3926 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 2283 3927 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 2169 3926 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 2036 3926 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 1833 3926 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 1823 3926 [data3_10, data3_11]
noncomputable def data4_11 : Block := childBatch 16 0 1861 3926 [data3_11, data3_12]
noncomputable def data4_12 : Block := childBatch 16 0 2339 3926 [data3_12, data3_13]
noncomputable def data4_13 : Block := childBatch 16 0 2909 3927 [data3_13, data3_14]

noncomputable def data5_0 : Block := childBatch 16 0 0 3810 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 720 3810 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 1506 3810 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 2280 3810 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 2919 3810 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 3384 3810 [data4_5, data4_6, data4_7]
noncomputable def data5_6 : Block := childBatch 16 0 185 3810 [data4_7, data4_8]
noncomputable def data5_7 : Block := childBatch 16 0 342 3810 [data4_8, data4_9]
noncomputable def data5_8 : Block := childBatch 16 0 625 3810 [data4_9, data4_10]
noncomputable def data5_9 : Block := childBatch 16 0 1058 3810 [data4_10, data4_11]
noncomputable def data5_10 : Block := childBatch 16 0 1500 3810 [data4_11, data4_12]
noncomputable def data5_11 : Block := childBatch 16 0 2157 3810 [data4_12, data4_13]

noncomputable def data6_0 : Block := childBatch 16 0 0 3623 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1575 3623 [data5_1, data5_2, data5_3]
noncomputable def data6_2 : Block := childBatch 16 0 323 3623 [data5_3, data5_4]
noncomputable def data6_3 : Block := childBatch 16 0 1530 3624 [data5_4, data5_5, data5_6]
noncomputable def data6_4 : Block := childBatch 16 0 425 3623 [data5_6, data5_7]
noncomputable def data6_5 : Block := childBatch 16 0 1451 3623 [data5_7, data5_8]
noncomputable def data6_6 : Block := childBatch 16 0 2427 3623 [data5_8, data5_9, data5_10]
noncomputable def data6_7 : Block := childBatch 16 0 978 3624 [data5_10, data5_11]

noncomputable def data7_0 : Block := childBatch 16 0 0 4023 [data6_0, data6_1, data6_2]
noncomputable def data7_1 : Block := childBatch 16 0 953 4024 [data6_2, data6_3, data6_4, data6_5]
noncomputable def data7_2 : Block := childBatch 16 0 449 4024 [data6_5, data6_6, data6_7]

noncomputable def data8_0 : Block := childBatch 16 0 0 2451 [data7_0, data7_1]
noncomputable def data8_1 : Block := childBatch 16 0 1117 2451 [data7_1, data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 1216 [data8_0, data8_1]

noncomputable def data10_0 : Block := childBatch 16 0 0 101 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 5 [data10_0]

