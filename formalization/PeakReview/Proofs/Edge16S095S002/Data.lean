module

public import PeakReview.Proofs.Edge16S095.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1166 3871 [Edge16S095.data24_29, Edge16S095.data24_30]
noncomputable def data0_1 : Block := childBatch 16 0 1123 3872 [Edge16S095.data24_30, Edge16S095.data24_31]
noncomputable def data0_2 : Block := childBatch 16 0 1026 3872 [Edge16S095.data24_31, Edge16S095.data24_32]
noncomputable def data0_3 : Block := childBatch 16 0 869 3872 [Edge16S095.data24_32, Edge16S095.data24_33]
noncomputable def data0_4 : Block := childBatch 16 0 402 3872 [Edge16S095.data24_33]
noncomputable def data0_5 : Block := childBatch 16 0 4274 3872 [Edge16S095.data24_33, Edge16S095.data24_34]
noncomputable def data0_6 : Block := childBatch 16 0 3858 3872 [Edge16S095.data24_34, Edge16S095.data24_35]
noncomputable def data0_7 : Block := childBatch 16 0 3490 3872 [Edge16S095.data24_35, Edge16S095.data24_36]
noncomputable def data0_8 : Block := childBatch 16 0 3205 3872 [Edge16S095.data24_36, Edge16S095.data24_37]
noncomputable def data0_9 : Block := childBatch 16 0 2680 3872 [Edge16S095.data24_37, Edge16S095.data24_38]
noncomputable def data0_10 : Block := childBatch 16 0 2182 3872 [Edge16S095.data24_38, Edge16S095.data24_39]
noncomputable def data0_11 : Block := childBatch 16 0 1441 3872 [Edge16S095.data24_39, Edge16S095.data24_40]
noncomputable def data0_12 : Block := childBatch 16 0 698 3872 [Edge16S095.data24_40]

noncomputable def data1_0 : Block := childBatch 16 0 0 3822 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 185 3822 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 171 3822 [data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 3993 3822 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 3734 3822 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 16 0 3629 3822 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 16 0 3493 3822 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 16 0 3454 3822 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 16 0 3439 3822 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 16 0 3323 3822 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 16 0 2956 3822 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 16 0 2380 3822 [data0_10, data0_11]
noncomputable def data1_12 : Block := childBatch 16 0 1706 3822 [data0_11, data0_12]
noncomputable def data1_13 : Block := childBatch 16 0 911 3823 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3989 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 740 3990 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 1409 3990 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 1895 3990 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 2017 3990 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 2591 3990 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 3307 3989 [data1_6, data1_7, data1_8]
noncomputable def data2_7 : Block := childBatch 16 0 304 3990 [data1_8, data1_9]
noncomputable def data2_8 : Block := childBatch 16 0 560 3990 [data1_9, data1_10]
noncomputable def data2_9 : Block := childBatch 16 0 728 3990 [data1_10, data1_11]
noncomputable def data2_10 : Block := childBatch 16 0 743 3990 [data1_11, data1_12]
noncomputable def data2_11 : Block := childBatch 16 0 598 3990 [data1_12, data1_13]
noncomputable def data2_12 : Block := childBatch 16 0 305 3990 [data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3907 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 764 3908 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1505 3908 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1967 3908 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 2316 3907 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 2788 3908 [data2_5, data2_6, data2_7]
noncomputable def data3_6 : Block := childBatch 16 0 44 3908 [data2_7, data2_8]
noncomputable def data3_7 : Block := childBatch 16 0 461 3908 [data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 698 3907 [data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 827 3908 [data2_10, data2_11]
noncomputable def data3_10 : Block := childBatch 16 0 712 3908 [data2_11, data2_12]
noncomputable def data3_11 : Block := childBatch 16 0 406 3908 [data2_12]

noncomputable def data4_0 : Block := childBatch 16 0 0 3884 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1070 3884 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 2010 3884 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 2756 3884 [data3_3, data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 16 0 870 3884 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 16 0 1725 3884 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 16 0 2384 3884 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 16 0 3006 3884 [data3_8, data3_9]
noncomputable def data4_8 : Block := childBatch 16 0 3533 3884 [data3_9, data3_10, data3_11]
noncomputable def data4_9 : Block := childBatch 16 0 43 3884 [data3_11]

noncomputable def data5_0 : Block := childBatch 16 0 0 3862 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 1740 3863 [data4_1, data4_2, data4_3]
noncomputable def data5_2 : Block := childBatch 16 0 622 3863 [data4_3, data4_4, data4_5]
noncomputable def data5_3 : Block := childBatch 16 0 318 3862 [data4_5, data4_6]
noncomputable def data5_4 : Block := childBatch 16 0 2101 3863 [data4_6, data4_7, data4_8]
noncomputable def data5_5 : Block := childBatch 16 0 1429 3863 [data4_8, data4_9]

noncomputable def data6_0 : Block := childBatch 16 0 0 3960 [data5_0, data5_1, data5_2]
noncomputable def data6_1 : Block := childBatch 16 0 962 3961 [data5_2, data5_3, data5_4, data5_5]

noncomputable def data7_0 : Block := childBatch 16 0 0 2105 [data6_0, data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 413 [data7_0]

noncomputable def data9_0 : Block := childBatch 16 0 0 33 [data8_0]

