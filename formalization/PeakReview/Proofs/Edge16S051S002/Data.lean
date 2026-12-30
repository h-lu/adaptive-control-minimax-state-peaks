module

public import PeakReview.Proofs.Edge16S051.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 4998 3988 [Edge16S051.data24_16, Edge16S051.data24_17]
noncomputable def data0_1 : Block := childBatch 16 0 3846 3988 [Edge16S051.data24_17, Edge16S051.data24_18]
noncomputable def data0_2 : Block := childBatch 16 0 2726 3988 [Edge16S051.data24_18, Edge16S051.data24_19]
noncomputable def data0_3 : Block := childBatch 16 0 1556 3988 [Edge16S051.data24_19, Edge16S051.data24_20]
noncomputable def data0_4 : Block := childBatch 16 0 429 3988 [Edge16S051.data24_20]
noncomputable def data0_5 : Block := childBatch 16 0 4417 3988 [Edge16S051.data24_20, Edge16S051.data24_21]
noncomputable def data0_6 : Block := childBatch 16 0 3203 3988 [Edge16S051.data24_21, Edge16S051.data24_22]
noncomputable def data0_7 : Block := childBatch 16 0 2259 3988 [Edge16S051.data24_22, Edge16S051.data24_23]
noncomputable def data0_8 : Block := childBatch 16 0 1631 3988 [Edge16S051.data24_23, Edge16S051.data24_24]
noncomputable def data0_9 : Block := childBatch 16 0 915 3988 [Edge16S051.data24_24, Edge16S051.data24_25]
noncomputable def data0_10 : Block := childBatch 16 0 20 3988 [Edge16S051.data24_25]

noncomputable def data1_0 : Block := childBatch 16 0 0 3905 [data0_0]
noncomputable def data1_1 : Block := childBatch 16 0 3905 3906 [data0_0, data0_1]
noncomputable def data1_2 : Block := childBatch 16 0 2720 3905 [data0_1, data0_2]
noncomputable def data1_3 : Block := childBatch 16 0 1695 3906 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 16 0 523 3905 [data0_3]
noncomputable def data1_5 : Block := childBatch 16 0 4428 3906 [data0_3, data0_4]
noncomputable def data1_6 : Block := childBatch 16 0 3252 3906 [data0_4, data0_5]
noncomputable def data1_7 : Block := childBatch 16 0 2089 3905 [data0_5, data0_6]
noncomputable def data1_8 : Block := childBatch 16 0 864 3906 [data0_6]
noncomputable def data1_9 : Block := childBatch 16 0 4770 3905 [data0_6, data0_7]
noncomputable def data1_10 : Block := childBatch 16 0 3741 3906 [data0_7, data0_8]
noncomputable def data1_11 : Block := childBatch 16 0 2909 3905 [data0_8, data0_9]
noncomputable def data1_12 : Block := childBatch 16 0 2125 3906 [data0_9, data0_10]
noncomputable def data1_13 : Block := childBatch 16 0 1078 3906 [data0_10]

noncomputable def data2_0 : Block := childBatch 16 0 0 3925 [data1_0]
noncomputable def data2_1 : Block := childBatch 16 0 3925 3925 [data1_0, data1_1]
noncomputable def data2_2 : Block := childBatch 16 0 3413 3925 [data1_1, data1_2]
noncomputable def data2_3 : Block := childBatch 16 0 3209 3925 [data1_2, data1_3]
noncomputable def data2_4 : Block := childBatch 16 0 3014 3925 [data1_3, data1_4]
noncomputable def data2_5 : Block := childBatch 16 0 2580 3925 [data1_4, data1_5]
noncomputable def data2_6 : Block := childBatch 16 0 2304 3925 [data1_5, data1_6]
noncomputable def data2_7 : Block := childBatch 16 0 2008 3926 [data1_6, data1_7]
noncomputable def data2_8 : Block := childBatch 16 0 1545 3925 [data1_7, data1_8]
noncomputable def data2_9 : Block := childBatch 16 0 1117 3925 [data1_8, data1_9]
noncomputable def data2_10 : Block := childBatch 16 0 632 3925 [data1_9, data1_10]
noncomputable def data2_11 : Block := childBatch 16 0 439 3925 [data1_10, data1_11]
noncomputable def data2_12 : Block := childBatch 16 0 362 3925 [data1_11, data1_12]
noncomputable def data2_13 : Block := childBatch 16 0 339 3925 [data1_12, data1_13]
noncomputable def data2_14 : Block := childBatch 16 0 200 3926 [data1_13]

noncomputable def data3_0 : Block := childBatch 16 0 0 3759 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 34 3759 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 218 3759 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 447 3760 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 677 3759 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 869 3759 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 1132 3760 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 1330 3759 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 16 0 1534 3759 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 16 0 1658 3759 [data2_9, data2_10]
noncomputable def data3_10 : Block := childBatch 16 0 1828 3760 [data2_10, data2_11]
noncomputable def data3_11 : Block := childBatch 16 0 1987 3759 [data2_11, data2_12]
noncomputable def data3_12 : Block := childBatch 16 0 2335 3759 [data2_12, data2_13]
noncomputable def data3_13 : Block := childBatch 16 0 2779 3760 [data2_13, data2_14]

noncomputable def data4_0 : Block := childBatch 16 0 0 3726 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 1592 3726 [data3_1, data3_2, data3_3]
noncomputable def data4_2 : Block := childBatch 16 0 1207 3727 [data3_3, data3_4, data3_5]
noncomputable def data4_3 : Block := childBatch 16 0 1323 3726 [data3_5, data3_6, data3_7]
noncomputable def data4_4 : Block := childBatch 16 0 1406 3727 [data3_7, data3_8, data3_9]
noncomputable def data4_5 : Block := childBatch 16 0 1497 3726 [data3_9, data3_10, data3_11]
noncomputable def data4_6 : Block := childBatch 16 0 1423 3727 [data3_11, data3_12, data3_13]

noncomputable def data5_0 : Block := childBatch 16 0 0 2662 [data4_0, data4_1, data4_2, data4_3]
noncomputable def data5_1 : Block := childBatch 16 0 359 2662 [data4_3, data4_4, data4_5, data4_6]

noncomputable def data6_0 : Block := childBatch 16 0 0 642 [data5_0, data5_1]

noncomputable def data7_0 : Block := childBatch 16 0 0 37 [data6_0]

noncomputable def data8_0 : Block := childBatch 16 0 0 5 [data7_0]

