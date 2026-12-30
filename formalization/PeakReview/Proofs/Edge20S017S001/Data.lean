module

public import PeakReview.Proofs.Edge20S017.Data
import PeakInputs

/-! Candidate integer cells for terminal root 20. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 20 0 4201 3936 [Edge20S017.data22_11, Edge20S017.data22_12]
noncomputable def data0_1 : Block := childBatch 20 0 3825 3937 [Edge20S017.data22_12, Edge20S017.data22_13]
noncomputable def data0_2 : Block := childBatch 20 0 3443 3937 [Edge20S017.data22_13, Edge20S017.data22_14]
noncomputable def data0_3 : Block := childBatch 20 0 2993 3937 [Edge20S017.data22_14, Edge20S017.data22_15]
noncomputable def data0_4 : Block := childBatch 20 0 2454 3936 [Edge20S017.data22_15, Edge20S017.data22_16]
noncomputable def data0_5 : Block := childBatch 20 0 1893 3937 [Edge20S017.data22_16, Edge20S017.data22_17]
noncomputable def data0_6 : Block := childBatch 20 0 1332 3937 [Edge20S017.data22_17, Edge20S017.data22_18]
noncomputable def data0_7 : Block := childBatch 20 0 893 3937 [Edge20S017.data22_18, Edge20S017.data22_19]
noncomputable def data0_8 : Block := childBatch 20 0 736 3936 [Edge20S017.data22_19, Edge20S017.data22_20]
noncomputable def data0_9 : Block := childBatch 20 0 536 3937 [Edge20S017.data22_20, Edge20S017.data22_21]
noncomputable def data0_10 : Block := childBatch 20 0 253 3937 [Edge20S017.data22_21]
noncomputable def data0_11 : Block := childBatch 20 0 4190 3937 [Edge20S017.data22_21, Edge20S017.data22_22]

noncomputable def data1_0 : Block := childBatch 20 0 0 3788 [data0_0]
noncomputable def data1_1 : Block := childBatch 20 0 3788 3788 [data0_0, data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 20 0 8 3788 [data0_2]
noncomputable def data1_3 : Block := childBatch 20 0 3796 3788 [data0_2, data0_3]
noncomputable def data1_4 : Block := childBatch 20 0 3713 3788 [data0_3, data0_4]
noncomputable def data1_5 : Block := childBatch 20 0 3699 3789 [data0_4, data0_5]
noncomputable def data1_6 : Block := childBatch 20 0 3576 3788 [data0_5, data0_6]
noncomputable def data1_7 : Block := childBatch 20 0 3307 3788 [data0_6, data0_7]
noncomputable def data1_8 : Block := childBatch 20 0 2922 3788 [data0_7, data0_8]
noncomputable def data1_9 : Block := childBatch 20 0 3076 3788 [data0_8, data0_9]
noncomputable def data1_10 : Block := childBatch 20 0 3455 3788 [data0_9, data0_10]
noncomputable def data1_11 : Block := childBatch 20 0 3673 3789 [data0_10, data0_11]

noncomputable def data2_0 : Block := childBatch 20 0 0 3982 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 20 0 812 3982 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 20 0 1236 3982 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 20 0 1600 3982 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 20 0 1885 3982 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 20 0 2011 3982 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 20 0 1832 3982 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 20 0 1751 3982 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 20 0 2050 3982 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 20 0 2640 3982 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 20 0 3097 3983 [data1_10, data1_11]

noncomputable def data3_0 : Block := childBatch 20 0 0 3964 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 20 0 847 3965 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 20 0 1358 3965 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 20 0 1788 3965 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 20 0 2001 3965 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 20 0 1985 3965 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 20 0 1802 3965 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 20 0 1834 3965 [data2_7, data2_8]
noncomputable def data3_8 : Block := childBatch 20 0 2184 3965 [data2_8, data2_9]
noncomputable def data3_9 : Block := childBatch 20 0 2720 3965 [data2_9, data2_10]

noncomputable def data4_0 : Block := childBatch 20 0 0 3932 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 20 0 1558 3932 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 20 0 2670 3932 [data3_2, data3_3, data3_4]
noncomputable def data4_3 : Block := childBatch 20 0 529 3932 [data3_4, data3_5]
noncomputable def data4_4 : Block := childBatch 20 0 921 3932 [data3_5, data3_6]
noncomputable def data4_5 : Block := childBatch 20 0 1173 3932 [data3_6, data3_7]
noncomputable def data4_6 : Block := childBatch 20 0 1424 3932 [data3_7, data3_8]
noncomputable def data4_7 : Block := childBatch 20 0 2054 3932 [data3_8, data3_9]

noncomputable def data5_0 : Block := childBatch 20 0 0 3856 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 20 0 1154 3857 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 20 0 2384 3856 [data4_2, data4_3, data4_4]
noncomputable def data5_3 : Block := childBatch 20 0 617 3857 [data4_4, data4_5]
noncomputable def data5_4 : Block := childBatch 20 0 1330 3856 [data4_5, data4_6]
noncomputable def data5_5 : Block := childBatch 20 0 1973 3857 [data4_6, data4_7]

noncomputable def data6_0 : Block := childBatch 20 0 0 3604 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 20 0 1669 3605 [data5_1, data5_2, data5_3, data5_4]
noncomputable def data6_2 : Block := childBatch 20 0 94 3605 [data5_4, data5_5]

noncomputable def data7_0 : Block := childBatch 20 0 0 2887 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 20 0 908 2887 [data6_1, data6_2]

noncomputable def data8_0 : Block := childBatch 20 0 0 3019 [data7_0, data7_1]

noncomputable def data9_0 : Block := childBatch 20 0 0 1875 [data8_0]

noncomputable def data10_0 : Block := childBatch 20 0 0 893 [data9_0]

noncomputable def data11_0 : Block := childBatch 20 0 0 649 [data10_0]

noncomputable def data12_0 : Block := childBatch 20 0 0 386 [data11_0]

noncomputable def data13_0 : Block := childBatch 20 0 0 56 [data12_0]

