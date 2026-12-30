module

public import PeakReview.Proofs.Edge16.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S050
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 1739 1041 [Edge16.data19_8]

noncomputable def data1_0 : Block := childBatch 16 0 0 1555 [data0_0]

noncomputable def data2_0 : Block := childBatch 16 0 0 2068 [data1_0]

noncomputable def data3_0 : Block := childBatch 16 0 0 2637 [data2_0]

noncomputable def data4_0 : Block := childBatch 16 0 0 3060 [data3_0]

noncomputable def data5_0 : Block := childBatch 16 0 0 3876 [data4_0]

noncomputable def data6_0 : Block := childBatch 16 0 0 2871 [data5_0]
noncomputable def data6_1 : Block := childBatch 16 0 2871 2871 [data5_0]

noncomputable def data7_0 : Block := childBatch 16 0 0 2877 [data6_0]
noncomputable def data7_1 : Block := childBatch 16 0 2877 2878 [data6_0, data6_1]
noncomputable def data7_2 : Block := childBatch 16 0 1424 2878 [data6_1]

noncomputable def data8_0 : Block := childBatch 16 0 0 3102 [data7_0]
noncomputable def data8_1 : Block := childBatch 16 0 3102 3103 [data7_0, data7_1]
noncomputable def data8_2 : Block := childBatch 16 0 2054 3102 [data7_1, data7_2]
noncomputable def data8_3 : Block := childBatch 16 0 1023 3103 [data7_2]

noncomputable def data9_0 : Block := childBatch 16 0 0 3248 [data8_0]
noncomputable def data9_1 : Block := childBatch 16 0 3248 3248 [data8_0, data8_1]
noncomputable def data9_2 : Block := childBatch 16 0 2439 3248 [data8_1, data8_2]
noncomputable def data9_3 : Block := childBatch 16 0 1603 3248 [data8_2, data8_3]
noncomputable def data9_4 : Block := childBatch 16 0 715 3249 [data8_3]

noncomputable def data10_0 : Block := childBatch 16 0 0 3797 [data9_0, data9_1]
noncomputable def data10_1 : Block := childBatch 16 0 31 3797 [data9_1, data9_2]
noncomputable def data10_2 : Block := childBatch 16 0 19 3797 [data9_2, data9_3]
noncomputable def data10_3 : Block := childBatch 16 0 12 3797 [data9_3]
noncomputable def data10_4 : Block := childBatch 16 0 3809 3797 [data9_3, data9_4]

noncomputable def data11_0 : Block := childBatch 16 0 0 3798 [data10_0]
noncomputable def data11_1 : Block := childBatch 16 0 3798 3799 [data10_0, data10_1]
noncomputable def data11_2 : Block := childBatch 16 0 3715 3798 [data10_1, data10_2]
noncomputable def data11_3 : Block := childBatch 16 0 3651 3799 [data10_2, data10_3]
noncomputable def data11_4 : Block := childBatch 16 0 3692 3799 [data10_3, data10_4]

noncomputable def data12_0 : Block := childBatch 16 0 0 3958 [data11_0]
noncomputable def data12_1 : Block := childBatch 16 0 3958 3958 [data11_0, data11_1]
noncomputable def data12_2 : Block := childBatch 16 0 3785 3958 [data11_1, data11_2]
noncomputable def data12_3 : Block := childBatch 16 0 3591 3958 [data11_2, data11_3]
noncomputable def data12_4 : Block := childBatch 16 0 3496 3959 [data11_3, data11_4]

noncomputable def data13_0 : Block := childBatch 16 0 0 3808 [data12_0]
noncomputable def data13_1 : Block := childBatch 16 0 3808 3809 [data12_0, data12_1]
noncomputable def data13_2 : Block := childBatch 16 0 2963 3808 [data12_1, data12_2]
noncomputable def data13_3 : Block := childBatch 16 0 2102 3809 [data12_2, data12_3]
noncomputable def data13_4 : Block := childBatch 16 0 1430 3808 [data12_3, data12_4]
noncomputable def data13_5 : Block := childBatch 16 0 782 3809 [data12_4]

noncomputable def data14_0 : Block := childBatch 16 0 0 3776 [data13_0]
noncomputable def data14_1 : Block := childBatch 16 0 3776 3777 [data13_0, data13_1]
noncomputable def data14_2 : Block := childBatch 16 0 3257 3776 [data13_1, data13_2]
noncomputable def data14_3 : Block := childBatch 16 0 2567 3777 [data13_2, data13_3]
noncomputable def data14_4 : Block := childBatch 16 0 1864 3776 [data13_3, data13_4]
noncomputable def data14_5 : Block := childBatch 16 0 1188 3777 [data13_4, data13_5]
noncomputable def data14_6 : Block := childBatch 16 0 569 3777 [data13_5]

noncomputable def data15_0 : Block := childBatch 16 0 0 3586 [data14_0]
noncomputable def data15_1 : Block := childBatch 16 0 3586 3586 [data14_0, data14_1]
noncomputable def data15_2 : Block := childBatch 16 0 2552 3587 [data14_1, data14_2]
noncomputable def data15_3 : Block := childBatch 16 0 1420 3586 [data14_2, data14_3]
noncomputable def data15_4 : Block := childBatch 16 0 317 3587 [data14_3]
noncomputable def data15_5 : Block := childBatch 16 0 3904 3586 [data14_3, data14_4]
noncomputable def data15_6 : Block := childBatch 16 0 2830 3587 [data14_4, data14_5]
noncomputable def data15_7 : Block := childBatch 16 0 1771 3586 [data14_5, data14_6]
noncomputable def data15_8 : Block := childBatch 16 0 918 3587 [data14_6]

noncomputable def data16_0 : Block := childBatch 16 0 0 3840 [data15_0]
noncomputable def data16_1 : Block := childBatch 16 0 3840 3840 [data15_0, data15_1]
noncomputable def data16_2 : Block := childBatch 16 0 3331 3840 [data15_1, data15_2]
noncomputable def data16_3 : Block := childBatch 16 0 2931 3840 [data15_2, data15_3]
noncomputable def data16_4 : Block := childBatch 16 0 2517 3840 [data15_3, data15_4]
noncomputable def data16_5 : Block := childBatch 16 0 2177 3840 [data15_4, data15_5]
noncomputable def data16_6 : Block := childBatch 16 0 1838 3840 [data15_5, data15_6]
noncomputable def data16_7 : Block := childBatch 16 0 1481 3840 [data15_6, data15_7]
noncomputable def data16_8 : Block := childBatch 16 0 1080 3840 [data15_7, data15_8]
noncomputable def data16_9 : Block := childBatch 16 0 655 3841 [data15_8]

noncomputable def data17_0 : Block := childBatch 16 0 0 3819 [data16_0]
noncomputable def data17_1 : Block := childBatch 16 0 3819 3819 [data16_0, data16_1]
noncomputable def data17_2 : Block := childBatch 16 0 3151 3820 [data16_1, data16_2]
noncomputable def data17_3 : Block := childBatch 16 0 2634 3819 [data16_2, data16_3]
noncomputable def data17_4 : Block := childBatch 16 0 2247 3819 [data16_3, data16_4]
noncomputable def data17_5 : Block := childBatch 16 0 2098 3820 [data16_4, data16_5]
noncomputable def data17_6 : Block := childBatch 16 0 1894 3819 [data16_5, data16_6]
noncomputable def data17_7 : Block := childBatch 16 0 1554 3819 [data16_6, data16_7]
noncomputable def data17_8 : Block := childBatch 16 0 1249 3820 [data16_7, data16_8]
noncomputable def data17_9 : Block := childBatch 16 0 854 3819 [data16_8, data16_9]
noncomputable def data17_10 : Block := childBatch 16 0 544 3820 [data16_9]

noncomputable def data18_0 : Block := childBatch 16 0 0 3887 [data17_0]
noncomputable def data18_1 : Block := childBatch 16 0 3887 3888 [data17_0, data17_1]
noncomputable def data18_2 : Block := childBatch 16 0 3633 3887 [data17_1, data17_2]
noncomputable def data18_3 : Block := childBatch 16 0 3407 3888 [data17_2, data17_3]
noncomputable def data18_4 : Block := childBatch 16 0 3304 3888 [data17_3, data17_4]
noncomputable def data18_5 : Block := childBatch 16 0 3228 3887 [data17_4, data17_5]
noncomputable def data18_6 : Block := childBatch 16 0 3353 3888 [data17_5, data17_6]
noncomputable def data18_7 : Block := childBatch 16 0 3294 3888 [data17_6, data17_7]
noncomputable def data18_8 : Block := childBatch 16 0 3335 3887 [data17_7, data17_8]
noncomputable def data18_9 : Block := childBatch 16 0 3384 3888 [data17_8, data17_9]
noncomputable def data18_10 : Block := childBatch 16 0 3474 3888 [data17_9, data17_10]

noncomputable def data19_0 : Block := childBatch 16 0 0 4012 [data18_0, data18_1]
noncomputable def data19_1 : Block := childBatch 16 0 251 4013 [data18_1, data18_2]
noncomputable def data19_2 : Block := childBatch 16 0 659 4012 [data18_2, data18_3]
noncomputable def data19_3 : Block := childBatch 16 0 1245 4013 [data18_3, data18_4]
noncomputable def data19_4 : Block := childBatch 16 0 1847 4012 [data18_4, data18_5]
noncomputable def data19_5 : Block := childBatch 16 0 2616 4013 [data18_5, data18_6, data18_7]
noncomputable def data19_6 : Block := childBatch 16 0 354 4012 [data18_7, data18_8]
noncomputable def data19_7 : Block := childBatch 16 0 1247 4013 [data18_8, data18_9]
noncomputable def data19_8 : Block := childBatch 16 0 2177 4013 [data18_9, data18_10]

noncomputable def data20_0 : Block := childBatch 16 0 0 3755 [data19_0, data19_1]
noncomputable def data20_1 : Block := childBatch 16 0 332 3756 [data19_1, data19_2]
noncomputable def data20_2 : Block := childBatch 16 0 727 3755 [data19_2, data19_3]
noncomputable def data20_3 : Block := childBatch 16 0 1434 3756 [data19_3, data19_4]
noncomputable def data20_4 : Block := childBatch 16 0 2181 3755 [data19_4, data19_5, data19_6]
noncomputable def data20_5 : Block := childBatch 16 0 174 3756 [data19_6, data19_7]
noncomputable def data20_6 : Block := childBatch 16 0 1062 3756 [data19_7, data19_8]

noncomputable def data21_0 : Block := childBatch 16 0 0 3958 [data20_0, data20_1]
noncomputable def data21_1 : Block := childBatch 16 0 1294 3959 [data20_1, data20_2, data20_3]
noncomputable def data21_2 : Block := childBatch 16 0 275 3959 [data20_3, data20_4]
noncomputable def data21_3 : Block := childBatch 16 0 2019 3959 [data20_4, data20_5, data20_6]

noncomputable def data22_0 : Block := childBatch 16 0 0 4015 [data21_0, data21_1]
noncomputable def data22_1 : Block := childBatch 16 0 1884 4016 [data21_1, data21_2, data21_3]

noncomputable def data23_0 : Block := childBatch 16 0 0 2198 [data22_0]
noncomputable def data23_1 : Block := childBatch 16 0 2198 2198 [data22_0, data22_1]

noncomputable def data24_0 : Block := childBatch 16 0 0 3188 [data23_0, data23_1]

noncomputable def data25_0 : Block := childBatch 16 0 0 2872 [data24_0]

noncomputable def data26_0 : Block := childBatch 16 0 0 2168 [data25_0]

noncomputable def data27_0 : Block := childBatch 16 0 0 1191 [data26_0]

noncomputable def data28_0 : Block := childBatch 16 0 0 569 [data27_0]

noncomputable def data29_0 : Block := childBatch 16 0 0 24 [data28_0]

