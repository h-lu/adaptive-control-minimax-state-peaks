module

public import PeakReview.Proofs.Edge16S110.Data
import PeakInputs

/-! Candidate integer cells for terminal root 16. The consecutive batches are
slices of the indicated parent outputs. Use the companion proofs to check them. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

noncomputable def data0_0 : Block := childBatch 16 0 0 3937 [Edge16S110.data19_0]
noncomputable def data0_1 : Block := childBatch 16 0 3937 3938 [Edge16S110.data19_0, Edge16S110.data19_1]
noncomputable def data0_2 : Block := childBatch 16 0 3879 3938 [Edge16S110.data19_1, Edge16S110.data19_2]
noncomputable def data0_3 : Block := childBatch 16 0 3729 3938 [Edge16S110.data19_2, Edge16S110.data19_3]
noncomputable def data0_4 : Block := childBatch 16 0 3503 3938 [Edge16S110.data19_3, Edge16S110.data19_4]
noncomputable def data0_5 : Block := childBatch 16 0 3185 3938 [Edge16S110.data19_4, Edge16S110.data19_5]
noncomputable def data0_6 : Block := childBatch 16 0 2819 3937 [Edge16S110.data19_5, Edge16S110.data19_6]
noncomputable def data0_7 : Block := childBatch 16 0 2472 3938 [Edge16S110.data19_6, Edge16S110.data19_7]
noncomputable def data0_8 : Block := childBatch 16 0 2135 3938 [Edge16S110.data19_7, Edge16S110.data19_8]
noncomputable def data0_9 : Block := childBatch 16 0 1759 3938 [Edge16S110.data19_8, Edge16S110.data19_9]
noncomputable def data0_10 : Block := childBatch 16 0 1362 3938 [Edge16S110.data19_9, Edge16S110.data19_10]
noncomputable def data0_11 : Block := childBatch 16 0 835 3938 [Edge16S110.data19_10, Edge16S110.data19_11]
noncomputable def data0_12 : Block := childBatch 16 0 350 3938 [Edge16S110.data19_11]

noncomputable def data1_0 : Block := childBatch 16 0 0 3998 [data0_0, data0_1]
noncomputable def data1_1 : Block := childBatch 16 0 520 3999 [data0_1, data0_2]
noncomputable def data1_2 : Block := childBatch 16 0 1023 3999 [data0_2, data0_3]
noncomputable def data1_3 : Block := childBatch 16 0 1492 3999 [data0_3, data0_4]
noncomputable def data1_4 : Block := childBatch 16 0 1986 3999 [data0_4, data0_5]
noncomputable def data1_5 : Block := childBatch 16 0 2326 3999 [data0_5, data0_6]
noncomputable def data1_6 : Block := childBatch 16 0 2692 3998 [data0_6, data0_7]
noncomputable def data1_7 : Block := childBatch 16 0 3087 3999 [data0_7, data0_8]
noncomputable def data1_8 : Block := childBatch 16 0 3501 3999 [data0_8, data0_9]
noncomputable def data1_9 : Block := childBatch 16 0 3770 3999 [data0_9, data0_10, data0_11]
noncomputable def data1_10 : Block := childBatch 16 0 49 3999 [data0_11, data0_12]
noncomputable def data1_11 : Block := childBatch 16 0 25 3999 [data0_12]

noncomputable def data2_0 : Block := childBatch 16 0 0 3727 [data1_0, data1_1]
noncomputable def data2_1 : Block := childBatch 16 0 268 3728 [data1_1, data1_2]
noncomputable def data2_2 : Block := childBatch 16 0 516 3727 [data1_2, data1_3]
noncomputable def data2_3 : Block := childBatch 16 0 712 3728 [data1_3, data1_4]
noncomputable def data2_4 : Block := childBatch 16 0 897 3727 [data1_4, data1_5]
noncomputable def data2_5 : Block := childBatch 16 0 977 3728 [data1_5, data1_6]
noncomputable def data2_6 : Block := childBatch 16 0 975 3728 [data1_6, data1_7]
noncomputable def data2_7 : Block := childBatch 16 0 1143 3727 [data1_7, data1_8]
noncomputable def data2_8 : Block := childBatch 16 0 1219 3728 [data1_8, data1_9]
noncomputable def data2_9 : Block := childBatch 16 0 1134 3727 [data1_9, data1_10]
noncomputable def data2_10 : Block := childBatch 16 0 857 3728 [data1_10, data1_11]
noncomputable def data2_11 : Block := childBatch 16 0 419 3728 [data1_11]

noncomputable def data3_0 : Block := childBatch 16 0 0 3908 [data2_0, data2_1]
noncomputable def data3_1 : Block := childBatch 16 0 742 3908 [data2_1, data2_2]
noncomputable def data3_2 : Block := childBatch 16 0 1437 3908 [data2_2, data2_3]
noncomputable def data3_3 : Block := childBatch 16 0 1972 3908 [data2_3, data2_4]
noncomputable def data3_4 : Block := childBatch 16 0 2337 3908 [data2_4, data2_5]
noncomputable def data3_5 : Block := childBatch 16 0 2654 3908 [data2_5, data2_6]
noncomputable def data3_6 : Block := childBatch 16 0 3063 3908 [data2_6, data2_7]
noncomputable def data3_7 : Block := childBatch 16 0 3539 3908 [data2_7, data2_8, data2_9]
noncomputable def data3_8 : Block := childBatch 16 0 94 3908 [data2_9, data2_10]
noncomputable def data3_9 : Block := childBatch 16 0 167 3908 [data2_10, data2_11]
noncomputable def data3_10 : Block := childBatch 16 0 190 3909 [data2_11]

noncomputable def data4_0 : Block := childBatch 16 0 0 3911 [data3_0, data3_1]
noncomputable def data4_1 : Block := childBatch 16 0 238 3911 [data3_1, data3_2]
noncomputable def data4_2 : Block := childBatch 16 0 434 3911 [data3_2, data3_3]
noncomputable def data4_3 : Block := childBatch 16 0 552 3912 [data3_3, data3_4]
noncomputable def data4_4 : Block := childBatch 16 0 618 3911 [data3_4, data3_5]
noncomputable def data4_5 : Block := childBatch 16 0 736 3911 [data3_5, data3_6]
noncomputable def data4_6 : Block := childBatch 16 0 863 3911 [data3_6, data3_7]
noncomputable def data4_7 : Block := childBatch 16 0 856 3912 [data3_7, data3_8]
noncomputable def data4_8 : Block := childBatch 16 0 777 3911 [data3_8, data3_9]
noncomputable def data4_9 : Block := childBatch 16 0 725 3911 [data3_9, data3_10]
noncomputable def data4_10 : Block := childBatch 16 0 515 3912 [data3_10]

noncomputable def data5_0 : Block := childBatch 16 0 0 3761 [data4_0, data4_1]
noncomputable def data5_1 : Block := childBatch 16 0 414 3761 [data4_1, data4_2]
noncomputable def data5_2 : Block := childBatch 16 0 624 3761 [data4_2, data4_3]
noncomputable def data5_3 : Block := childBatch 16 0 678 3761 [data4_3, data4_4]
noncomputable def data5_4 : Block := childBatch 16 0 615 3761 [data4_4, data4_5]
noncomputable def data5_5 : Block := childBatch 16 0 569 3762 [data4_5, data4_6]
noncomputable def data5_6 : Block := childBatch 16 0 823 3761 [data4_6, data4_7]
noncomputable def data5_7 : Block := childBatch 16 0 909 3761 [data4_7, data4_8]
noncomputable def data5_8 : Block := childBatch 16 0 950 3761 [data4_8, data4_9]
noncomputable def data5_9 : Block := childBatch 16 0 877 3761 [data4_9, data4_10]
noncomputable def data5_10 : Block := childBatch 16 0 659 3762 [data4_10]

noncomputable def data6_0 : Block := childBatch 16 0 0 3872 [data5_0, data5_1]
noncomputable def data6_1 : Block := childBatch 16 0 1058 3873 [data5_1, data5_2]
noncomputable def data6_2 : Block := childBatch 16 0 2002 3872 [data5_2, data5_3]
noncomputable def data6_3 : Block := childBatch 16 0 2935 3873 [data5_3, data5_4, data5_5]
noncomputable def data6_4 : Block := childBatch 16 0 801 3872 [data5_5, data5_6]
noncomputable def data6_5 : Block := childBatch 16 0 1874 3873 [data5_6, data5_7, data5_8]
noncomputable def data6_6 : Block := childBatch 16 0 543 3872 [data5_8, data5_9]
noncomputable def data6_7 : Block := childBatch 16 0 1823 3873 [data5_9, data5_10]

noncomputable def data7_0 : Block := childBatch 16 0 0 3795 [data6_0, data6_1]
noncomputable def data7_1 : Block := childBatch 16 0 1648 3796 [data6_1, data6_2, data6_3]
noncomputable def data7_2 : Block := childBatch 16 0 1040 3795 [data6_3, data6_4, data6_5]
noncomputable def data7_3 : Block := childBatch 16 0 1285 3796 [data6_5, data6_6, data6_7]

noncomputable def data8_0 : Block := childBatch 16 0 0 3760 [data7_0, data7_1, data7_2, data7_3]

noncomputable def data9_0 : Block := childBatch 16 0 0 697 [data8_0]

noncomputable def data10_0 : Block := childBatch 16 0 0 154 [data9_0]

noncomputable def data11_0 : Block := childBatch 16 0 0 25 [data10_0]

noncomputable def data12_0 : Block := childBatch 16 0 0 2 [data11_0]

