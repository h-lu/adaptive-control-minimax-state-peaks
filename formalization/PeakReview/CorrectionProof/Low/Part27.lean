module

public import PeakReview.CorrectionProof.Cover

/-!
Low enclosure, leaves 127006 through 131769 of 138559.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.CorrectionProof.LowTree

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_lllrrlrlll : ((((((((((extended.l 0).l 2).l 1).r 0).r 3).l 1).r 0).l 4).l 2).l 3).ok := by
  apply Job.checked _ 13 0x5294202940528401294052942400ca5094a1014a528c242942528400094a5090a52848529020180a5014a129423014a02940029465214a4194a029065290a518c62214a32946129405194a429403090a5094a1014a32940518480014a5000a5014a029400000a5290a3284a50946528020214a02948528065280a5180240002528ca4294a0214a129420014a428ca5014a00040129465214a318ca529405004a51902528ca4194a419045280a509465090a50142529404294a0200802942528ca518485284a5194a309005294042940529404200202946520864294a4014a5000a528085290a52000429483214a5000a5280051942029485194a02940519085290a5200a5014a12848528064014a42948019001
  decide +kernel

theorem check_lllrrlrllrl : (((((((((((extended.l 0).l 2).l 1).r 0).r 3).l 1).r 0).l 4).l 2).r 3).l 1).ok := by
  apply Job.checked _ 14 0x52942029405280a5000a5280a5000802940528005280a0004a5014a029420014a5000a5014a5000002942528405284a50800529400080a52802528005284a5000a5014a10002529420290a428ca51906220ca5280a5094a0014a418ca501401214a5214a4010a52908000444294a0014a028405280a1280a1280a5014a029465194a019085284a5080a529080094a02948529064294052040329405284a1214a100480
  decide +kernel

theorem check_lllrrlrllrr : (((((((((((extended.l 0).l 2).l 1).r 0).r 3).l 1).r 0).l 4).l 2).r 3).r 1).ok := by
  apply Job.checked _ 14 0x14a0294a0000a5214a029400094a520885284a5080a52800529401014a0294a2108842946528005280a500025288a5214a000480294a0014a02940528000014a5014a0214a50102429405290a520480004642940528025284a5080a528401014a0294252840029405284a508001194a029400294002940528005280a0290a500881294252840529400294252840029445280a508044214a029400294052800129425214a02940500444004a528005280a50800529401294a0080a5280252940100085294012942528400294a0094a129420014a1294202940528420014a029483294052146429405284a32942518085280a50146528404004a521465208642942528405284a5080052940229424294022940528c052888529400104a50146528485284a32946408c8008c82
  decide +kernel

theorem check_lllrrlrllr : ((((((((((extended.l 0).l 2).l 1).r 0).r 3).l 1).r 0).l 4).l 2).r 3).ok :=
  Job.join _ 1 check_lllrrlrllrl check_lllrrlrllrr

theorem check_lllrrlrll : (((((((((extended.l 0).l 2).l 1).r 0).r 3).l 1).r 0).l 4).l 2).ok :=
  Job.join _ 3 check_lllrrlrlll check_lllrrlrllr

theorem check_lllrrlrlr : (((((((((extended.l 0).l 2).l 1).r 0).r 3).l 1).r 0).l 4).r 2).ok := by
  apply Job.checked _ 2 0x529400
  decide +kernel

theorem check_lllrrlrl : ((((((((extended.l 0).l 2).l 1).r 0).r 3).l 1).r 0).l 4).ok :=
  Job.join _ 2 check_lllrrlrll check_lllrrlrlr

theorem check_lllrrlrr : ((((((((extended.l 0).l 2).l 1).r 0).r 3).l 1).r 0).r 4).ok := by
  apply Job.checked _ 5 0x14a0294252942301420
  decide +kernel

theorem check_lllrrlr : (((((((extended.l 0).l 2).l 1).r 0).r 3).l 1).r 0).ok :=
  Job.join _ 4 check_lllrrlrl check_lllrrlrr

theorem check_lllrrrlll : (((((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).l 2).l 3).ok := by
  apply Job.checked _ 12 0x14a5080a5194a028c84294a4014a4194a52848029483094a129424294a3014a128c25288a51146128880200a5094a429403014a129423294a3014a32946120083294a001425284a1294a028480014a5214a1180a52840129485284a52848029483014a129425284a320024294a1014a1194a429463294a50900120c01294852902529404194a5090a520ca5214a2094a4294822948529041080a508805284a229423294852846429425114a129424014a32940528820294a0194a011020294a100885290a520ca5214a1294230144528ca528c8529424180202948529065284a42948329425114a32940510420014a41106528ca5190a5094a3204a5194a028c8528ca5190242940528065280a50102528ca5190a5094a118483294a1214a5088a508ca5214a5004442880529424294a1014a1194a4294012942320025290a518ca5194a0114a4294430944029425214a5180a509045294201048528ca52848529424180a5194a5090a520c01294a3014a1094a519420214a429483294a40046418024
  decide +kernel

theorem check_lllrrrllr : (((((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).l 2).r 3).ok := by
  apply Job.checked _ 10 0x529425080a5214a1294a00804528444294a1214a5010a5094a508080114a508045294a0210a528405294022948128880080a529420214a520025284a1294a1200a528485294242840528420004a5014a0294a1000a5014a508001114a02942529401014a5004a5094a108002214a5004a5014a508020114a50948528882294a4110a528025294202946528401008852940229405210a5008a52808529404084a52144529025290a22948510405284a5290050802029485290a429481114a0294a1000a528025280a50000111024
  decide +kernel

theorem check_lllrrrll : ((((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).l 2).ok :=
  Job.join _ 3 check_lllrrrlll check_lllrrrllr

theorem check_lllrrrlrlll : (((((((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).r 2).l 4).l 3).l 1).ok := by
  apply Job.checked _ 9 0x5280a52800029405290a52008529405090a52940420ca52808529404194a4294a020c20194a5280642940129405294a018c80090a52808529424294a4194a520c20194a029485290a5200422948529404194a029483094a42940529003294852940418403214a52948508060294052808528ca5284642948529065290a520c2019020
  decide +kernel

theorem check_lllrrrlrllr : (((((((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).r 2).l 4).l 3).r 1).ok := by
  apply Job.checked _ 11 0x14a528404294a0204a52808529404094a5090a5014252842018ca501425284a509420214a02940329445280212948529045290a520844114a528464294252940329401200a501445280a2214a5004a52802429482188a5094a1194a0294a020ca5014a128061214a32940529442190a5280852940418401190a5094a508805290a528480094a500ca5094a510c8029425290a1004a5014a0214a029444194a0294a0004a5094a02940119022214a5110a5004a528485284a509443100a51942529403294a01848528ca5184a5194a3094a5188a52806101005280a5010a5208a528405284a509440214a02940410c442948529025294a3010a529061014a1294202940528405284a509443110a5014a501065290a520025290a52144329485290a21844020460
  decide +kernel

theorem check_lllrrrlrll : ((((((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).r 2).l 4).l 3).ok :=
  Job.join _ 1 check_lllrrrlrlll check_lllrrrlrllr

theorem check_lllrrrlrlr : ((((((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).r 2).l 4).r 3).ok := by
  apply Job.checked _ 4 0x14a5208a5214a4110a5014a028481
  decide +kernel

theorem check_lllrrrlrl : (((((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).r 2).l 4).ok :=
  Job.join _ 3 check_lllrrrlrll check_lllrrrlrlr

theorem check_lllrrrlrr : (((((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).r 2).r 4).ok := by
  apply Job.checked _ 9 0x14a429421294a52846508085280a528460294a1214a12942029445094a108064014a52940000023
  decide +kernel

theorem check_lllrrrlr : ((((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).r 2).ok :=
  Job.join _ 4 check_lllrrrlrl check_lllrrrlrr

theorem check_lllrrrl : (((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).l 0).ok :=
  Job.join _ 2 check_lllrrrll check_lllrrrlr

theorem check_lllrrrr : (((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).r 0).ok := by
  apply Job.checked _ 15 0x14a5284252946429405084002948529484214a429485188a528845288842948229425194a0294a0200a5094a100405294a50002029485284202942529422110a529460094a0294052802100881114a4294a528c24014a429483294a10042029485284a509464294a0214a50102100ca5294a528c64210a528485290a509482214a3294a2190a5194a508065294602946229465294032946200481194a528c64294a518c80294a0214a329485280a11906029405280a5000010804528ca429483294a028c052940029403214a429400294852906429485280a521023094a028ca509041294a508405290a520c8528ca5214a0294640846311064
  decide +kernel

theorem check_lllrrr : ((((((extended.l 0).l 2).l 1).r 0).r 3).r 1).ok :=
  Job.join _ 0 check_lllrrrl check_lllrrrr

theorem check_llrlll : ((((((extended.l 0).l 2).r 1).l 1).l 3).l 2).ok := by
  apply Job.checked _ 16 0x14a5190a5194a528061014a229483294422888528ca5190a5008a528ca2194a5004a528c2510c05280a5280202944510ca518881288602946511485194a328c45110a528485284a528404014a4294842944429442194a3114a029484294a0194a500ca2204a529460094a4294a30886529423114a42942529483004a5114432946220ca5014a500c2529403294a1194a52848300485294a0184a528c25100a5214a221443294652940129464094a4194a4290a201444180a521405284a018825288a229485114a5004a529020014a5280a00148128865288852886128885294442948328ca2288a529401194a02946329402014a3280a5014a129065280a428c01214a4288a4194a229005104a4000a52144511443
  decide +kernel

theorem check_llrllrl : (((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).l 3).ok := by
  apply Job.checked _ 1 0x14a4
  decide +kernel

theorem check_llrllrrll : (((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).l 0).ok := by
  apply Job.checked _ 17 0x529484294a50940111405290a521065194a329484294a4214a0294012940528c6528ca518044114a429484194a32900128c812948029485290a429485294a0084a02948329405284a528023094a5004a300845194a429485214a4214a42908529405184a02948521445110a2108a3214a4004a32948529085290a5110a5210a21102529004
  decide +kernel

theorem check_llrllrrlrlllll : ((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).l 3).ok := by
  apply Job.checked _ 1 0x14a2
  decide +kernel

theorem check_llrllrrlrllllrl : (((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).l 2).ok := by
  apply Job.checked _ 12 0x14a529420294a5080250000528885214a21946129442
  decide +kernel

theorem check_llrllrrlrllllrrll : (((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).l 4).ok := by
  apply Job.checked _ 5 0x5290a4290a5108a2
  decide +kernel

theorem check_llrllrrlrllllrrlrl : ((((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).l 3).ok := by
  apply Job.checked _ 2 0x5290a4
  decide +kernel

theorem check_llrllrrlrllllrrlrrllll : ((((((((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).r 3).l 0).l 1).l 0).l 2).ok := by
  apply Job.checked _ 13 0x14a3288a5280052948228864294a3094a52842328885294a0094432940529420094a32946029465114a1294651100129422190012940528ca5210a528402094a51086529445108a220ca52148528865194452940529403200a5094a4294a01800129485214851144329445110252946500445288642940529404094a4194a4014a5080a528023294252800529424294a320025290a429444190a528c25284a3208a5094a101465290a5110a22002529065294652940508c2529461014652146500480
  decide +kernel

theorem check_llrllrrlrllllrrlrrlllr : ((((((((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).r 3).l 0).l 1).l 0).r 2).ok := by
  apply Job.checked _ 15 0x14a329485200a5214a4210a5214a4214a3294a0094a4000a5014a420c45294412948528ca5194a519021100a52148529423294a0094a501061294a50102529060114a4000a5214a420c81294832948529085290a5210a5214a52888029483114a5180a528c62294052848529065284a509440294a3094a32946120c40094a4194a429445108a528c05194a521442214a029443294622904129483214a5188a029485210a5194a3114a429482094a5014022948521065284a329485210012948329485284a229425100a520c2528805294a2084a221464294852000209464
  decide +kernel

theorem check_llrllrrlrllllrrlrrlll : (((((((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).r 3).l 0).l 1).l 0).ok :=
  Job.join _ 2 check_llrllrrlrllllrrlrrllll check_llrllrrlrllllrrlrrlllr

theorem check_llrllrrlrllllrrlrrllr : (((((((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).r 3).l 0).l 1).r 0).ok := by
  apply Job.checked _ 11 0x528ca5194a3294a320420294832948529085290a5210a5094a5104a5094a4194a129044014a42944418825190a5094a5010a5294012040529441294a210ca5288a211444194a3288a5294a100ca2004a511445110a510c82
  decide +kernel

theorem check_llrllrrlrllllrrlrrll : ((((((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).r 3).l 0).l 1).ok :=
  Job.join _ 0 check_llrllrrlrllllrrlrrlll check_llrllrrlrllllrrlrrllr

theorem check_llrllrrlrllllrrlrrlr : ((((((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).r 3).l 0).r 1).ok := by
  apply Job.checked _ 8 0x5290a5210a5014a5004a510005194a429485108a51088528882
  decide +kernel

theorem check_llrllrrlrllllrrlrrl : (((((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).r 3).l 0).ok :=
  Job.join _ 1 check_llrllrrlrllllrrlrrll check_llrllrrlrllllrrlrrlr

theorem check_llrllrrlrllllrrlrrr : (((((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).r 3).r 0).ok := by
  apply Job.checked _ 8 0x528ca5210a5194a2208a5094a129423014a3294a5180812940520ca529461014a02944320801
  decide +kernel

theorem check_llrllrrlrllllrrlrr : ((((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).r 3).ok :=
  Job.join _ 0 check_llrllrrlrllllrrlrrl check_llrllrrlrllllrrlrrr

theorem check_llrllrrlrllllrrlr : (((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).r 4).ok :=
  Job.join _ 3 check_llrllrrlrllllrrlrl check_llrllrrlrllllrrlrr

theorem check_llrllrrlrllllrrl : ((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).l 1).ok :=
  Job.join _ 4 check_llrllrrlrllllrrll check_llrllrrlrllllrrlr

theorem check_llrllrrlrllllrrr : ((((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).r 1).ok := by
  apply Job.checked _ 3 0x14a42944429484
  decide +kernel

theorem check_llrllrrlrllllrr : (((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).r 2).ok :=
  Job.join _ 1 check_llrllrrlrllllrrl check_llrllrrlrllllrrr

theorem check_llrllrrlrllllr : ((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).r 3).ok :=
  Job.join _ 2 check_llrllrrlrllllrl check_llrllrrlrllllrr

theorem check_llrllrrlrllll : (((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).l 4).ok :=
  Job.join _ 3 check_llrllrrlrlllll check_llrllrrlrllllr

theorem check_llrllrrlrlllrl : ((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).r 4).l 3).ok := by
  apply Job.checked _ 4 0x14a5214a228842
  decide +kernel

theorem check_llrllrrlrlllrrl : (((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).r 4).r 3).l 1).ok := by
  apply Job.checked _ 15 0x5280a528c01294a3014a1294452946118024294a518045290a521083294a0094a528020214a5004a5194a510c202940529481014a4288a2190622946528ca528460014a4294842944528ca5208a5014a418005294002948418885288a528043294a0094a51886529401294a500483000a5114a5188652940129483294a0094a3294a51100118885284a5194a1000a520ca52800529065284a510ca52902529404194a02946501000094a4190a5280252940029425294030048528ca5180a5014a0194a3294a1188a5280252906009065294012946500ca5014a0014a1294032942528060094a4294841900201025290a5210a5214842948529084194a5284012940528865294a1200a528c852804308ca529424014a0294a121443094a5194412944329445114442944510864294a1014a3294a500480094a528081294a0288202948528883194a5280832946528c85100a5094a12940528024194a528404294a1214a4014a129003004a528ca3094a4014052144320040
  decide +kernel

theorem check_llrllrrlrlllrrr : (((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).r 4).r 3).r 1).ok := by
  apply Job.checked _ 8 0x14a5094a50040028ca52148529085290a521084294a0214a22948511065294a208ca528025290a2190a52840529065280a5214a4004a320002
  decide +kernel

theorem check_llrllrrlrlllrr : ((((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).r 4).r 3).ok :=
  Job.join _ 1 check_llrllrrlrlllrrl check_llrllrrlrlllrrr

theorem check_llrllrrlrlllr : (((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).r 4).ok :=
  Job.join _ 3 check_llrllrrlrlllrl check_llrllrrlrlllrr

theorem check_llrllrrlrlll : ((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).l 2).ok :=
  Job.join _ 4 check_llrllrrlrllll check_llrllrrlrlllr

theorem check_llrllrrlrllr : ((((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).r 2).ok := by
  apply Job.checked _ 4 0x5290a5210a5214a4210a52148529084
  decide +kernel

theorem check_llrllrrlrll : (((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).l 4).ok :=
  Job.join _ 2 check_llrllrrlrlll check_llrllrrlrllr

theorem check_llrllrrlrlr : (((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).r 4).ok := by
  apply Job.checked _ 12 0x5294a3210a520ca329465288a528843214a0294a010ca528005290652940029465284a000c44014a2294a310ca528c2529404114a5184a5194a329482088642946529400194a518ca5014a31804529461294a4088a5094a128c852946429465280a510c8110ca529461214a528024014a0294a020445284a3294a0088a5280a3114a5184a528c201106020025290a5294002948328c41294a52940028c412948529085290a4210a311062
  decide +kernel

theorem check_llrllrrlrl : ((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).l 1).ok :=
  Job.join _ 4 check_llrllrrlrll check_llrllrrlrlr

theorem check_llrllrrlrr : ((((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).r 1).ok := by
  apply Job.checked _ 10 0x14a5114a51840228ca5290a528005290621146429485290a52940001465290a2208a32948511044
  decide +kernel

theorem check_llrllrrlr : (((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).r 0).ok :=
  Job.join _ 1 check_llrllrrlrl check_llrllrrlrr

theorem check_llrllrrl : ((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).l 0).ok :=
  Job.join _ 0 check_llrllrrll check_llrllrrlr

theorem check_llrllrrr : ((((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).r 0).ok := by
  apply Job.checked _ 13 0x52946529465194a428882210a5290a520c4529065294a5284612946518c04294a30946529464294a320ca52848528ca52942009062294a009465294a5004251888310025290a5214a419465290a2208a5294642948328c45290a429484214a329460294a51006229465288a518c0529483114a1288a529025100a5014a508085284a52848010c01294a429445108432946528c4528ca4214a520ca4114a4290a4194a428c452886410480
  decide +kernel

theorem check_llrllrr : (((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).r 3).ok :=
  Job.join _ 0 check_llrllrrl check_llrllrrr

theorem check_llrllr : ((((((extended.l 0).l 2).r 1).l 1).l 3).r 2).ok :=
  Job.join _ 3 check_llrllrl check_llrllrr

theorem check_llrll : (((((extended.l 0).l 2).r 1).l 1).l 3).ok :=
  Job.join _ 2 check_llrlll check_llrllr

theorem check_llrlrllll : (((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).l 2).ok := by
  apply Job.checked _ 7 0x14a528021294a520425290a5214a418c032946529060294a0194a401405290a51948329064
  decide +kernel

theorem check_llrlrlllrlll : ((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).l 0).ok := by
  apply Job.checked _ 5 0x5288a520ca519445290642948529083
  decide +kernel

theorem check_llrlrlllrllrlllll : (((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).l 2).l 0).ok := by
  apply Job.checked _ 6 0x5290a229483294832946521465110a2
  decide +kernel

theorem check_llrlrlllrllrllllrl : ((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).l 2).r 0).l 2).ok := by
  apply Job.checked _ 5 0x5284a520ca528ca008ca4
  decide +kernel

theorem check_llrlrlllrllrllllrrl : (((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).l 2).r 0).r 2).l 4).ok := by
  apply Job.checked _ 14 0x5284a5200a51146529443214a5214a100ca2294052906008ca501425294650046429462294a41948029425214a50142329405090a529403194a0094a508c8510065290a521420294252840529085290a5004a5200a418c01294852908521445114a0294012948329425014a0094a4190a5188a521485100a5284052848528ca5184a52806029465214a429460090a509482194a129483294052906429462004a5214852908510ca511480294a128ca4280a30940428823
  decide +kernel

theorem check_llrlrlllrllrllllrrr : (((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).l 2).r 0).r 2).r 4).ok := by
  apply Job.checked _ 14 0x14a0294a1004a5100a529423094a3014a50044500ca5094a4014a0094a4014a42948329425284a509065284a520c01280a518864294a0194a4094a500ca2294a1180a529403194a501403010a52806529423014a1290a529060204a509482194a02940129405014a4194a010ca50142528ca528461294602942219001294652946429482094a3014a4194a5190a520ca520ca52146229443214a329005294a0090a5280a50048329445180a50944528405280a5010a5014a128081194a0280a5214a008c0129485290852942429405290612946528ca2080a5200a5214a420c232946529025284a2014a029425004a50140529064194a12942429483014a4194a4294852840329425114a329461214a1294251100329425114a1014a1294202940528024180a519405294232946009465014a429405014a4184a328083090a5214a508c0529403094a5010a520ca5200a528065284a5190a508865280a029483004652940329401294a3290a008c8229485290652906529065294642946329465188a320023
  decide +kernel

theorem check_llrlrlllrllrllllrr : ((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).l 2).r 0).r 2).ok :=
  Job.join _ 4 check_llrlrlllrllrllllrrl check_llrlrlllrllrllllrrr

theorem check_llrlrlllrllrllllr : (((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).l 2).r 0).ok :=
  Job.join _ 2 check_llrlrlllrllrllllrl check_llrlrlllrllrllllrr

theorem check_llrlrlllrllrllll : ((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).l 2).ok :=
  Job.join _ 0 check_llrlrlllrllrlllll check_llrlrlllrllrllllr

theorem check_llrlrlllrllrlllrl : (((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).l 0).ok := by
  apply Job.checked _ 5 0x14a428ca3294a3214a419464
  decide +kernel

theorem check_llrlrlllrllrlllrrllll : (((((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).l 4).l 1).l 3).ok := by
  apply Job.checked _ 13 0x529485280a0094a1280a52106529062280a5290a5014412948520ca5200a31140429425284852940329401294652802529403008a5280a520c45294a1194a30082329405280652942329420114a429484194a028ca5194a2014a028ca51940418824294652882529005194a1294832948028c80104a5214a420ca5214a1290252942519401294852908428ca029485110a5094a1214a129424094a1290a52048529423294602948329405114a2094a1290a5204612942509445284a209444114a4290a5210a511484004a520c442948529080
  decide +kernel

theorem check_llrlrlllrllrlllrrlllrl : ((((((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).l 4).l 1).r 3).l 0).ok := by
  apply Job.checked _ 9 0x14a5190a520ca50140529424194a508ca518041294652908529464194a42948318ca52848528445014a519065290a1294a0214a408ca5284a4188a50144529060094a42948528c25284a229420104a5214a420ca520064
  decide +kernel

theorem check_llrlrlllrllrlllrrlllrrl : (((((((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).l 4).l 1).r 3).r 0).l 1).ok := by
  apply Job.checked _ 11 0x5280a528043294a0184a52808529005284a519065280a52808308ca5114a428465288a52808508c05294022942520ca5014a4184a529400114a1194a0294230906429405094a520c05294a000c8529404294812942229405280a1214a4094a4294252808310ca5014a0214a428825280a50940429405284a020460294052808529025280a500ca5194a508c0429405280812948529002194a02940429481288a5194a1014a029402094a029483294051048301062
  decide +kernel

theorem check_llrlrlllrllrlllrrlllrrr : (((((((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).l 4).l 1).r 3).r 0).r 1).ok := by
  apply Job.checked _ 12 0x14a5008a528041294a1114a12942501003294a029404194a12942528483008a5214a51048529484194a4288a5200a5214452900129465284052942329460214a329420294252846528c0408c45288a520ca5114052906429485290a320c032948528025290a5094a00004529425280a1008a5214a129405280201106529465280a50002229483294a3294612942529060114a4190652942528483294a129404180a509405284a009445280a02940528883294a1194452942300465284a4284a52846029405014a4194a12948508ca528460094a32940110c85280a5004a5194a420ca509445284052906400c44
  decide +kernel

theorem check_llrlrlllrllrlllrrlllrr : ((((((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).l 4).l 1).r 3).r 0).ok :=
  Job.join _ 1 check_llrlrlllrllrlllrrlllrrl check_llrlrlllrllrlllrrlllrrr

theorem check_llrlrlllrllrlllrrlllr : (((((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).l 4).l 1).r 3).ok :=
  Job.join _ 0 check_llrlrlllrllrlllrrlllrl check_llrlrlllrllrlllrrlllrr

theorem check_llrlrlllrllrlllrrlll : ((((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).l 4).l 1).ok :=
  Job.join _ 3 check_llrlrlllrllrlllrrllll check_llrlrlllrllrlllrrlllr

theorem check_llrlrlllrllrlllrrllr : ((((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).l 4).r 1).ok := by
  apply Job.checked _ 13 0x14a5190a520ca5094a12140529464194a1290a5214a4094a010ca5094a4180222948529065290a32940528025280a32942500485290a3294a4214a419065290a300823294652908529464194a429483194a329464194a0294042946029445290852944418ca5094a02940129425110a2194a1290a5094a500483004a52146528ca4214a1288a5094a000ca521465290832946528825114a329461014a428864294652908008c442948529464214a4180a52148529083
  decide +kernel

theorem check_llrlrlllrllrlllrrll : (((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).l 4).ok :=
  Job.join _ 1 check_llrlrlllrllrlllrrlll check_llrlrlllrllrlllrrllr

theorem check_llrlrlllrllrlllrrlrl : ((((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).r 4).l 3).ok := by
  apply Job.checked _ 13 0x14a428ca5214a4210a528c852906529464194a32940529402214a520825280a528041294a0114a500824194a5210a520c02094a42946328ca52948109065294852902529005014a3294a32106229465290832942528485280a5008a5284452880429485280a5010412944529065294250082528ca0294a3110a528ca50804120ca5014a2094a52106528ca521060104a52148529083214a428ca521001
  decide +kernel

theorem check_llrlrlllrllrlllrrlrr : ((((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).r 4).r 3).ok := by
  apply Job.checked _ 12 0x14a4294a3094a3008a52908529065290a329425284a509065294230082429485290652946429483294a320c83294852906029405280652946429460114a129420294a1194a30082529402294a320ca5014a02846129425290a52046529423014a509483294a118022214a3294a1214a509404194a128c022942528465290a5204a5280852940408ca5094a429481180412948529065288a5184a5280602940528025284a02942500483294252848529060114a501422294252848329485094a0114a2294a0110a52940410465290a5204a528085280a50102300824194a129483280a521465284a50944329480090a521465294642946320c01
  decide +kernel

theorem check_llrlrlllrllrlllrrlr : (((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).r 4).ok :=
  Job.join _ 3 check_llrlrlllrllrlllrrlrl check_llrlrlllrllrlllrrlrr

theorem check_llrlrlllrllrlllrrl : ((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).l 2).ok :=
  Job.join _ 4 check_llrlrlllrllrlllrrll check_llrlrlllrllrlllrrlr

theorem check_llrlrlllrllrlllrrr : ((((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).r 2).ok := by
  apply Job.checked _ 8 0x529464294832948329465294212948528ca518424094a5210a520c6529064
  decide +kernel

theorem check_llrlrlllrllrlllrr : (((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).r 0).ok :=
  Job.join _ 2 check_llrlrlllrllrlllrrl check_llrlrlllrllrlllrrr

theorem check_llrlrlllrllrlllr : ((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).r 2).ok :=
  Job.join _ 0 check_llrlrlllrllrlllrl check_llrlrlllrllrlllrr

theorem check_llrlrlllrllrlll : (((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).l 4).ok :=
  Job.join _ 2 check_llrlrlllrllrllll check_llrlrlllrllrlllr

end StatePeaks.Proof.CorrectionProof.LowTree
