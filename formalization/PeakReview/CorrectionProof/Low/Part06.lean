module

public import PeakReview.CorrectionProof.Cover

/-!
Low enclosure, leaves 27974 through 32735 of 138559.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.CorrectionProof.LowTree

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrlrrrlrllrrllrrrlll : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).l 3).l 1).ok := by
  apply Job.checked _ 14 0x529480294a500085284a529083000a5214a5294a000083004a529420014a429425194a4284a320083294a129425080a5280a52106508065284a1014a5214a4094a5290632942100ca5080a5014250140501421214a5094202942329425094a5080a3294a100404294a4214a32948519085284a1294852908529083014a429420294a320ca5294042948418025114a12940529085290a028403094a329401294a0214a4194a429403080a50946529025284a32940518404180a529005290652942518025280a429465080a5014832942528061014a42948129405214a028c20194a428ca5014812940529065280a4080a5014652802321060294a508002
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrllrll : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).l 3).r 1).l 0).l 2).ok := by
  apply Job.checked _ 1 0x14a4
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrllrlrl : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).l 3).r 1).l 0).r 2).l 3).ok := by
  apply Job.checked _ 13 0x529420294a3004a528403294a1014a528020094a5000a520464288a5094a029421014a5200a528401294052940408ca5214a428c05290a5214a418024014a0114a128ca509464294a1014a518025290a520465294202940529061294a0014a408c8529040094a5090a521425194a5080a508c8029485284a3294850946400465290a5204a52900529480094a0294a400460294a4094a5004a5094a028c20010a5008a5094a1194a1294a0084a509465284a308005284a528020294a10146528ca30808129425284052942028ca521461014a129425180a50146408c8528440294a0094a1294a008405290a52800129405214a029025280a4180a5094a42840528065284a5080a500c8128805284a5014a1080a50148528065280a308065294012942529401080a509465280a128c05280a429403080a5194a4094a32948100c84
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrllrlrr : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).l 3).r 1).l 0).r 2).r 3).ok := by
  apply Job.checked _ 12 0x14a1294852908329425080a5214a429481014a4294a408085284a5080a5214a129480080832948229485280a42942529060294a429481294a4194a429420080602942509425290a5210a5214a4214a1284a100061288a52840529420214a5214a518025280a420c05284a1284a5214a4214a1294052148300c251106029425094a129480294852900529483080a5094a4014a429480294a41840428865290a5290a5210a5214a4204a5290a52106508065284a100c01
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrllrlr : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).l 3).r 1).l 0).r 2).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrllrrrllrlrl check_llllllrlrrrlrllrrllrrrllrlrr

theorem check_llllllrlrrrlrllrrllrrrllrl : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).l 3).r 1).l 0).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrllrrrllrll check_llllllrlrrrlrllrrllrrrllrlr

theorem check_llllllrlrrrlrllrrllrrrllrr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).l 3).r 1).r 0).ok := by
  apply Job.checked _ 8 0x14a5080a501425284a12948528420014a329425190602940529025284a5204a5094a4014a42948108005284a32948529400094a501060190a2
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrllr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).l 3).r 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrllrrrllrl check_llllllrlrrrlrllrrllrrrllrr

theorem check_llllllrlrrrlrllrrllrrrll : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).l 3).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrllrrrlll check_llllllrlrrrlrllrrllrrrllr

theorem check_llllllrlrrrlrllrrllrrrlr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).r 3).ok := by
  apply Job.checked _ 12 0x52946029425080a5194a2004a5094a5008a528801004a5088a5214a0094a0294a4004a5014a520024014a4294a1014a320065290a5208a529005288452906029485290a32948519005290a5290a0094a410041294a429005288a5000a308c25280a529001100a5284a52846019445284a129421014a1294452802029445194a2294400802528445290a5004a5094a128c05284a3200a501465280832948529045290a5108a3014a0194a028ca529004294a0014a52140129482008a52882528003084a5290052948008804
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrl : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).l 1).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrllrrrll check_llllllrlrrrlrllrrllrrrlr

theorem check_llllllrlrrrlrllrrllrrrrlll : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).r 1).l 0).l 3).l 2).ok := by
  apply Job.checked _ 2 0x529481
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrrllrl : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).r 1).l 0).l 3).r 2).l 1).ok := by
  apply Job.checked _ 13 0x5284a5080a501484294a4194a1014a429484180a501425290a50148129485280a4094a429481294a4184002948529025290a5010a5214a520c01010a5208602948529085284a50840529420294a4010a529005294802106529045284a5214a4014a520ca5290a520460014a5000a521484294a429480294852948308060094a12948029405290a5010602948529085294a1014a420c01214a410c0129425280a518405280a5200a52900529061094a1294832942528c2528ca501461000a528025280a5084a5214a02946108005284a5094a0294810006129485290a52040529401294a1094a1294252900100025290a52902029425290a52840100464014a520045290a52900129485290a52040529401294a0094a1294a008400080a529420014a029405194a0200232940229485290a509480014a029425284a300025294802948528401194a011083
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrrllrr : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).r 1).l 0).l 3).r 2).r 1).ok := by
  apply Job.checked _ 10 0x52948029464294a4010a521485280a1014a520ca50002529420294a1010a5290052948021065290402948529025290a520ca5214a320405284a0294212942529005284a5200a5214a020405290a529020294a10108329482004a528005280a501025290a5214a4180a5214a428c04294652948129423014a32942529060204052804529481294a428c0529420294a400c20294a0094a5004a5094a128c20010a520883
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrrllr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).r 1).l 0).l 3).r 2).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrllrrrrllrl check_llllllrlrrrlrllrrllrrrrllrr

theorem check_llllllrlrrrlrllrrllrrrrll : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).r 1).l 0).l 3).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrllrrrrlll check_llllllrlrrrlrllrrllrrrrllr

theorem check_llllllrlrrrlrllrrllrrrrlr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).r 1).l 0).r 3).ok := by
  apply Job.checked _ 8 0x14a5080a5214412948529065290a5214a11802029425284a528420014a12948529020194a12942529421000a5094a500403214a508041
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrrl : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).r 1).l 0).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrllrrrrll check_llllllrlrrrlrllrrllrrrrlr

theorem check_llllllrlrrrlrllrrllrrrrr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).r 1).r 0).ok := by
  apply Job.checked _ 9 0x5294852948300ca529065284a0004a5294a000c6529485280a500403094a52940018ca5290a5014a008061204a5214a429481014a5080a528025280a520400094a5080a5214a4294a000401194a428ca5290252846029465280a3094a329405184a501465290a500c20004832948529022
  decide +kernel

theorem check_llllllrlrrrlrllrrllrrrr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).r 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrllrrrrl check_llllllrlrrrlrllrrllrrrrr

theorem check_llllllrlrrrlrllrrllrrr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).r 2).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrllrrrl check_llllllrlrrrlrllrrllrrrr

theorem check_llllllrlrrrlrllrrlr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).r 0).ok := by
  apply Job.checked _ 14 0x14a029405080a5214a0094a42946529020294a1014a500ca5290610040529045290a129405094a528404294a100400094a5080a5214a518025294202942529424000202942529420294a5000852842000465100a50142528ca528001294a100405290a5214a329481000a5014a0214a429420294a4014a520083004a5208a501425294202946529460080a5214a02940508001014a5200a5290012942528405294a408ca2014a329401294a4194a329440094400808529480104a528025294012940529401080052940029405094a029461294a100400094a5004a52802529421000a5094652940129425284a508020294a4014a418c0120ca508804
  decide +kernel

theorem check_llllllrlrrrlrllrrrllll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).l 4).l 3).l 2).ok := by
  apply Job.checked _ 2 0x529420
  decide +kernel

theorem check_llllllrlrrrlrllrrrlllrl : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).l 4).l 3).r 2).l 1).ok := by
  apply Job.checked _ 13 0x14a0294a4004a5094a4294a100405284a5080a5014a1094a028ca5194a408400080a5214a4294a408005280a5094a129405284200002329485290a5214a40800529480294a0094a5004a5094a5004200002529405200a5214a329001190a529002294a00944528ca50146128825284a329445280a20840528045290a2294450940129445280a208c0528045280a4294a4180a5114a0080a22948528025284052800129405014a1214a01144529400290a5014802940520c23288a5014a1288a50106529425014a02906309440094a2280a5094a0104a229445280a2080a229425214a129005280a4194a0290a329405214a018401194a229445184a229425190a5114a229440080a229485094a1014a5004a4194a129065284a02940520c0129405014a029025280a418c80
  decide +kernel

theorem check_llllllrlrrrlrllrrrlllrr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).l 4).l 3).r 2).r 1).ok := by
  apply Job.checked _ 10 0x14a42942129485284a3014a428ca52902529060080a529025284a5284012948528423010a5208a529025114a520805280a4288a5100a5094a02804528041094a129402294a409445294820046529420114a129402294a109445290a5208012940229405194a0280a308c80
  decide +kernel

theorem check_llllllrlrrrlrllrrrlllr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).l 4).l 3).r 2).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrrlllrl check_llllllrlrrrlrllrrrlllrr

theorem check_llllllrlrrrlrllrrrlll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).l 4).l 3).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrrllll check_llllllrlrrrlrllrrrlllr

theorem check_llllllrlrrrlrllrrrllr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).l 4).r 3).ok := by
  apply Job.checked _ 13 0x14a5080a52902429485014a0094a42948529020294a101060294822948528ca518405284a5214a4094a429404294a02906100c0529041294a4194a529003094a520ca5290a520460094a5014a500c03294a52940000c61294a329401194a129401004a529460194a52940018c25294a118ca509420090012942229405280a429425280412948219445290a5114a510c232880529405280a41944329485294252804328861288a511445280a1280a500460094a0280a529025114a4294820144329405194a1280a5280a409443294452802028861214a1284a5080a5014a3080a5094452806029405194a0214a028ca501005284a0184a5094252840529401014a429403014a42942329485180242948528005284a00882528440
  decide +kernel

theorem check_llllllrlrrrlrllrrrll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).l 4).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrrlll check_llllllrlrrrlrllrrrllr

theorem check_llllllrlrrrlrllrrrlrl : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).l 2).ok := by
  apply Job.checked _ 3 0x14a12948528020
  decide +kernel

theorem check_llllllrlrrrlrllrrrlrrlllll : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).l 0).l 1).l 3).l 1).l 0).ok := by
  apply Job.checked _ 13 0x529425290a0094a5000a509045114a5008a5090a220ca52940520ca5208a50142500460294a521485290a50104329402294a0290a4294821944528401194a029481004a5214a0114a5084a529002094a1114a12942529402084a508805284a0288a51140529402094a010465294812942528441288a50144529481288202948501445284a32948510023214a1280a2294a011445284a2004a511405280a308ca50144528ca51002529401190832940529082
  decide +kernel

theorem check_llllllrlrrrlrllrrrlrrllllr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).l 0).l 1).l 3).l 1).r 0).ok := by
  apply Job.checked _ 14 0x5284a5214a4094a029083294a429484194a02842029425290a520405284a529020214a429420294852900420ca5208a50140528025290a0294252804129485280a0090a521482294a409445284a2210a5208602948501425014a028025290a5204a521485280a521020294a4094a42948529081010a5208a5094a429481014a1294a00808429482194a0294a009445288a508005284a50088529045280a129425114a420ca2294a22948428860094a0290a5094a0104a5208a5214a0290251108529043004a5214a1014a5204a2014a129485290202944529005284a229440094a4100252948029425100a5214a520405290a50148128801194a42942029425100a5094a520405284a5114a4004a2004a52900528805290a5080a50148518023214a5200452948029485100a5214a1014a5004a2004a501465284a520023294022940528c05280a329404094a0294011908329482
  decide +kernel

theorem check_llllllrlrrrlrllrrrlrrllll : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).l 0).l 1).l 3).l 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrrlrrlllll check_llllllrlrrrlrllrrrlrrllllr

theorem check_llllllrlrrrlrllrrrlrrlllr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).l 0).l 1).l 3).r 1).ok := by
  apply Job.checked _ 12 0x5290a3294252906029425290a520c042946528c25284a32880429485114a4290a2094a4290a520865284a329482200a521482294852902529483294a418405290a5080a5214a401065294012946528c20294a4014a0190852904529485214a410ca5094052802528001294a4094a1214a4114a42948220ca520801294a028c4528c85284a0280a521483094a4114a0284a52148529043014a0284a52804529481214a12908529043294a129484288a5214441802029425280452804528ca5214602948519440094a428ca5100a501465114a328801214a0114a5184a229425100a50940528485284a0194a010405284a22944029425014a428c2529400104a5208a5094a128c2529400100832948529002
  decide +kernel

theorem check_llllllrlrrrlrllrrrlrrlll : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).l 0).l 1).l 3).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrrlrrllll check_llllllrlrrrlrllrrrlrrlllr

theorem check_llllllrlrrrlrllrrrlrrllr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).l 0).l 1).r 3).ok := by
  apply Job.checked _ 11 0x14a129485290202942528405290a5014a10040129425014a0094a129425180232948529481014a5004a5094a500400094a0284a029405004a5214a408464294a4194a1088a5094a50082529045284a2294a0080a22942519445288a51040510425294812940229425194a128c01194a5204a5208a511405114a428ca521460084a5214a4094a029023214a028440
  decide +kernel

theorem check_llllllrlrrrlrllrrrlrrll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).l 0).l 1).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrrlrrlll check_llllllrlrrrlrllrrrlrrllr

theorem check_llllllrlrrrlrllrrrlrrlr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).l 0).r 1).ok := by
  apply Job.checked _ 13 0x14a501405288a52006510ca5214a029425114a201443184a2294a5214a508c03194a0280a500425280a5004a5280810144129445284a2094a1114a5114a200ca50142528001288a501405280251046029405284a2294a0080a509465114a500c012940219445290a5014a1288a5100a218ca529485280a100c65280a1004a2094a5094a410ca529443184a5208a521445114a0284a029401184042944529005290a22948520025290a501481194a520045284a3288a5114a3200a5094a428c052940128885284a32948520801294022944529005284a2294652002529043094a429405204a520ca5290052806229485214a4014a128ca5090a519480094a4294a408045290a501481294a400861014a129420114a42944528001288a52144528805284a3288a5214a410025290412942528445290a5094612948528402080a50944529482014a12944529001288a5094a010023294a100883
  decide +kernel

theorem check_llllllrlrrrlrllrrrlrrl : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).l 0).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrrlrrll check_llllllrlrrrlrllrrrlrrlr

theorem check_llllllrlrrrlrllrrrlrrr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).r 0).ok := by
  apply Job.checked _ 14 0x14a5180a528c042940528025290a5204a5214a4094a1290a5214a408400180a5208a5094a4014a129483014a4294a0094a500ca529400184032940529401294a3014a500c20190a2004a5014a4214a5080a520c25290a3294852902528460294652948129483010a5014a3094a42940329465284a300405284a329405194a329405180202040528043294a520065294a400c252940520ca5290a52906118025294252942300ca528c6528425284a1000a5280a52942018065294a52840018c24294a4194a1094a129401014a12946129465290200040529485180a5214a129483004a52902528465280a329425184a5014652806528ca32946518420014a4294a1004a5290a3014a529020214a4294252906029485284a520c04080a5008a5094a1014a4294a3004a5214a32948100403080a528c05290a5214a41802529481294a1014a5200a51902029485290a4094a5180a52900429485290a3014a4294a408081014a4104a5214a4294852040529401294a1014a5080a520c2008c04294a400861
  decide +kernel

theorem check_llllllrlrrrlrllrrrlrr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).r 2).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrrlrrl check_llllllrlrrrlrllrrrlrrr

theorem check_llllllrlrrrlrllrrrlr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).r 4).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrrlrl check_llllllrlrrrlrllrrrlrr

theorem check_llllllrlrrrlrllrrrl : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).l 0).ok :=
  Job.join _ 4 check_llllllrlrrrlrllrrrll check_llllllrlrrrlrllrrrlr

theorem check_llllllrlrrrlrllrrrr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).r 0).ok := by
  apply Job.checked _ 11 0x14a5200a520ca528085290a5194a4004012942528405280a32948528061014a028ca501465290a500c20214a5204a529005290a528c01080a5094a4294a100403294a4094a5080a5214a518021014a1294852942008064294a10082029402
  decide +kernel

theorem check_llllllrlrrrlrllrrr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).r 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrrl check_llllllrlrrrlrllrrrr

theorem check_llllllrlrrrlrlrlll : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).l 3).ok := by
  apply Job.checked _ 11 0x14a329401294852846528ca3080a528485284a5190a528481014a3294a1010a528c01190a5014a329425194a1180a5014a0094a50046429485284a3014a029403204a5094a129423014a5080a500c8529460294252840408c45280a519420294252806528c85280a429483094a0290a50148329485290611888029425014a509402194a5088a5014a508843214a5004a42942520ca52146029465214a32806129405214a02906528c05290a520ca518023294852846528c2528ca5200a52806119040
  decide +kernel

theorem check_llllllrlrrrlrlrllrll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).l 0).l 4).ok := by
  apply Job.checked _ 11 0x5280a5014a52004528ca5290a20082528ca501461194a128ca508c05284a3280a500c8529465208a518ca029463294651902229465284a3294242948518443
  decide +kernel

theorem check_llllllrlrrrlrlrllrlr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).l 0).r 4).ok := by
  apply Job.checked _ 15 0x14a500ca5284a528820114a1294a008045290a029425014a1290a5080a5014a001483194a0280a500402294a128ca51904529405214a3014a020ca5094a0290a02940520c612942010465294a0088a5088a5114a2294a010420294a1114a1280a528421294a008045284a42942520463214a12942528020294852846529420294a401441100a51948529065284a50146528c2528c032940029425094a2004a5094a3194a0014a028c2410ca5214a1194a1294a1080a519465294011004528ca519425194a320864094a528025280a2008a5094a5004a229445280a208041294a0288a510045294652804229463090a5214a428ca518ca528025280a10084529465214a31886529465214622948320405280a5284a3114a0194a028c8229485194a5088a508ca508ca509464104a519485290a308ca5094852846528464294a1114a1194a1194a128c80294a5188a1114a3214a519422194a428c65284a328c8528ca42948300462
  decide +kernel

theorem check_llllllrlrrrlrlrllrl : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).l 0).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrllrll check_llllllrlrrrlrlrllrlr

theorem check_llllllrlrrrlrlrllrrl : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).r 0).l 4).ok := by
  apply Job.checked _ 12 0x5280a50946529401294a1010a5284832942528c8529061014a429403294a1014a029461214a52006528ca50142429483080822948529065290a5204a528083294852906100ca5094a5010a520ca5094a02906029445284a4180a5214a4094a4194a5084a509483014a12942520ca5094a100001294a1014a3014a0280852946029445180a50146408ca501405214a0280a4094a5004a4194a429461190a528085284052942029404194a12940520c25288a519483294a000405280a1280a518ca501464194a3284a329464294632044528ca5094852846528465284a500c8528ca4294032946408860
  decide +kernel

theorem check_llllllrlrrrlrlrllrrrlll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).r 0).r 4).l 0).l 2).l 3).ok := by
  apply Job.checked _ 10 0x5290a5204a508ca5014a128c052940518885284a5214a4094a1180a52840528064094a428ca52840528081180a52888529425208052948029405194a020025280a32940518464294a1214a1194a5094a12840029405090a5214a428403294a3014a020c05290a5214202940520ca5214a100c81
  decide +kernel

theorem check_llllllrlrrrlrlrllrrrllr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).r 0).r 4).l 0).l 2).r 3).ok := by
  apply Job.checked _ 12 0x5290a5094a4180a52800529401294a020c01294a501005294802948308ca5094a1094a5204a50946528ca5008a509465288a518401014a5080a5114a02902029425284032086529421294252842129425284a3014a428ca5214a0184a5194a128c2529423294830800528ca329485184a5014652806528ca3294651842020c20294252848529483294a418405284a5190a528425284a52840418025284a029421294a1094a129421084052948029483294a3014a509460204a5214a029401294032940519045294051946229405194a028c0129445280252806408064294a5210a52848329425294202940529084180a5014a508085294802948320ca5280a508085284a529083294a52106100445284a1284a5014a429425290802942529065284a1014a12842029425294802940520405284a52142020c43294a5000a129483294a42946508060184a509425094a028ca50946029405094602942501464194a429425014852906309001
  decide +kernel

theorem check_llllllrlrrrlrlrllrrrll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).r 0).r 4).l 0).l 2).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrllrrrlll check_llllllrlrrrlrlrllrrrllr

theorem check_llllllrlrrrlrlrllrrrlr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).r 0).r 4).l 0).r 2).ok := by
  apply Job.checked _ 1 0x14a0
  decide +kernel

theorem check_llllllrlrrrlrlrllrrrl : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).r 0).r 4).l 0).ok :=
  Job.join _ 2 check_llllllrlrrrlrlrllrrrll check_llllllrlrrrlrlrllrrrlr

theorem check_llllllrlrrrlrlrllrrrr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).r 0).r 4).r 0).ok := by
  apply Job.checked _ 8 0x529425094a5080a508ca500405284a329485290252906529480294230808529425180a5094a32948101062
  decide +kernel

theorem check_llllllrlrrrlrlrllrrr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).r 0).r 4).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrllrrrl check_llllllrlrrrlrlrllrrrr

theorem check_llllllrlrrrlrlrllrr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).r 0).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrllrrl check_llllllrlrrrlrlrllrrr

theorem check_llllllrlrrrlrlrllr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).r 3).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrllrl check_llllllrlrrrlrlrllrr

theorem check_llllllrlrrrlrlrll : (((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).l 1).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrlll check_llllllrlrrrlrlrllr

theorem check_llllllrlrrrlrlrlrl : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).r 1).l 3).ok := by
  apply Job.checked _ 11 0x14a3284a5094a4284602940529482194a5080a5214a018024294a0214a520025284a50946528c82294a51040529401194a12940320405290a5280812948528c45280a500ca50146408065284a029485188a5014a1214a429420184a50144528c8528ca5190a5214a418023208a5214a5208252940429425290a00886529401280a5190a509405214a4280612940528c45290a520ca51802329405194a029403094a22946119040
  decide +kernel

end StatePeaks.Proof.CorrectionProof.LowTree
