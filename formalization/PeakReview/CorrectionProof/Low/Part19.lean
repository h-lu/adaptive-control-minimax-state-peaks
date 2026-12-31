module

public import PeakReview.CorrectionProof.Cover

/-!
Low enclosure, leaves 89379 through 94127 of 138559.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.CorrectionProof.LowTree

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllrllrrlrllllrrr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).r 0).r 2).ok := by
  apply Job.checked _ 15 0x5280a5014a12940128405280a5014a5000a5094a0094a5214242940508400294a0014a0284a5094a5090052942408003114a52800008065294a0284a1000a5094a109420294a5290a32142028405294a428400294a508085194a12940029421014a521424294052940108025284a5084a5284852942008065284a528440294a509005290632942528405280a1294a3194a500020004a5094a1294a408045290a5214a1100a529003194a529005280a528000088a5214a5080a509464014a50946018c24008a5014a5014a5004a1000a5290a12840529401294a0004a5004a5214a109420010a528405280a5084a5094a42940129483200a5214a520083014a029405284a1294a0214a10800008c4100c82
  decide +kernel

theorem check_llllrllrrlrlllr : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrrlrllrllll : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).l 2).l 0).ok := by
  apply Job.checked _ 13 0x5294250942511465284a5200a52148300ca5094a101445284a5080a5214a408001294a12942029425110a5214a4080a5208a5214a029025290a501481014a22944128801180a5214a0008a50942528825284a5080052942519445280a2294a100c03094a129402288a5014a4094a10040529480110a5284a520ca5208a5014a409445290a5094a100400294a0094a129420014a12942528400294252940101005290a528000104a5208a5094a1014a129420014a029401214a2288a501481014a5094a4194a1214a3290a2294a4180232942521440094a0100a5014a429005280452940129420294a400825290a52148129425194a1200a5214a520402194a4114a429481294202942528825288012948201061
  decide +kernel

theorem check_llllrllrrlrllrlllr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).l 2).r 0).ok := by
  apply Job.checked _ 12 0x5290a5080a5094a520401294a0094a129401014a0280a5084202948528405284a529020094a1294252840029405014a1084042948529481014a5204a5214a428c20094a52148028ca52800329485194a42948028ca3004a529002294a101465284a129421014a02940429483294252904529060094a508041014a4294a4080a529025290a521461004a5194a028c25284a52148128ca50142328805290a329425094a1080a5014a4214a129482014a428061294a40082020ca5094a520402
  decide +kernel

theorem check_llllrllrrlrllrlll : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).l 2).ok :=
  Job.join _ 0 check_llllrllrrlrllrllll check_llllrllrrlrllrlllr

theorem check_llllrllrrlrllrllrl : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).l 0).ok := by
  apply Job.checked _ 15 0x5284a12942429425094a42942429425280a02802329425094a0094a1014a4290a520065284a5080a5080a5094a4010a52902528c85294812948400c25290a5200a52906529001008a509485284a4294a0094a02940518403114a1014a5004a5080a5014a0094a0204a501485280a4090a52802529425280a510402094a02940520465280a5014812942320ca5290252940129403194a12940518c85284a5080a52802528405280a4194a318ca5214a0290a319020294252848528805290a5094812944008041194a1284a5214a1194a1284a129421294a4080a5214a42948008c45290a508ca52884500405290a5284252940100ca521405290a0094a0294a400485284a329424294a0094a4114a02948118062294a129402114a5114a2088a50802008c82
  decide +kernel

theorem check_llllrllrrlrllrllrrlll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).l 4).l 2).l 3).ok := by
  apply Job.checked _ 13 0x14a12948229485280a52004129483294252940129405294010804528465294a0094a5084a2008a508c8029425014a528802194a129483294a5088652840008ca5290a500c4529401194a229405104a528425114a2294051040129423294a0114a229441094a1294202942508405284602944529401014a429405290a508002094a02940029485294a10004128c6528464294a2194a0014a12948008c40294a128c45290a32946528ca508020194a5188a5014a3094a1294a000c23214a4294852902028ca528485294202940529024014612948529420114a011465290a5094a029481008a52800228c25280a42948228ca521445280a42940209461200a5094a4194a520ca508005284a520ca5214a4294812942018023114a329405204a509485284a528020188a5094a1014a029085280a508045194a0290a229405214a0104a5214a0114a12842029483094a0290a52840229485284a528020104a508c85284a129421294832948529021014a1290a508ca5094852846018801
  decide +kernel

theorem check_llllrllrrlrllrllrrllr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).l 4).l 2).r 3).ok := by
  apply Job.checked _ 9 0x14a129424294a0014a029420014a029400294252940100025288a501441294852804129405094a108005284a5080a5014a029420004a50148528045280a4294a00082029425114a10140528420094a029405100a5014852804129485284a508045284a50840029405214a500045284a4294052940000825288a5080a02942100482
  decide +kernel

theorem check_llllrllrrlrllrllrrll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).l 4).l 2).ok :=
  Job.join _ 3 check_llllrllrrlrllrllrrlll check_llllrllrrlrllrllrrllr

theorem check_llllrllrrlrllrllrrlr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).l 4).r 2).ok := by
  apply Job.checked _ 5 0x14a529403294a418443
  decide +kernel

theorem check_llllrllrrlrllrllrrl : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).l 4).ok :=
  Job.join _ 2 check_llllrllrrlrllrllrrll check_llllrllrrlrllrllrrlr

theorem check_llllrllrrlrllrllrrrlll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).r 4).l 2).l 3).l 1).ok := by
  apply Job.checked _ 15 0x529424294a4214a40946029425284052906329405284a5214a008005294052840009465284a5094a1014a0290a5088a2014a5080a5114a0094a50888528040088a508c85290a5214a100ca5214a4294201846029425284a4294a000c4529461294452942008065290a5094a1014a5004a5014a108002294a1008a509485284a5214a508020114652942010ca520ca5094a1014a12942511005290a5210a229421014a5080a52840528405280a1080a528445114a0288a50942101465190652886129425094a1094a1094a5094a500402180a5114a409445290a22948510405288a5104a229485114a42882028ca3194a4194a4290a229485100a521485114a1004a521445290a2094a4288a509421014651946329443094a1284a5084a5094a12040429465290a3094a2294852804129485280a408c05290a5204a5094a029020294052802320c40
  decide +kernel

theorem check_llllrllrrlrllrllrrrllr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).r 4).l 2).l 3).r 1).ok := by
  apply Job.checked _ 15 0x14a4294a2010a5014a50900128ca5094a508045290a5094a02948100825194a528402294a12940529020104a3200a5094a1014a4194a129425094a12948418c03294852848529420194a508ca508065290a52840129405294010944028ca509485284a5094a10004529400114a029481294a500425100a328c652906129405114a229441094a52800229445284a10040529065294812948229425080a329485114a42882519401080a5280a2194a508c25280a51040329425114a128805194a22942029485280a528000104a52800229483094a229441294a0114a50082028ca521445284a520825194a1284a10040529443294002942528c0119040
  decide +kernel

theorem check_llllrllrrlrllrllrrrll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).r 4).l 2).l 3).ok :=
  Job.join _ 1 check_llllrllrrlrllrllrrrlll check_llllrllrrlrllrllrrrllr

theorem check_llllrllrrlrllrllrrrlr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).r 4).l 2).r 3).ok := by
  apply Job.checked _ 11 0x5290a5084a5094a0090a52900529480094a129421294a0094a129420080052948029485290012942528425284a5094a100400214a5094a1014a128885290a52904129482014a1284a1014a1290a5214a4088a5088a509425080a508023014a5014a50808529424294a1200a5094a1014a5088a220003294a4294a4200a5094a50900529405090a509425284200006129425094a1094a1094a108022
  decide +kernel

theorem check_llllrllrrlrllrllrrrl : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).r 4).l 2).ok :=
  Job.join _ 3 check_llllrllrrlrllrllrrrll check_llllrllrrlrllrllrrrlr

theorem check_llllrllrrlrllrllrrrr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).r 4).r 2).ok := by
  apply Job.checked _ 4 0x52942528ca500463
  decide +kernel

theorem check_llllrllrrlrllrllrrr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).r 4).ok :=
  Job.join _ 2 check_llllrllrrlrllrllrrrl check_llllrllrrlrllrllrrrr

theorem check_llllrllrrlrllrllrr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).r 0).ok :=
  Job.join _ 4 check_llllrllrrlrllrllrrl check_llllrllrrlrllrllrrr

theorem check_llllrllrrlrllrllr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).r 2).ok :=
  Job.join _ 0 check_llllrllrrlrllrllrl check_llllrllrrlrllrllrr

theorem check_llllrllrrlrllrll : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).l 4).ok :=
  Job.join _ 2 check_llllrllrrlrllrlll check_llllrllrrlrllrllr

theorem check_llllrllrrlrllrlrlllll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).l 2).l 0).l 1).l 3).l 0).ok := by
  apply Job.checked _ 13 0x5284a5080a5094a1004a5290a520ca5280052940308460294a428c65284a508025284a5084a5094a108004294a129482294802948529025290452840129485290022940511405290a229480094a500444180a509402294a429483294a0014a429484184a529065280a500025284a5080a5094a10002029425108a5214a4014a029400094a5004a5284202940529025284a5094a100400194a12884429425114a128885290a52040529045284a5080a5094a1000a5094a209440094a129482294202948229425114a128805114a128801214a41006129425280a329405184a509445284a209440194a0294212940528420214a1290a5008a509485114a128801014a1280452942529421094a129421014a1294212942528420014a128ca5014a0000a5014a1094a029001214a5204a0288a5094a01144129405214a02902428803090a5094a500402
  decide +kernel

theorem check_llllrllrrlrllrlrllllr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).l 2).l 0).l 1).l 3).r 0).ok := by
  apply Job.checked _ 10 0x529400294a100ca5208a5214452948328825290a5204a521445290a520001000a528025284a5204052904528ca5204a528005290a520020294652902529480294a4004042948529002004a52800529420194a4114a1288a5014a1080a509445280a508404014a5004a5014a4080a5208a5194a4094a5000a529001014a5184a5214a108085290a520040090a529002
  decide +kernel

theorem check_llllrllrrlrllrlrllll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).l 2).l 0).l 1).l 3).ok :=
  Job.join _ 0 check_llllrllrrlrllrlrlllll check_llllrllrrlrllrlrllllr

theorem check_llllrllrrlrllrlrlllr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).l 2).l 0).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrrlrllrlrlll : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).l 2).l 0).l 1).ok :=
  Job.join _ 3 check_llllrllrrlrllrlrllll check_llllrllrrlrllrlrlllr

theorem check_llllrllrrlrllrlrllr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).l 2).l 0).r 1).ok := by
  apply Job.checked _ 14 0x14a50944529063294a5010a520ca520861294a12942528400294a3014a51808329425280a52040529401294252840020460294a1284a1288a520c65294a00944528463094a5094a1014a5200a509065294012942528400294a1014a51808308c04294a42948129485284202942029485014a1094012940528c25280a32940518405280a329405184a5094a1094a12942100025290a329485184a5290222946528c25290a520ca520025290a520041014a028ca229465280a3004a501465280a3094a028ca5094a10040129465290a3094a0114a428ca5194012940208085284a5080432942528405284a50800528405280a02942128025290a5004a500ca22946528c25280a32940518401294a4094a0114a42946129402080a528022294a4014a129420094a22942510405280a5200a52900528801194a111064180a528405284a508002
  decide +kernel

theorem check_llllrllrrlrllrlrll : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).l 2).l 0).ok :=
  Job.join _ 1 check_llllrllrrlrllrlrlll check_llllrllrrlrllrlrllr

theorem check_llllrllrrlrllrlrlr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).l 2).r 0).ok := by
  apply Job.checked _ 12 0x14a5200a5214a1010a528405290a508081294a0214a501025290a5080a508405290a5080a029421080a528085290a5194a400405294852802029425290a52146101025290a5214a429481000a520ca5214a500003294822940529085290a5204a521425284051000529401294a100061294a421465284a5084052942029483294252904529060094a5200452942028ca50942528420294052808528065284a5208a520c01294a10088100ca5214a520402
  decide +kernel

theorem check_llllrllrrlrllrlrl : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).l 2).ok :=
  Job.join _ 0 check_llllrllrrlrllrlrll check_llllrllrrlrllrlrlr

theorem check_llllrllrrlrllrlrrlllll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).l 4).l 3).l 1).ok := by
  apply Job.checked _ 14 0x5294832942528425294012942528400008a5094a1080a5284a5214a408045294a0094a12942000825290a5200a529400104a52942010ca5214a5204a52840528ca501020114a528002294452948200461194a5094a129420008a5284a5080a528044104a5014a429480094a429425290a528401008252948129405194a50048118c85284a5080a528020294a00940528421294a4094a429480294a4114a429481004a521445290a329482094a5204a5014a008405288a5194a4104a5094a52042020445280a5214a4004a5014a2294a0080a5114a500405280a41844118ca5094a1014a0280a508425284a5014a429480094a5008a5114a2084a5094a12942008022294a4094a528405194a028c8208c64014a1290a5214a4094a4204a5080a528ca5184a528065014a12942518c2129465290a520c24294252908018402
  decide +kernel

theorem check_llllrllrrlrllrlrrllllr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).l 4).l 3).r 1).ok := by
  apply Job.checked _ 11 0x5284a32946029465284a50004129420294250942528425284a1284a5080a5214a0080a5094a429481014a02940100445280a329405180a5214a0094a0194a4294012940300465284a12946129420294a0094a1014a129420004a5094a1014a5204a520ca5290252906008c85290a508ca5200a519485284a4094a400402
  decide +kernel

theorem check_llllrllrrlrllrlrrllll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).l 4).l 3).ok :=
  Job.join _ 1 check_llllrllrrlrllrlrrlllll check_llllrllrrlrllrlrrllllr

theorem check_llllrllrrlrllrlrrlllr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).l 4).r 3).ok := by
  apply Job.checked _ 2 0x5284a1
  decide +kernel

theorem check_llllrllrrlrllrlrrlll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).l 4).ok :=
  Job.join _ 3 check_llllrllrrlrllrlrrllll check_llllrllrrlrllrlrrlllr

theorem check_llllrllrrlrllrlrrllrllll : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).l 3).l 2).l 1).l 0).ok := by
  apply Job.checked _ 13 0x52942529025280a418ca5284a0294632948528c6528401184a5284a3194a5214a4094a129063090a529020294a1294852902529481214a1014a5208a5290412942528420294a408025280a3280a501405014a4184a5214a1014a4194a5208a5014802940520c252948129483294a309001188a5194a1294632942528c65004a521485290a4094a5204a520ca528c24194a4294810044429485290a408061
  decide +kernel

theorem check_llllrllrrlrllrlrrllrlllrl : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).l 3).l 2).l 1).r 0).l 4).ok := by
  apply Job.checked _ 11 0x5280a5094a429481014a129405104a5014a108002294a5204a5214a0080a501445014a10804129405280a3094a500405290a5090a5094a1014a500403094a428ca5214a4094a520460294a4094a5080a5194a320405290a5214a429020184a521445284a519005290a429482294852902528480094a42948029445290a40046529481288a5094a12880129465290a0094a1288a528020080a519445284a509440094a42946129405290a0084042944528ca2094a5204a52804528061014a329485104a5014a5280020808308043
  decide +kernel

theorem check_llllrllrrlrllrlrrllrlllrr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).l 3).l 2).l 1).r 0).r 4).ok := by
  apply Job.checked _ 11 0x14a42948129425290a520405284a5014a1080a509420014a12942528400294050940528420088a5214a5008a528041014a528480194a4294a1014a5104a508c80294a509003094a0290a520ca5114a518025294812948528021014a1294a4080a521445290a518401214a429485200a521445294a100801188a5214a500465290a5080a5094a129420004a50144529401014a429401294a4008202948519445284a509440094a029485004a5214a0094a520041010a52902528465290a5204a508c85294822944529402004a50146529420114a5004a5284022040310403
  decide +kernel

theorem check_llllrllrrlrllrlrrllrlllr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).l 3).l 2).l 1).r 0).ok :=
  Job.join _ 4 check_llllrllrrlrllrlrrllrlllrl check_llllrllrrlrllrlrrllrlllrr

theorem check_llllrllrrlrllrlrrllrlll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).l 3).l 2).l 1).ok :=
  Job.join _ 0 check_llllrllrrlrllrlrrllrllll check_llllrllrrlrllrlrrllrlllr

theorem check_llllrllrrlrllrlrrllrllr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).l 3).l 2).r 1).ok := by
  apply Job.checked _ 11 0x5284a0294812942528405290a508025280a5004a5094a1014a12942000402294a4094a4194a4294a4080a528403094a42940129423294a4294802944528ca521001114a4294a40046100ca509405280a1094a1294a4080a5094a429481004a5014a0094a129420294a008020114a5200a520ca52902528060294a50804529481194a50146229405194a028c010046429425284a3194a129421214a129425214a118ca5094a429485004a520c6500420
  decide +kernel

theorem check_llllrllrrlrllrlrrllrll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).l 3).l 2).ok :=
  Job.join _ 1 check_llllrllrrlrllrlrrllrlll check_llllrllrrlrllrlrrllrllr

theorem check_llllrllrrlrllrlrrllrlr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).l 3).r 2).ok := by
  apply Job.checked _ 6 0x14a1294a0084a5194a500440294252842029465290a5204a5094a100045284a52804500401
  decide +kernel

theorem check_llllrllrrlrllrlrrllrl : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).l 3).ok :=
  Job.join _ 2 check_llllrllrrlrllrlrrllrll check_llllrllrrlrllrlrrllrlr

theorem check_llllrllrrlrllrlrrllrr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).r 3).ok := by
  apply Job.checked _ 2 0x5284a1
  decide +kernel

theorem check_llllrllrrlrllrlrrllr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).r 4).ok :=
  Job.join _ 3 check_llllrllrrlrllrlrrllrl check_llllrllrrlrllrlrrllrr

theorem check_llllrllrrlrllrlrrll : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).l 0).ok :=
  Job.join _ 4 check_llllrllrrlrllrlrrlll check_llllrllrrlrllrlrrllr

theorem check_llllrllrrlrllrlrrlrlllll : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).l 4).l 3).l 0).l 2).l 1).ok := by
  apply Job.checked _ 13 0x14a5080a50142529424294a00040029405284a501420004a508ca5094a0094a2014a229441094a12942528402080a52902529480294a4004a5214a408c0329425284a500405290a528002288a528085284a100405280a5014202948528485290a528401114a1100a3194a4194a029405080a52840528405280a1080a520c25284a129421294a010ca5280452940208405290a5204a5014a4114a42948510025290a52808118064
  decide +kernel

theorem check_llllrllrrlrllrlrrlrllllr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).l 4).l 3).l 0).l 2).r 1).ok := by
  apply Job.checked _ 13 0x5280a5204a5114a22944009440294a1014a5010a5084a5214a4094a509020004a5284052940128805194652942029405114a0294440944028ca308ca508ca52144528805280a22944508025290a5004a5088a5114a428820214a0288a5280252904029485280a4014652948011461194a2194a229420288a521405280a10944128ca5094a0080a5214a009445290a029425004a209465284a1294010102029405094a1094a5004a5114a41840329485280a52002529401288a5014a41144101465280a5010a5210a5094a1294a008002294a0008a5014a4094a22944528801288051946329483094a0288a5094412944528825288a50840029445280a2094a5208a5094a410403294032948529025114a029485004a209465284a128405284a22948528025104a32942509420204052940510ca5084a5014a42948208064
  decide +kernel

theorem check_llllrllrrlrllrlrrlrllll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).l 4).l 3).l 0).l 2).ok :=
  Job.join _ 1 check_llllrllrrlrllrlrrlrlllll check_llllrllrrlrllrlrrlrllllr

theorem check_llllrllrrlrllrlrrlrlllr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).l 4).l 3).l 0).r 2).ok := by
  apply Job.checked _ 6 0x5290a5210a3294a018ca5214a121465284a0184a5014a328ca50040529485188a5094a100c81
  decide +kernel

theorem check_llllrllrrlrllrlrrlrlll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).l 4).l 3).l 0).ok :=
  Job.join _ 2 check_llllrllrrlrllrlrrlrllll check_llllrllrrlrllrlrrlrlllr

theorem check_llllrllrrlrllrlrrlrllr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).l 4).l 3).r 0).ok := by
  apply Job.checked _ 10 0x5284a5014a129401000a3294a0014a0284a509425294222942100005190a5094a1214a1294252942020c0329485094a5090a528485194a509020014a5014a0080a52942000461
  decide +kernel

theorem check_llllrllrrlrllrlrrlrll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).l 4).l 3).ok :=
  Job.join _ 0 check_llllrllrrlrllrlrrlrlll check_llllrllrrlrllrlrrlrllr

theorem check_llllrllrrlrllrlrrlrlr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).l 4).r 3).ok := by
  apply Job.checked _ 12 0x5280a5214a4094202948529020294a0014a5090a5280852940408005280a528005280a1294a120000094a5290a5094402948529005110a5014a029420014a5000a509440204a50942508065280a5080a5214a11144429425094202942008c05290a129405094a5010a50840029425094a1094a1094a108022
  decide +kernel

theorem check_llllrllrrlrllrlrrlrl : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).l 4).ok :=
  Job.join _ 3 check_llllrllrrlrllrlrrlrll check_llllrllrrlrllrlrrlrlr

theorem check_llllrllrrlrllrlrrlrr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).r 4).ok := by
  apply Job.checked _ 15 0x5280a5214a4014a4080a5214a12940508005294a0010a52800129425094a1094a1080a509420014a5214202940528405014a10802229425284a528404294a418c05294a508080094a129405280a1014a1080a329425280a1014a521445294200944229405280a100405280a5094a508080294a501420004a328c65190a5214a421465290a521481288a5080a5014a0094012948329425094a1094a1004a5014a409445284a229420014a5208a5114a0004a5208a50802528865290a5200a2294a0014012940029405094a109401294a200c24100a52846529404094a429461294a1014a1190032940509465280a129425284a101464014a52840029405094a1014a129400094a129421294252880029425290a52040120805290a5204a52902528465290a3294851848018403
  decide +kernel

theorem check_llllrllrrlrllrlrrlr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).r 0).ok :=
  Job.join _ 4 check_llllrllrrlrllrlrrlrl check_llllrllrrlrllrlrrlrr

theorem check_llllrllrrlrllrlrrl : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).l 2).ok :=
  Job.join _ 0 check_llllrllrrlrllrlrrll check_llllrllrrlrllrlrrlr

theorem check_llllrllrrlrllrlrrr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).r 2).ok := by
  apply Job.checked _ 5 0x52940529463200a5094a028480
  decide +kernel

theorem check_llllrllrrlrllrlrr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).r 2).ok :=
  Job.join _ 2 check_llllrllrrlrllrlrrl check_llllrllrrlrllrlrrr

theorem check_llllrllrrlrllrlr : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).r 4).ok :=
  Job.join _ 2 check_llllrllrrlrllrlrl check_llllrllrrlrllrlrr

theorem check_llllrllrrlrllrl : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).l 3).ok :=
  Job.join _ 4 check_llllrllrrlrllrll check_llllrllrrlrllrlr

theorem check_llllrllrrlrllrr : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrrlrllr : ((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).r 1).ok :=
  Job.join _ 3 check_llllrllrrlrllrl check_llllrllrrlrllrr

theorem check_llllrllrrlrlr : (((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).r 0).ok := by
  apply Job.checked _ 16 0x14a5000a5094a129424014a521420090a528405284a5080a5094a0094a5090a50840020ca501425284a1014a129485094a5080a500480294852948029481004a5094a1294252942400005294a50800008c65284a5084a5094a1084a52800509401294a1014a1294012942528025284a5004a508400014a5080a520ca529400004a5290a5094a129420008a5014a5004a5094a1000442948528485284a5014a0080a5014a1014a129420294052842001041114a0294852900110085294202942528025290a520ca520ca5014a028401000a52848528465294a3000a5284a3004a5284a3014a5214a0180242940528c25294251808301065290a1294a42840529480080a5094a12840529405280a501425284a1000a5014a1014a12942528400014a1294052840009042294a0094a5000252940129425284010080429425284a5094a128400014a5080a508ca5094a4284a508405284a329425284a508005280a508020214a509460294a128c041808308c80
  decide +kernel

end StatePeaks.Proof.CorrectionProof.LowTree
