module

public import PeakReview.CorrectionProof.Cover

/-!
Low enclosure, leaves 32736 through 37511 of 138559.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.CorrectionProof.LowTree

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrlrrrlrlrlrrl : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).r 1).r 3).l 0).ok := by
  apply Job.checked _ 15 0x529462294a4094a128ca5090a5194a028c2029485014a0094a5204a521065280a509483004452942529462088052940129425014a0088a529421294a0080a5014a520c20114a029425014a028025280a4294a029041194a0294a128ca410c0208ca5094a1280a500445294a0094a500402294a501402294032940519041190a5094a2294a108ca5094a2014a200440094a029405194a509462294a008022294a4080a529401294a008045294252800528065280a320825280a509462194a52842528462014a428ca52146129423204622942528465284a5000a0294a128ca52802028041294a12804529402094a508405284a429423194a128ca029403204a5094a128c25284a32942408c44
  decide +kernel

theorem check_llllllrlrrrlrlrlrrrl : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).r 1).r 3).r 0).l 4).ok := by
  apply Job.checked _ 12 0x14a329400294a329463104a5094a22948129423014a0294a0114a22948518022014a1294a510440294a5004a508c40214a1294252848528460294a4288a5214a308045280a5114a4094a1288052940518c02094a5114a1008a5280a3114a32046029485284a52882429483014a50146229405214a0184a50946301025280a3294a51844029405014a1190a528c052942518085284a3294232946400462
  decide +kernel

theorem check_llllllrlrrrlrlrlrrrr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).r 1).r 3).r 0).r 4).ok := by
  apply Job.checked _ 14 0x14a5188a528c01294a128c052942528460094a5284802948329425294202942300485290a5190a5194a028c81194a429485114a2214a028ca501461008a521405280a22944429405214a529002080a5214a520405280a520083104a52942029483114a42942529060094a5200a529001194a528045288a0094a0294a10086229425014a1094a5114a1288252940229445294020040218405280a529025290452940229420008a52808529442294a418405284a029421004a5290a22944528400114a5200a520ca529402114a0290a520c2008c81294a128c45280a501461014a0294a028c41214a12942429423294a228ca509460114a5284a3014a028c822940518c20294a429480114a42942518025290a50806408c02
  decide +kernel

theorem check_llllllrlrrrlrlrlrrr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).r 1).r 3).r 0).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrlrrrl check_llllllrlrrrlrlrlrrrr

theorem check_llllllrlrrrlrlrlrr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).r 1).r 3).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrlrrl check_llllllrlrrrlrlrlrrr

theorem check_llllllrlrrrlrlrrlllll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).l 3).l 2).l 4).ok := by
  apply Job.checked _ 12 0x14a1294a50040528405280a508485290a509481188a5014a32940518443294a128c45284a3214a128c64294a329461114a500465284a3200a5280a0290a520ca521461114a509462194a3284a5200a500c8529465188a519001294a3114a3294051844528ca5184a518085280a02946429405014a320c23
  decide +kernel

theorem check_llllllrlrrrlrlrrllllrl : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).l 3).l 2).r 4).l 3).ok := by
  apply Job.checked _ 9 0x14a0294642942528ca521461014a508065280a5004a500c8229485284a3294242942520c4029465280a329423014a12942029403214a429465214a418801
  decide +kernel

theorem check_llllllrlrrrlrlrrllllrr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).l 3).l 2).r 4).r 3).ok := by
  apply Job.checked _ 15 0x14a129464294a4014a52002529424194a128ca5094a128ca521465284a328c20100a528825280a3294851840529420190a509465284a528404294a520803294a128c03014a5090a5094a128ca509040294a508803204a528405280852906529425180a50146408c0528ca50146129405194a428c24294a128c4528485284a4194a5188a52146129423294a111464080a52840529401214a12942018c82294a1214a129485214a0290a4094a129065284a4188a5214a428c2029425294222942429423114a128c6529425188a508c8529425208a520c0129405214a0194a1290a508c2329425214a4194a1290a520c25290a518464100a528085294651942029465294802948329483014a12942521460294a100c8529485180a5284051902529425180a501464180a5290052906529405208a5090a5014812940509483014a5090a52146019045290a51946528ca4290a5094832946520c4528ca429483094a4284a508c6528ca4294232946320801
  decide +kernel

theorem check_llllllrlrrrlrlrrllllr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).l 3).l 2).r 4).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrllllrl check_llllllrlrrrlrlrrllllrr

theorem check_llllllrlrrrlrlrrllll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).l 3).l 2).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrrlllll check_llllllrlrrrlrlrrllllr

theorem check_llllllrlrrrlrlrrlllr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).l 3).r 2).ok := by
  apply Job.checked _ 3 0x5294032946528c04
  decide +kernel

theorem check_llllllrlrrrlrlrrlll : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).l 3).ok :=
  Job.join _ 2 check_llllllrlrrrlrlrrllll check_llllllrlrrrlrlrrlllr

theorem check_llllllrlrrrlrlrrllrlllll : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).l 1).l 0).ok := by
  apply Job.checked _ 9 0x14a4294a520c65014a42882528ca50880528ca429463188a528ca429483114a028c64
  decide +kernel

theorem check_llllllrlrrrlrlrrllrllllr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).l 1).r 0).ok := by
  apply Job.checked _ 15 0x529460294a3014a4094a4194a329425190a5214a1014a428025290a1294a10106029425284852948529003004a5214a12948029483014a5200a520c23014a1294a1214a4080a50948528465284a32948528025284602942528405280642948501425280a501061100a529005280a4294012940520c03214a4294a028404294a41940528425080a52948029483014a12940520083094a129425284252842529425208a50106329425080a029425084a5194a5094a1008a5180a5194612940501423294851942528464114a5094852806220ca5014a520ca12940520c61014a3294a4014a4094a4180a5094a12900528064294a1290a3114a4194a328c8029485290a4014a429005280a029061188a5014a3214a0290a500ca5214a428c0529480094a0290a5014812942520c022948528025290a300ca5094252906528c60294a0284a32804528ca3214a51886429425284a3014a328405014a328c6528ca328c81114a4294a31142528465284a320864
  decide +kernel

theorem check_llllllrlrrrlrlrrllrllll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).l 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrrllrlllll check_llllllrlrrrlrlrrllrllllr

theorem check_llllllrlrrrlrlrrllrlllrl : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).l 0).ok := by
  apply Job.checked _ 12 0x14a028ca501425014a0280252948519405290a3088a509464194a4294a418405280a5290a329043294a1280a520c612940508025284a32940429483294a1114a0214a41846229425294251948229425014a0004a50948528463114a5088a508c64
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlllrrl : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).r 0).l 4).ok := by
  apply Job.checked _ 12 0x14a0280a5214a1184a528c05280a3014a429403294a028c40094a5008a5214a200465284a501485290a0094a1290622942518c0529402294852900129425180a52844500c85290a50946029405214a0180a52900529065290a50146528c82004a5214a4014a5008a500c2329405194a028c2528ca528c41014a0294251886429425014a429065284a521483094a1290a520c60088a5014a5004a0294032940519045290a5094a128c4528465284a320823
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlllrrrll : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).r 0).r 4).l 2).l 3).ok := by
  apply Job.checked _ 9 0x528ca5214a508025284602942529441014a50806429425280a3294051844529422194a5088a3200a50946529460294a4004a528403014a12940528c20294a100c85284a521465280a428c22294a110ca50946519001
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlllrrrlrl : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).r 0).r 4).l 2).r 3).l 1).ok := by
  apply Job.checked _ 10 0x14a4294a0204a5290232942528c85284a520ca52842529061014a129425190a52906529065290a520ca5094a418020094a42946529420200a5214a128ca50946400460294a4014a528480094a429481194a1294802948329425284a429423100a5214a4094a4194a5188a5014812942520c0129485280a3114a128ca50946008c04294a0290a4194a02840529465214a220ca508025280a1014a5094a42906329420294a5084a521483194a1004a50802528ca5184a5014a0094a0194a028c85280a3290a520c05280a5004a5094602940500ca528025014a11902229425280a428ca5094852806111060
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlllrrrlrr : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).r 0).r 4).l 2).r 3).r 1).ok := by
  apply Job.checked _ 10 0x14a42948129423294a5090a52902510045294a4014a4188a5214a1280a520c01094a5280a2008a52900529061180a52888529480094a50806529445280a2088a5214a5080a500ca501464104a501485280a308c04294a5208a5214a4104a5290a2114a52904308045294a501483114a5290632940008805284a50142528005288a5204a5214a3080a501484188a50940528420094a5004a50146528c8529405194a020805280a329405190a528025214a41802229425284a4294232942311060
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlllrrrlr : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).r 0).r 4).l 2).r 3).ok :=
  Job.join _ 1 check_llllllrlrrrlrlrrllrlllrrrlrl check_llllllrlrrrlrlrrllrlllrrrlrr

theorem check_llllllrlrrrlrlrrllrlllrrrl : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).r 0).r 4).l 2).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrllrlllrrrll check_llllllrlrrrlrlrrllrlllrrrlr

theorem check_llllllrlrrrlrlrrllrlllrrrr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).r 0).r 4).r 2).ok := by
  apply Job.checked _ 3 0x5290a5204a528443
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlllrrr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).r 0).r 4).ok :=
  Job.join _ 2 check_llllllrlrrrlrlrrllrlllrrrl check_llllllrlrrrlrlrrllrlllrrrr

theorem check_llllllrlrrrlrlrrllrlllrr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).r 0).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrrllrlllrrl check_llllllrlrrrlrlrrllrlllrrr

theorem check_llllllrlrrrlrlrrllrlllr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).r 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrrllrlllrl check_llllllrlrrrlrlrrllrlllrr

theorem check_llllllrlrrrlrlrrllrlll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).l 3).ok :=
  Job.join _ 1 check_llllllrlrrrlrlrrllrllll check_llllllrlrrrlrlrrllrlllr

theorem check_llllllrlrrrlrlrrllrllrl : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).r 3).l 0).ok := by
  apply Job.checked _ 9 0x14a5204a508ca519485194a429483014a5188a520ca52146528c40088a529025290a5000a521445290a200445284a529005280a5214400886429465290a5208a529005104a501445290a2080a5114a028825280a2294652804100c45290a501445280a22940510025290a5204a5208a511481008a5194a1280a518ca5094a50040210c81
  decide +kernel

theorem check_llllllrlrrrlrlrrllrllrr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).r 3).r 0).ok := by
  apply Job.checked _ 14 0x14a5094a1014a12942528424188a5214a128c05280a429483014a528085284a52848300ca501425014a028020294a5090a5094a509060294050806129405014a008065290a5194a3080a5290a5080a5214a520083294a108065284a5014a4214a12942529083014a12942100c2329425214a4194a118022294a1294a408045280a429405204a5214a40804529425014a32942519022294a4294a1014a508082194a0284a029405004052942528425290a521480194a028403094a0280a50040529425290a4194a329484294a029060094a50840329425290a5014842942029405284a520005280a420ca5094a1080612942008864294a429425180a52948429425280a52106029425080652948329425080a008ca519485284a11844528ca5090a508ca5014a328c4528ca518020014a5188a5004a5214a4194a4288a501441100a5194a028c85294852908528405280a5214a4000a501484194a128403294a520ca5094201940129425084a5014a42882010c81
  decide +kernel

theorem check_llllllrlrrrlrlrrllrllr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).r 3).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrrllrllrl check_llllllrlrrrlrlrrllrllrr

theorem check_llllllrlrrrlrlrrllrll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).l 4).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrllrlll check_llllllrlrrrlrlrrllrllr

theorem check_llllllrlrrrlrlrrllrlrlllll : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).l 4).ok := by
  apply Job.checked _ 11 0x14a1280a1284a02944129445290a2080a529462284a5090a501483114a128c65290a328c8528ca429483014a328ca5010a520c23
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrllllrll : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).r 4).l 3).l 0).ok := by
  apply Job.checked _ 8 0x5294a3290a410ca12942029425290a3284a519043
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrllllrlrl : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).r 4).l 3).r 0).l 1).ok := by
  apply Job.checked _ 6 0x14a5094a429063284a51948528c6528c83
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrllllrlrrl : ((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).r 4).l 3).r 0).r 1).l 3).ok := by
  apply Job.checked _ 10 0x5290a5284a4290a519481114a3290a4194a519482194a51948229483088a528ca1290a518c44
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrllllrlrrr : ((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).r 4).l 3).r 0).r 1).r 3).ok := by
  apply Job.checked _ 17 0x14a5010a5210a501485194a4214a1280a5280852948220ca5094a4014a42908329405094a5214a128c0229405190a521484180a5094a0294842940521065280a5210a521484194a1294a42942529060114a521462214a5100a420c01114a5214a420ca5094202940529444214a50148220ca52948521425014a50148229062180a5094a4294a4214a529062014a02908218425280a5280a129400280a5284a41148310ca529425014a50948229062184a5094050940509401014a329425194a5100a52900129423014a129425180a500c852942519462294251900529485180a5200a5214642940519483088a5294a111485290222942520c44194a5284a42942329461114a12846529422284a508c82294a428c43294a1290a508c4529064208a521485294a4214a0290852908329420294a0290a42940520c4529083294a428ca5110a521060294a5214622948429484184412940528025094a5284a4290a529043114a420865294a328ca5090a521043014a1280a128020
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrllllrlrr : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).r 4).l 3).r 0).r 1).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrllrlrllllrlrrl check_llllllrlrrrlrlrrllrlrllllrlrrr

theorem check_llllllrlrrrlrlrrllrlrllllrlr : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).r 4).l 3).r 0).ok :=
  Job.join _ 1 check_llllllrlrrrlrlrrllrlrllllrlrl check_llllllrlrrrlrlrrllrlrllllrlrr

theorem check_llllllrlrrrlrlrrllrlrllllrl : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).r 4).l 3).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrrllrlrllllrll check_llllllrlrrrlrlrrllrlrllllrlr

theorem check_llllllrlrrrlrlrrllrlrllllrr : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).r 4).r 3).ok := by
  apply Job.checked _ 7 0x14a1280a1284a0294012940528820
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrllllr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).r 4).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrllrlrllllrl check_llllllrlrrrlrlrrllrlrllllrr

theorem check_llllllrlrrrlrlrrllrlrllll : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).l 1).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrrllrlrlllll check_llllllrlrrrlrlrrllrlrllllr

theorem check_llllllrlrrrlrlrrllrlrlllrl : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).l 4).ok := by
  apply Job.checked _ 15 0x529405094a42948521405294012942029420094a1294a0094a100462294a1094a0280a51946109065294a4094a120c022940529425014a009405284a0094a50146528405280a429403088a5284a311065284a02942520ca50948320865294a520ca5294212906118801294a4194a128020294a429405284a029485214832948521483194a509405014a4290a418c22194a1280a500405294a501405290a429062194a1280a5004a008ca508025280a1004a5294a50842529062294251940528485280a4184452946528c22194a5094852846229423214a42942518405284a509485284a4094a5088a509065284a429423188a528ca518443294a1290a508c4528464294a128c4528485284a418023
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrlll : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).l 0).ok := by
  apply Job.checked _ 9 0x14a1294a3094a3280a528c4128025280a1280a5284a029043094a428ca521461188a52942129425204a528443114a128c64
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrllrl : ((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).l 4).ok := by
  apply Job.checked _ 14 0x52946129425284a5080a5014802940520ca5014052846528465280a028c81114a52844528462194a5290a50844528462294a110c8529425214822942520ca509483014a1294a0280a4114a129065284a4194a509485208a5094832942520c22294a5088a508c43294a428ca521461114a50886429425014a1094a129065284a41802229425284a42948329425214a418443
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrllrrl : (((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).l 3).ok := by
  apply Job.checked _ 9 0x14a5204a5284a429425204a509403114a128c65294251940229423214a029425214a1194a1290a508c222942519403294a128ca0114a119022
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrllrrrlll : ((((((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).r 3).l 2).l 1).l 0).ok := by
  apply Job.checked _ 9 0x14a1280a529425214a4188a5090432942528025014a12802528001294a5214a4088a508c452942518883
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrllrrrllr : ((((((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).r 3).l 2).l 1).r 0).ok := by
  apply Job.checked _ 13 0x5284a429403294a428c41294a1014a1194a42942528860294a2214a129483004a529005280a308c05290a5288812942329485280a3114a028ca501460094a42948118085280a5284a410ca5080a50940528025004a5280a42948029405194a02044529405280a308883014a42948129423294a1014a52002529420190a5094a52840229404194a0284a02942500425294a4008a5094a128c01294a0094a028c24180a509405280a0094a501465280a3014a50148229483088a5284a42942311060088a509465284a5194a518820294a128ca3100a5094a1014a1014a1190a528405280a329405184052942519462014a1294202942029423204432946528c25290a52880129423294a2014a02902528460294a129420114a129420190a50948529483094a12840529425208602942528ca52900129405214a308045294252948100865294a4094a429481008a5094a100c85284a029405004a52844520c01114a129405014a128c2529422214a42948118864
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrllrrrll : (((((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).r 3).l 2).l 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrrllrlrlllrrllrrrlll check_llllllrlrrrlrlrrllrlrlllrrllrrrllr

theorem check_llllllrlrrrlrlrrllrlrlllrrllrrrlrl : ((((((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).r 3).l 2).r 1).l 0).ok := by
  apply Job.checked _ 11 0x14a129425280a5184a52906129425080a50948529063294a308045284a029401280a528ca42946520443088a5284a429403294252146110ca5284a4294832948329425194a1214a4184452942518864
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrllrrrlrr : ((((((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).r 3).l 2).r 1).r 0).ok := by
  apply Job.checked _ 12 0x14a5204a5094852806129425194a42942029485284a4004a5114a408c05294812942329485288a4094a118085280a329405180a5094a028ca501460104a5280a52140110ca5014a500825280a508405280a500464014a12942329485284a3014a42948528860094a4294a200460294a1014a1194a028ca521461294a208c0429425194a128c05280a329461094a329420294a0184052948529005290a520022194a028ca501461294a1114a3080a5280a5004432002229425194a50946029405190a5014a0094a0214a02906029425284a3014a50146518805294202942029423204432942528c25284a528820294a010ca5094a1014a0190a5014a22802529401194a528025188802944528025290a520405284a508065284a5080a500c8529405280a3088a528443294a128ca311001114a129425284052840529422214a42948118864
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrllrrrlr : (((((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).r 3).l 2).r 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrrllrlrlllrrllrrrlrl check_llllllrlrrrlrlrrllrlrlllrrllrrrlrr

theorem check_llllllrlrrrlrlrrllrlrlllrrllrrrl : ((((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).r 3).l 2).ok :=
  Job.join _ 1 check_llllllrlrrrlrlrrllrlrlllrrllrrrll check_llllllrlrrrlrlrrllrlrlllrrllrrrlr

theorem check_llllllrlrrrlrlrrllrlrlllrrllrrrr : ((((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).r 3).r 2).ok := by
  apply Job.checked _ 3 0x5290a528c81
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrllrrr : (((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).r 3).ok :=
  Job.join _ 2 check_llllllrlrrrlrlrrllrlrlllrrllrrrl check_llllllrlrrrlrlrrllrlrlllrrllrrrr

theorem check_llllllrlrrrlrlrrllrlrlllrrllrr : ((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).r 4).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrllrlrlllrrllrrl check_llllllrlrrrlrlrrllrlrlllrrllrrr

theorem check_llllllrlrrrlrlrrllrlrlllrrllr : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).r 0).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrrllrlrlllrrllrl check_llllllrlrrrlrlrrllrlrlllrrllrr

theorem check_llllllrlrrrlrlrrllrlrlllrrll : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).l 3).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrrllrlrlllrrlll check_llllllrlrrrlrlrrllrlrlllrrllr

theorem check_llllllrlrrrlrlrrllrlrlllrrlr : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).r 3).ok := by
  apply Job.checked _ 18 0x52948529425014a5214a501085280a42948420865294a12940029485284a4014a420c62014a029485290a528404294a4014a421043294a5014a0290a509065284a100860094a509405280a4194a521483008a50140529485214a4290021848329425094a1014a1094a100045294a50142528005284a4294a0214a4214a42086329425014a0080a5284a5214a4214a420ca5094a0080652840110ca5014a00802329425014a0080a5284a1294202942129425080a5014202942029425014a009401194a1004a501420
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrl : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).l 1).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrllrlrlllrrll check_llllllrlrrrlrlrrllrlrlllrrlr

theorem check_llllllrlrrrlrlrrllrlrlllrrrl : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).r 1).l 3).ok := by
  apply Job.checked _ 18 0x52948129425280a3294602948529402094a520465284a520c0129485194a4014a5004a500ca509460090a5284a408045284a529400114a029005284a529420014a22940000825288a5204a520ca5280a520045288a52844029483080a5094a229441294a00944529061294a1094a5008a508c201002229425290a528020294a4080a529441014a028c8528ca0294051840110ca5094a528005008a529440114a12800129445288a3094a428ca521461014a128ca528c20294a028c4400445284a50146528405290a32940518022190a5284a329425014a3294251842529481184a5214a519481094a5084641002529425194a0280a501405184a0088a5280a3280a50948528061114a128c65294251940229423204622942529465284a3094a028ca029405014a4184a0088a5094a028ca5010a52902029405214a029005280a4184a528420114a521465284a30886529405194a4280a3094a1008a509463204a5094a128c25280a1290a520c23110a5290a3294a4094a1214a118440
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrrr : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).r 1).r 3).ok := by
  apply Job.checked _ 18 0x14a0284a5290a5014a4214a5188a50802529482294a408065280a501481294a008c85294832948329405014a429061008a5280a521483194a1014a0280a5004a0094a429425284a509440114a02948529001214a429401294a409082194a1294a0290a50948529001294a40904300443294a50140529065280a52842520c23100a5014a429425014a0094a429445288a510025294a1008a5214a42946110405294a50000229445294a400801214a229420294a528400104a5014a028c2420865294a509405014a129062294a4194a509483094a501483004a5290a509461294a40904410c05284a50148528ca329405110a5214852904429425294a1008a509484180a50940528025290a5210a511484194a0294052804529402214a2290a51108300445290a5114a028825280a4194a1284a5080a509483014a129405200a52844320883294a529485114a2208a521484194a1280a500402294a5094a5208a5080a5210a521063294201046008865294a529065014a52148308ca5014052802500443004a529461194a128020
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrlllrrr : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).r 1).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrllrlrlllrrrl check_llllllrlrrrlrlrrllrlrlllrrrr

theorem check_llllllrlrrrlrlrrllrlrlllrr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).r 4).ok :=
  Job.join _ 1 check_llllllrlrrrlrlrrllrlrlllrrl check_llllllrlrrrlrlrrllrlrlllrrr

theorem check_llllllrlrrrlrlrrllrlrlllr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).r 1).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrrllrlrlllrl check_llllllrlrrrlrlrrllrlrlllrr

theorem check_llllllrlrrrlrlrrllrlrlll : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).l 2).ok :=
  Job.join _ 1 check_llllllrlrrrlrlrrllrlrllll check_llllllrlrrrlrlrrllrlrlllr

theorem check_llllllrlrrrlrlrrllrlrllr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).r 2).ok := by
  apply Job.checked _ 3 0x528ca509464
  decide +kernel

theorem check_llllllrlrrrlrlrrllrlrll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).l 0).ok :=
  Job.join _ 2 check_llllllrlrrrlrlrrllrlrlll check_llllllrlrrrlrlrrllrlrllr

theorem check_llllllrlrrrlrlrrllrlrlrllll : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).r 0).l 1).l 2).l 4).l 3).ok := by
  apply Job.checked _ 14 0x14a129485094a1180a5194a4284a520ca528403010a5290a3114a129425194a128c2029425094a5080a508ca509461010a5280a1294242942520c4528ca3094a3290a1194a428ca5004a508c80114a5200a520ca528ca128c40194a3294a1014a1014a3094a32846528ca128c82294a428c43214a5200a520ca52146528c202948518ca5290a3114a019020
  decide +kernel

end StatePeaks.Proof.CorrectionProof.LowTree
