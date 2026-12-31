module

public import PeakReview.CorrectionProof.Cover

/-!
Low enclosure, leaves 23304 through 27973 of 138559.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.CorrectionProof.LowTree

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrlrrrlrllrlrl : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).l 3).r 1).l 0).ok := by
  apply Job.checked _ 16 0x529481294a4014a508025290a529001180a5280252942129425284a308004288a5094a0114a429405204a22948529040094a2280a50148528801194a0114a1288a509465104a2294a0094a228c2510080294a1014a1194a4294852902029425294012942529020004a528405280a42948308c05294812948529481014a129425294210002029485290a518403214a0114a12940229405014652804129482294a109445288a510400288a5014652942028c25284a2288a50146518405284a32942029403214a1280a22940521465284a2004a5014a0094a0190052804129485194a028c05280a328ca50946008ca509485280a4014a029065290a3294051946129405214a018025284a3294241900129402294a1014a028c0528065280a028c85294a4080a5094602940500ca5014a001464094a010ca5094a12942028c05280a329405184a500c05280a32942028c852940129425194a1200a50146329405194a028c252846029425194a1014a01902528045280a32948518464
  decide +kernel

theorem check_llllllrlrrrlrllrlrr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).l 3).r 1).r 0).ok := by
  apply Job.checked _ 8 0x5284a3294a1014a5200a520c25284a50906029425194a5004a5094a500420294252940120c0429482
  decide +kernel

theorem check_llllllrlrrrlrllrlr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).l 3).r 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrlrl check_llllllrlrrrlrllrlrr

theorem check_llllllrlrrrlrllrrlllll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).l 3).l 0).ok := by
  apply Job.checked _ 14 0x14a0284a029405214a0194a5004a3014a028c8329405280a4290a501483194a5094a029063004a2294a520c6528425280a1000a5280a12942520c65284a029401014a5094a0290a418ca508025114a0284012940501485280a429483094a129065284a429425200a501483014a1290a501465204a501485284a4080a5014852846329425214a1194a429461014a12906008ca50942528405284a4194a12940520c05280a509483014a12942520ca5284a4180a501420094a028ca5010a501485194a329001190a229425094050142528805280a5014a208825280a3290a51948129465214a3080a50148528463294a4194a1094a029061294a419405280a4194a518ca500820194a518ca0284a5280412944529442080a501465194a329025284a32942400c8528041
  decide +kernel

theorem check_llllllrlrrrlrllrrllllrl : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).l 3).r 0).l 2).ok := by
  apply Job.checked _ 1 0x14a1
  decide +kernel

theorem check_llllllrlrrrlrllrrllllrrl : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).l 3).r 0).r 2).l 1).ok := by
  apply Job.checked _ 13 0x5280a5204a5094a4094a1294802948529021000a5094a129481014a029401284a5014a500025280a520483014a0104a2294252900529065284a520ca529061014a501485214a1014a0290a418c05284a129405284a3014a0290852940520c03094a5094a3014a3214a520c2329425080252844029425284052940129425280a308005284a52840528460294a1014a019025114a0290a5184a50148528c202942528403294252840528064288a50148529065280a1194a1290a520ca520c0100ca5014a4094a1294812942529025284a418005294202948529400084a529065094a12906009445284a501483280a50942129405194a0094a020ca2294a029065284a101441014a12948029405204a50948329405214a0194a028ca308064
  decide +kernel

theorem check_llllllrlrrrlrllrrllllrrr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).l 3).r 0).r 2).r 1).ok := by
  apply Job.checked _ 13 0x14a4294a4080a529025290a5194a42040129485284a529060014a4290a52140528420094a1294a4014a508020294a4014a5014800906528045290a5194a4080a509405280a5014a1080a501464180a5214a429420014a1014a4294a4004a509485280a1014a0290a41806528041080a528405284a528020294a101465280a42940308005284a5014a4080a52802528ca501461014a029401194a0294012940320023294a1008a528405290a52840129405214a520c25284a418005284a5094a5084002948528c052948029420094a02940518465280a32948529001294a008c8029402094a5000a501485180a5014a500405280a42940300464
  decide +kernel

theorem check_llllllrlrrrlrllrrllllrr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).l 3).r 0).r 2).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrllllrrl check_llllllrlrrrlrllrrllllrrr

theorem check_llllllrlrrrlrllrrllllr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).l 3).r 0).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrllllrl check_llllllrlrrrlrllrrllllrr

theorem check_llllllrlrrrlrllrrllll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).l 3).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrlllll check_llllllrlrrrlrllrrllllr

theorem check_llllllrlrrrlrllrrlllrl : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).r 3).l 0).ok := by
  apply Job.checked _ 13 0x5280a32942429405194a0290a3084a5214a408ca501485280a4094a1190a50146528085284a32942518025290a520465290a52902129423200a509405284a2294a520820088a5008a50148528025280652906529421280a3294a0094a5290420940129423094a129485290202948529025290a520401114a128ca50948029483294252904229465014a1294a0084a520841014a128ca5214a1008a52842529401294a52084128025284a508041294a520045284a5214a1008232948501465284a520845280a5094a5004252904208085290a520041
  decide +kernel

theorem check_llllllrlrrrlrllrrlllrr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).r 3).r 0).ok := by
  apply Job.checked _ 14 0x5290a5194a4094a5214a408c03288a528405280a4214a4114a0284a5094a300060294a528003194a5214a02940100c25284a5094a508400294a408c05294a008ca528425284a50842029405214a118085294a1000412944529401294a118065284a129421014a1294a0084a528025180a5214a4294810082528445290a5004a501425180a520ca5214a4114a5108a301465280a3294a1014a52140129482008a5280a008c21294a4014a520022014a2294a0094a508c0329425094a1080a5094a5004252940128c0528ca5214a3080412942229485280a0094a4114a429485214a5208022940529420294a42802529040104a529002094a2294a501401094a410460204a529022
  decide +kernel

theorem check_llllllrlrrrlrllrrlllr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).r 3).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrlllrl check_llllllrlrrrlrllrrlllrr

theorem check_llllllrlrrrlrllrrlll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).l 4).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrllll check_llllllrlrrrlrllrrlllr

theorem check_llllllrlrrrlrllrrllrllll : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).l 2).ok := by
  apply Job.checked _ 1 0x14a0
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlllrl : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).l 4).ok := by
  apply Job.checked _ 15 0x5284a1280a0284a501485280252948129481014a129420194a4284a5080a500c85284a028ca501464214a4114a501483284a50142520ca5290a418025284a5000a12940521483294a0284a4180a50940509401014a0290a500ca5014612940501465280a4080a5214a4094a42840419443294a50148520ca029405214a02900528083294a3294802940418465290a508041294a520ca1284a5000a501485280a4094a120ca5280a429401294241806529403114a1280a5100a5014a210420
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlllrrl : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).l 2).ok := by
  apply Job.checked _ 6 0x14a5200a529480180a5214a1014a4284a028801
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlllrrrl : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).l 0).ok := by
  apply Job.checked _ 13 0x14a0290a509425284050942528005280a329405204a50148528c20294252840329485094a2284052806429402294252840528065280a3210a501405284a429065294050948300465294a4194a101425280a429065280a02940521483014a5290632802300ca5014a1280a128061
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlllrrrrl : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).r 0).l 1).ok := by
  apply Job.checked _ 11 0x5280a3294a501485280831940528425280a429405204a50148329405214a3094a02906029485194a128c04194a509425280a0290652940520c23014a521485014a029065284a12940520c2529483280a100c23
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlllrrrrrll : ((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).r 0).r 1).l 3).l 0).ok := by
  apply Job.checked _ 14 0x14a029401284a5014a42802529401194a02940129403214a028ca5014642144529483284a509483294a129060094a0290a5014812948509083288a5280a0294052148329405280a429061294a42906501401288602942501425004a52902529065280a3094a428ca501481014a4284a508065284a5204a5214a4080a5094a100c85114a0290a520ca5014812942520ca519485094a029060094a1290a5094802940520ca50946528065290a300483
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlllrrrrrlrl : (((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).r 0).r 1).l 3).r 0).l 3).ok := by
  apply Job.checked _ 10 0x14a12942129425194a028c2029405214a0194a028ca5180202948529025290a52040329405214a520025280a429481014a129420190a50146529480094a028ca518405284a508065290a5204a5214202942500c812942229405194a4094a4194a428ca521461014a0290a5014802940520c24
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlllrrrrrlrr : (((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).r 0).r 1).l 3).r 0).r 3).ok := by
  apply Job.checked _ 14 0x5280a429405214a520c002948529005284a5214a42948000c01294852908529485290a520403014a129405214a52148300c2129425284a5014a408005284a5080a5094a129005280a418025284a5094a128c0029425194a428c0120ca5088a5284a5200a521065284a029401014a5094a0290a5010632940508025290a5200a5214a4004a5014a008ca5014a0094a0190a52802528065280a32106529045284a1280a0284a029485094a428405284a0194a12942029403214a028ca50146421443080a5214a129480094a1280a5084a509483014a4280a50148329425280a41842529045284a509483294a129060294a41942500405294802948329405184a501465280a4080a5214a4094a4294810106429482294a12948520c65014a128425280a5184a5094852846029405214a0190a50146521065294a419425014a0290a50106528ca420c0529405214a1014a5000a4194a4290852948520ca000c2529041
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlllrrrrrlr : ((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).r 0).r 1).l 3).r 0).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrllrlllrrrrrlrl check_llllllrlrrrlrllrrllrlllrrrrrlrr

theorem check_llllllrlrrrlrllrrllrlllrrrrrl : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).r 0).r 1).l 3).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrllrlllrrrrrll check_llllllrlrrrlrllrrllrlllrrrrrlr

theorem check_llllllrlrrrlrllrrllrlllrrrrrr : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).r 0).r 1).r 3).ok := by
  apply Job.checked _ 5 0x5284a0284a129480
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlllrrrrr : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).r 0).r 1).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrllrlllrrrrrl check_llllllrlrrrlrllrrllrlllrrrrrr

theorem check_llllllrlrrrlrllrrllrlllrrrr : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).r 0).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrllrlllrrrrl check_llllllrlrrrlrllrrllrlllrrrrr

theorem check_llllllrlrrrlrllrrllrlllrrr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).r 2).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrllrlllrrrl check_llllllrlrrrlrllrrllrlllrrrr

theorem check_llllllrlrrrlrllrrllrlllrr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).r 4).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrllrlllrrl check_llllllrlrrrlrllrrllrlllrrr

theorem check_llllllrlrrrlrllrrllrlllr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).r 2).ok :=
  Job.join _ 4 check_llllllrlrrrlrllrrllrlllrl check_llllllrlrrrlrllrrllrlllrr

theorem check_llllllrlrrrlrllrrllrlll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).l 1).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrllrllll check_llllllrlrrrlrllrrllrlllr

theorem check_llllllrlrrrlrllrrllrllrl : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).l 2).ok := by
  apply Job.checked _ 1 0x14a4
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrll : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).l 0).ok := by
  apply Job.checked _ 15 0x14a02948129405094a0290a500ca5090a521065294a4094a4194a4214a420c05280a50148528065280a4214a420ca5284a50148520c60094a429045284a129420280a509401014a0290a5014812940520ca501465194a0290a500c2029485194a428c05280a42940329403080a509465284a3014a028ca509004194a501425280a42906329425094a1000a5284a528025214a020c65284012942529005280a429460094a029401194a02940129403214a4114a028ca5014651848329405094a128ca50946029425194a128c0029405280252806429425194a028c84180252904329405094a1290a5080a5014832940529481180a509405280a4194a02840129405214a1014a0290a50148008ca501465290a3014a12948329460094a029401190a520864
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrlrll : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).l 3).l 2).ok := by
  apply Job.checked _ 1 0x14a4
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrlrlrl : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).l 3).r 2).l 4).ok := by
  apply Job.checked _ 10 0x14a029485004a508ca5014a0094a0190a5014a0094a0194a128c802940229405214a029025284a4194a0290a5014812940520c05280a328ca5014852806129465194a028c20004a509465280a4014a0290a500ca50946008ca501485280652940128c05280a329485184a50148528060094a4280a5214a400464
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrlrlrrl : ((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).l 3).r 2).r 4).l 4).ok := by
  apply Job.checked _ 12 0x5290a5214a1000a529005284a528020004a5214a4014a02948008ca5008a5094a029421014a128ca501465184042942529065280a3014a0290a500ca529060094a4280a5214a400465290a5200a529025290012940528023200a5008a528405280a32940518405280a5014a4080a50948528405280a418025294802946029405194a029001194a5080a50146029405280a3014a129483004a521405290a52002321445284a50148329405080a5280a4194a1014a0004a5214a4014a5204a520025280a5004832880129425214a029005280a4194a028ca50140518405280a42940329485194a428c0129425214a129005280a418023
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrlrlrrrl : (((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).l 3).r 2).r 4).r 4).l 0).ok := by
  apply Job.checked _ 13 0x5280a4294852900129425290652940520c20294a0290a4194a50148329400080a5094a0290652940520c252948520ca5290a418405284a12942029420004a528025284a3014a0290a500c05280a329405184a509465284a300025280a429405200a501465280a400483288a52940029065280a1014a5290632942029400094a0294012940329405190a5094a419065114a0284a501465280a329460094a028c83014a129401280a5094012940528025280652940129403214a028ca5090832948229405284a50148329405080a5014852808318025104a50148528ca4094a129065280a429405204a509483014a0290a52902029405194a029001294052802329485014a429480094a50046428823
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrlrlrrrr : (((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).l 3).r 2).r 4).r 4).r 0).ok := by
  apply Job.checked _ 13 0x14a5180a5214a429483004a5094a1014a329461014a5004a5014a4080a5094a500403080a5014a429420014a5200a5094a12942000025290a52900029405290a300464294a4008a528005280a501480094a029401194a029405184a528023214a010ca5094a5204a508c05284a520ca5094a3094a32940518400094a1294a0080a5014a1014a520c202942528c052940528403014a3294a0180a5290a500460084a528025280a501461014a5000a50146129485194a428c2008c0529420114a5080a5214a42948520401294a4014a4294a408023294052902529400294a018405290a029405004a5014a0094a500483094a0290a520ca5014652940120460294a100885284a5014a1080a501465280a51842029485014a42948008ca5214a4014a329480094a0294011906129422
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrlrlrrr : ((((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).l 3).r 2).r 4).r 4).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrllrllrrlrlrrrl check_llllllrlrrrlrllrrllrllrrlrlrrrr

theorem check_llllllrlrrrlrllrrllrllrrlrlrr : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).l 3).r 2).r 4).ok :=
  Job.join _ 4 check_llllllrlrrrlrllrrllrllrrlrlrrl check_llllllrlrrrlrllrrllrllrrlrlrrr

theorem check_llllllrlrrrlrllrrllrllrrlrlr : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).l 3).r 2).ok :=
  Job.join _ 4 check_llllllrlrrrlrllrrllrllrrlrlrl check_llllllrlrrrlrllrrllrllrrlrlrr

theorem check_llllllrlrrrlrllrrllrllrrlrl : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).l 3).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrllrllrrlrll check_llllllrlrrrlrllrrllrllrrlrlr

theorem check_llllllrlrrrlrllrrllrllrrlrr : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).r 3).ok := by
  apply Job.checked _ 12 0x14a4294a4294042948529483004a5214a129004194a1284a5080a5084a50800529425290a5200a52106329425094a1014a1080a5014a00802329485284a029401180a229485294a42948418ca50942029405080a5080a5094052802500465284a50900529041
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrlr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).r 0).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrllrllrrlrl check_llllllrlrrrlrllrrllrllrrlrr

theorem check_llllllrlrrrlrllrrllrllrrl : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).l 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrllrllrrll check_llllllrlrrrlrllrrllrllrrlr

theorem check_llllllrlrrrlrllrrllrllrrrl : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).r 1).l 0).ok := by
  apply Job.checked _ 15 0x5284a0284a5080a528060294a1194a3004a528025114a3294a4104a2094a0288a52802510405114a5214a0008a5290a529060104a2014a4290a528041288a511420294a12906528405280012942501445284a32940518025290a5100a5214a400483288a5014a5014a200865114a5094a418ca50940008025284a528c21294a0014a0294a4004022940229485194a028ca3094a428ca521461014a0290a5214a4004a50148300465288a5104a528025114a028801288a5214a029485280011144029405114a328025280a4194a520ca5000a50148309445284a509483294a029060004a50148529065284a3014a0290a500ca5014852906008c85288a501461288a5014852806029405214a1194a1194a128ca5180012948529005284a52002329405214a1014a0290a501480094a0294011908529043
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrrrl : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).r 1).r 0).l 2).ok := by
  apply Job.checked _ 2 0x5290a4
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrrrrll : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).r 1).r 0).r 2).l 3).l 4).ok := by
  apply Job.checked _ 8 0x14a5004a5094a50040029485194a028ca3080a528025284a4014a029065284a429405200a501483004a50148528405280a32940408ca501465280a4014a5004a32940518025280a500464
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrrrrlr : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).r 1).r 0).r 2).l 3).r 4).ok := by
  apply Job.checked _ 14 0x5280a5204a5014a1094a1294a0084002948529480094a42946029465290a300405290a5084a529005284a5214600808529041294a0094a1294a008005284a52842029405280a4094a02906008ca528425280a528021014a2294a009441014a5004a5014a1080a5114a128820214a0114a42942029425284a508001294a4014a02942008ca529025114a4294a0184a52882510025284a229405214a418460294022948529005284a2014a1294a0080a5214a428c2510025290a5200a50148528401194a011025284a5008a229485194a428c0129485014a429480094a500465280a5004a500c81180a5284022942528405294012940528420014a129405184a50946429445288a51042510005114a1294052842029425280a3014a1294802940518c20294a4014a029005280a32940520025280a500465290a02948529001294a008c8028825284a50946029405214a0180a5014a4094a128c05280a42940300464
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrrrrl : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).r 1).r 0).r 2).l 3).ok :=
  Job.join _ 4 check_llllllrlrrrlrllrrllrllrrrrrll check_llllllrlrrrlrllrrllrllrrrrrlr

theorem check_llllllrlrrrlrllrrllrllrrrrrr : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).r 1).r 0).r 2).r 3).ok := by
  apply Job.checked _ 12 0x5280a1294a0014a4214a42942429425280a418005290a5214a1200a5094a0290a5214a408060094a1294a0080a5014a1094a129461000a5094a1014a42940518404214a410ca5280a5014a0214a128885114a429083294a12948529045114a420c6029482294a1280a5094a4014a029085280a420c65284a1294200046029405290a5204a5094a029060294a42940429485294830046029425290a5214a408065294a4194a520c25294832942100c01288a5214a429481014a50148528083014a1280a5214a029005280a420c2511065294a5214a1214a420c65280a1014a1014a0280a5004a008c01
  decide +kernel

theorem check_llllllrlrrrlrllrrllrllrrrrr : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).r 1).r 0).r 2).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrllrllrrrrrl check_llllllrlrrrlrllrrllrllrrrrrr

theorem check_llllllrlrrrlrllrrllrllrrrr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).r 1).r 0).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrllrllrrrrl check_llllllrlrrrlrllrrllrllrrrrr

theorem check_llllllrlrrrlrllrrllrllrrr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).r 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrllrllrrrl check_llllllrlrrrlrllrrllrllrrrr

theorem check_llllllrlrrrlrllrrllrllrr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).r 2).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrllrllrrl check_llllllrlrrrlrllrrllrllrrr

theorem check_llllllrlrrrlrllrrllrllr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).r 1).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrllrllrl check_llllllrlrrrlrllrrllrllrr

theorem check_llllllrlrrrlrllrrllrll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).l 3).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrllrlll check_llllllrlrrrlrllrrllrllr

theorem check_llllllrlrrrlrllrrllrlrl : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).r 3).l 1).ok := by
  apply Job.checked _ 13 0x14a5080a5094612940528c252940128c202942528405280a4194a028c65280a32940429403080a5214a1014a028c25290a1194a02940429405184a521423010a5094a1014a0194a1280a320ca5094a429481008a51948528ca4094a1290a520405280a429403194a4114a1280a5014632942529064014a028ca501065290a02948329485190a50148029405214a018ca51082029405280a0094a4194a42942128c85280a520ca521464014a1280a520ca5194a2114012948520025280a4294012940520c65290a4284a5200a5014852802528063014a42948129485290202942529401094a410041294052902528465290a5204a508c05284a5080a500c85280a329404194a12948529020114a0290a5200a501483294422940520ca51948529065280a3014a210405290a5014012948329485200a509405294a410825004a52142518ca5214a4094a429481008a509405280a3194a1294a0084a520840090a528402
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlrr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).r 3).r 1).ok := by
  apply Job.checked _ 14 0x14a429461294a4014a429460080a5214a52000528ca501460090a5208a5094a028c05280a320ca5214a428c05280a5014802940520c25284a3190a5088a529005290a529020094a129425180a5094a500405294811840528045294212940529401080a501465194a128ca5094600808529480114a0290a500ca521465290a300465290a5200a500ca5014a4014a0184a5014a0094a0190a52900229425194a120c8129425284a3094a5004a52802518405288a5104a5114a0288252906129422014a5000a329405194612944519445280a328c20214a029401294032940519065290a3294052146129485194a028ca3080a501463214a4114a5004a32942519460294051946528ca3294651802129425194a1014a4194a0280a329405194a1004202940519465284a32942518025280a328ca5214a409461010a5014a0094a0194a5004a320ca5214a4014a0194a42948029403094a02940129403214a028ca501064294a510422080a529002
  decide +kernel

theorem check_llllllrlrrrlrllrrllrlr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).r 3).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrllrlrl check_llllllrlrrrlrllrrllrlrr

theorem check_llllllrlrrrlrllrrllrl : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).l 0).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrrllrll check_llllllrlrrrlrllrrllrlr

theorem check_llllllrlrrrlrllrrllrrl : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).l 2).ok := by
  apply Job.checked _ 2 0x529481
  decide +kernel

end StatePeaks.Proof.CorrectionProof.LowTree
