module

public import PeakReview.CorrectionProof.Cover

/-!
Low enclosure, leaves 84795 through 89378 of 138559.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.CorrectionProof.LowTree

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllrllrrlrlllllrrrlllr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).r 4).l 2).l 3).l 0).r 1).ok := by
  apply Job.checked _ 12 0x14a5000a5094a0094a0080a5094a1094a1294a11900029405094a12940508005194a12942129443014a029420294a4190a5008a329420294a1214a5090a508005194a100485290a508ca5214a119065294a0210a329425014a1080a5214a4000a529424214a0294a128021014a42948529021004a5214a1194a5010a508c83094a5008a5114a4004a5094a1210a5014a0214a5008a520025290a5014a4004812942529420114a429425284a52842000825280a4294a1014a020465280a429405194a0204a52902320c02
  decide +kernel

theorem check_llllrllrrlrlllllrrrllr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).r 4).l 2).l 3).r 0).ok := by
  apply Job.checked _ 12 0x5284a12940509425280a1294252802028400294a0014a5200a5004a5004a5214a0294a020005294a10002528065290a1294a02146529420080252940029405094a0284a100020110a528085294832942528420014a5200a52808529423294a108000094a0294a0014a5284042940100023
  decide +kernel

theorem check_llllrllrrlrlllllrrrlr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).r 4).l 2).r 3).ok := by
  apply Job.checked _ 10 0x14a1284a5210a521425284a5094a00800529400094a1294202942528025284a5004a50142528420000a5014a128001214a12942128402
  decide +kernel

theorem check_llllrllrrlrlllllrrrr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).r 4).r 2).ok := by
  apply Job.checked _ 2 0x529400
  decide +kernel

theorem check_llllrllrrlrllllrlllll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).l 0).l 1).ok := by
  apply Job.checked _ 14 0x14a5284a5004a5214a4080a5214a4094a429481000a5094a428405284a509480204a5214a4094a429481014a4294802940520405290a029404080a5094a1094a429481014a4294802940520405280a5204a521424094a4284a5200a52140429485204042942528405284a50808229485214a021445290a2280a009425004a501485290252908528445284a10140509420294852900229425014a4194a128c85290a4014a4284a0094a128ca02948508485284a5080a5094a101045290a5084a5208a128025290a5208a0284a1014a42948011063
  decide +kernel

theorem check_llllrllrrlrllllrllllrl : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).l 0).r 1).l 2).ok := by
  apply Job.checked _ 3 0x14a4294802948529024
  decide +kernel

theorem check_llllrllrrlrllllrllllrrl : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).l 0).r 1).r 2).l 4).ok := by
  apply Job.checked _ 11 0x529425114a508405280a501481014a12942029405200a520885284a5080a5094a1000a501485280a4080a5008a5214a4290652840529044094a1290a50940129405080a5014a409003294a02948129405290202948529025284802948529005280a42940520425284a521001294a3194a3214a4014a12940429480090a5094a1014a029401208a50940528485284a4294422942008061
  decide +kernel

theorem check_llllrllrrlrllllrllllrrr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).l 0).r 1).r 2).r 4).ok := by
  apply Job.checked _ 12 0x14a5214a4214a029404094a128405294802948528c012946528405284a508020294a4014a429460094a3294202942528401010a529002194a129420114a5004a5080a5014a021401294a4014a429460094a4294602940528021014a029485290012948529005284a508020214a5200432940528402214a5014a4094a429481014a22944128805290a5204a5214a4080a5014a4094a120025280a5004a5214a4090a5094a4200a5014a4094a1214a429001214a110c03294a129420294252840429485280a4094a42942528401000a5008a529025290a520405294812948529020214a12948129425290202942529025290a520400014a0104a5214a4094a429481014a4294812948529020014a4294052840129405214a429480080a5094a1014a029025290a520400090a5094a1014a129420208a5280a4294252840129405214a4080a5094052842029405214a029025290a520405114a1004a5214a1094a1014a1014a129484288a52002418061
  decide +kernel

theorem check_llllrllrrlrllllrllllrr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).l 0).r 1).r 2).ok :=
  Job.join _ 4 check_llllrllrrlrllllrllllrrl check_llllrllrrlrllllrllllrrr

theorem check_llllrllrrlrllllrllllr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).l 0).r 1).ok :=
  Job.join _ 2 check_llllrllrrlrllllrllllrl check_llllrllrrlrllllrllllrr

theorem check_llllrllrrlrllllrllll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).l 0).ok :=
  Job.join _ 1 check_llllrllrrlrllllrlllll check_llllrllrrlrllllrllllr

theorem check_llllrllrrlrllllrlllrll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).r 0).l 4).l 1).ok := by
  apply Job.checked _ 15 0x5284a5200a528025290012946528c82294a128ca5208a5280852940410060294a12948529404008a500ca52802529401200a529005290a520082184a5280a5194012948529002294a3214a2294a0004012942229425014a5208a0094a229420294a500041094a429481100a5094a1094a429421014a1288a229485004052940229420288a1014a0294a4208a5014a5104a0080a5014052948429420094a5080452948229420294a4294801040129485290a52040219061294a0014a521022294a429483294a3094422940528425290a5204002948529005290a520045284a5000a5014a210401294a4008a5284a5200a5200a5290052940129482008a528025280052940029485280a000041294a40086129485290652940128845290a5084a5214a408005280a5080a5214a4008a509405294420802529480114a52142529401094a429480294a400445294a0094a4108a5014a42940500041014a5200430906029402
  decide +kernel

theorem check_llllrllrrlrllllrlllrlr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).r 0).l 4).r 1).ok := by
  apply Job.checked _ 12 0x14a129441288a528425100a5080a5114a22944109445284a50840528401294a1094a32940518405288a5114a1000a520ca5214a4114a429482294a000c01094a4294812948529065290a520c202942528405294012940528420010a5094a500005290a5208a5094a40002529481294a1014a4294a300420194a5204a5014a42906029405288a0094a4294812946520c0120405290a5204a5014a1014a5200a5290040804329402
  decide +kernel

theorem check_llllrllrrlrllllrlllrl : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).r 0).l 4).ok :=
  Job.join _ 1 check_llllrllrrlrllllrlllrll check_llllrllrrlrllllrlllrlr

theorem check_llllrllrrlrllllrlllrrl : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).r 0).r 4).l 2).ok := by
  apply Job.checked _ 2 0x14a029401
  decide +kernel

theorem check_llllrllrrlrllllrlllrrrl : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).r 0).r 4).r 2).l 1).ok := by
  apply Job.checked _ 12 0x5284a0294a221401294a4294252904429403184a5214a4094a4294a00042029425290a520405284a5214a408082294a4284a5214a10144529480080a529464014a0094a5088a5080a528005284a5104012948508804184a5014a4088a5290a5200a5214a4008a5014a1094a429401000a52900529480114a1294412942528400004a5290a12948529000294a0094a029404004a5014a4094a5004a2294852900100861294a4014a0088a5214a4014a429480114a0294212948529020014a5200a5214a4008a5094a500825284a508000094a5200452942529005280a5210052940129400094a5200a5004a52802529045290a529080080452804309060
  decide +kernel

theorem check_llllrllrrlrllllrlllrrrr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).r 0).r 4).r 2).r 1).ok := by
  apply Job.checked _ 9 0x14a1294452840129485284a5080202948529045280a5114a400405290a5204a5208a5114a1014a429482080212948529025284a5080a5094a108005290a5204a5094a1014a1294210008529481294a2094a1004a5094a1094a1294212942528420000a5214a4094a5104a508025284a5280212942528405280a520420010202948529400094a4294a0080a5214a42948400402
  decide +kernel

theorem check_llllrllrrlrllllrlllrrr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).r 0).r 4).r 2).ok :=
  Job.join _ 1 check_llllrllrrlrllllrlllrrrl check_llllrllrrlrllllrlllrrrr

theorem check_llllrllrrlrllllrlllrr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).r 0).r 4).ok :=
  Job.join _ 2 check_llllrllrrlrllllrlllrrl check_llllrllrrlrllllrlllrrr

theorem check_llllrllrrlrllllrlllr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).r 0).ok :=
  Job.join _ 4 check_llllrllrrlrllllrlllrl check_llllrllrrlrllllrlllrr

theorem check_llllrllrrlrllllrlll : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).l 2).ok :=
  Job.join _ 0 check_llllrllrrlrllllrllll check_llllrllrrlrllllrlllr

theorem check_llllrllrrlrllllrllrllll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).l 4).l 2).l 0).ok := by
  apply Job.checked _ 13 0x14a5214a5204a5090a029425014a4204a501485014a0290a3094a3194a128ca320c45290a5204a52146320ca5094a1200a5284a1294a428ca32946410ca5094a1284a429463184a528c65284a501024294a4094a028880184a52946528c8529005290a0094a4280a1014a0288a521441294851142020c61
  decide +kernel

theorem check_llllrllrrlrllllrllrlllrl : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).l 4).l 2).r 0).l 1).ok := by
  apply Job.checked _ 12 0x14a5210a1280a5280a129445194a0090a521465290a2014a0290a500885294802948501020114a129464294852902528465290a12942320063294a029420294a0014a518c852940008061294a5214a0114a0094a4094a0284a4014a3290a5200a128082294a028ca5004a521465180a519483114a3290a320c65294a318ca5210a5200202948521425014a5290a3194a4214a4294012942528025284a100042294252840528065280a320c6529485014a028c65284a5200a008c252940521425290a3194a518ca1014a42942008c04
  decide +kernel

theorem check_llllrllrrlrllllrllrlllrrl : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).l 4).l 2).r 0).r 1).l 0).ok := by
  apply Job.checked _ 11 0x5284a5284a50944029405280852804129485014a428025290a029485004202944529480194a0288a508025280a5204a5214a408404114a028ca501461294a001465280a328c20294a1294a408045280a3190632942529425194a129420094a129401014a0284a5084a501420208a501465194a320c642942529405014a129025284a5084852948029485284012940528025290a520420114a0288a5080a52142029485014a42802528401208a5194a5200a50146129405194a129420080a5014a520023114a1294202940520ca50146320c65284a501485280a4094a0290a509401094a0290a509401014a128ca32946418c81
  decide +kernel

theorem check_llllrllrrlrllllrllrlllrrr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).l 4).l 2).r 0).r 1).r 0).ok := by
  apply Job.checked _ 12 0x14a5094a1014a0290a508802294a5000a521441114a129421004a5214a1294a1080a5094a129420014a4288a5014a400c20114a129424294a1014a1194a128c80194a4294a1014a1194a129425100a5280652808528041014a029405184a52806529045284a22942510020208a5094a508085290a5204a508ca5290252846400c23294a42940528402114a5214a1108a5094a108025284a42942529421014a0290a229485114a4184052948029485104a5214a4114a5208a520c20294a0114a0194a0288a50146009022294a1014a0194a028c85284a5080a500ca50146408c64
  decide +kernel

theorem check_llllrllrrlrllllrllrlllrr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).l 4).l 2).r 0).r 1).ok :=
  Job.join _ 0 check_llllrllrrlrllllrllrlllrrl check_llllrllrrlrllllrllrlllrrr

theorem check_llllrllrrlrllllrllrlllr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).l 4).l 2).r 0).ok :=
  Job.join _ 1 check_llllrllrrlrllllrllrlllrl check_llllrllrrlrllllrllrlllrr

theorem check_llllrllrrlrllllrllrlll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).l 4).l 2).ok :=
  Job.join _ 0 check_llllrllrrlrllllrllrllll check_llllrllrrlrllllrllrlllr

theorem check_llllrllrrlrllllrllrllr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).l 4).r 2).ok := by
  apply Job.checked _ 9 0x5280a1294a0114a5080202942529421080a5094a528025290a528022008a5194a108064294a1014a0284a5094a420005290a521001
  decide +kernel

theorem check_llllrllrrlrllllrllrll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).l 4).ok :=
  Job.join _ 2 check_llllrllrrlrllllrllrlll check_llllrllrrlrllllrllrllr

theorem check_llllrllrrlrllllrllrlrlll : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).l 1).ok := by
  apply Job.checked _ 17 0x5294a429485014a428025280a500485280a501025290a12942429481014a428ca5290052802528465280a32940129423014a4294812948529020294252840320865290a5200a501480294812940521420094a1294852902528405280a418ca5214a10140128405290a5204a5090a52148129485214202942528405280a3214a029063294a328c6529463204a5214a3290a518c60208a528081294a02142029485284a129405080a509400284a0294851946329465214a41904528025280a101063
  decide +kernel

theorem check_llllrllrrlrllllrllrlrllrlll : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).r 1).l 1).l 3).l 0).ok := by
  apply Job.checked _ 6 0x52942129425290212942509485284a4084a52148529024
  decide +kernel

theorem check_llllrllrrlrllllrllrlrllrllrl : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).r 1).l 1).l 3).r 0).l 4).ok := by
  apply Job.checked _ 11 0x14a429425094a1094a0290a5084a5014832942528420294852902029465290852900528ca5210a5200252840129405014a1214a4194a0280a42948308ca5194a1094a1014a1014a1294012942028025290a12942319062
  decide +kernel

theorem check_llllrllrrlrllllrllrlrllrllrr : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).r 1).l 1).l 3).r 0).r 4).ok := by
  apply Job.checked _ 12 0x14a12942429425094a1094a12942029445288032940528025290a50806129445014a228025288a029401080a5114a2094a510065290a5204a529003094a4294812948529021010a5094a4214a4014a029484280202942528405284a508005284a5080a508085290a5204a509005290a5200a5214a4004a521405290a0090a5214a4094a120025290a4280a50840129485194a428c25290a32948518405284a508ca5094a118085284a521465290a3094a5204a521461014a0294012940518c82014a428ca529005184a5014652948128c2029485194a428c25290a3294851840429425214a02942129485080a5014a008ca521405290a0094a028c641002329425114a1014a129483094a4284a508405280a329405184a5194a408085290a02948500405280a520ca52146429425290802948529025290a1214a42900129485014a408025284a329425180a5094a1010a50946528485284a329424000a509485280a5004a5094a1000a50140329405014a1194a11904119062
  decide +kernel

theorem check_llllrllrrlrllllrllrlrllrllr : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).r 1).l 1).l 3).r 0).ok :=
  Job.join _ 4 check_llllrllrrlrllllrllrlrllrllrl check_llllrllrrlrllllrllrlrllrllrr

theorem check_llllrllrrlrllllrllrlrllrll : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).r 1).l 1).l 3).ok :=
  Job.join _ 0 check_llllrllrrlrllllrllrlrllrlll check_llllrllrrlrllllrllrlrllrllr

theorem check_llllrllrrlrllllrllrlrllrlr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).r 1).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrrlrllllrllrlrllrl : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).r 1).l 1).ok :=
  Job.join _ 3 check_llllrllrrlrllllrllrlrllrll check_llllrllrrlrllllrllrlrllrlr

theorem check_llllrllrrlrllllrllrlrllrr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).r 1).r 1).ok := by
  apply Job.checked _ 15 0x14a5094a1214a2294a0104a5014a1080a5080a5114a101405284a1094012942529402094a5004052840529402280a5094212802429425290a5204a5114a428820114a5008a528041294a4094a0114a509442004a5280a5000452942129405284a200824094a4294a4084a509405290a5204a008405294a0088a528420294a4080a5280a501440114a1294a0014a5004a20082529425014a2294642942008801194a12948529005290a5100222948529020294a029400114a129405284a2008252948229405184a5094a308085284a509401004a5014a42802528405280a5004a500ca5014a0190a5094a4290a52002008c83114a1290a5094a128025290a50848528405284a4280a5094212802529485014a429480088a5080a521465290a500c25294012940520405290a508401294a0094a0014a028ca5010a5280251802329485290a0094a1014a12942029405190a529020094a4280a51948119062214a1290a509485284a408403
  decide +kernel

theorem check_llllrllrrlrllllrllrlrllr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).r 1).ok :=
  Job.join _ 1 check_llllrllrrlrllllrllrlrllrl check_llllrllrrlrllllrllrlrllrr

theorem check_llllrllrrlrllllrllrlrll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).l 0).ok :=
  Job.join _ 1 check_llllrllrrlrllllrllrlrlll check_llllrllrrlrllllrllrlrllr

theorem check_llllrllrrlrllllrllrlrlrl : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).l 1).ok := by
  apply Job.checked _ 16 0x14a5014a02840029425014a0284a501425284a12942509420000a5214a128ca5214252846400c64294a52808508001294a029484294a001425294042948129401014a029484294a12142029425080a1014a5014202942329425290a1214a42946029481294a4014a4194a520024014a4294a1014a128c80194a42948329405094a1294a100c80080a529424014a50002529420194a128ca5284052846429405194a1014a028c852948329484080a521425284a4004a5094a1214a128ca5190052946029405190230106229485214a5080a52144528020294a4004a511485094a129005080a52148529085280a12942508045284a4294802840429485284a521424014a521420094a12942329425190a501485094a02906029425214a40040529460294a0204a50146528085280a308065290a50146029485284a4004a509465290a429481014a42802029425290052906320c44294a501420294a0214a429480014a4080a528005280a3214a029025294632900418460
  decide +kernel

theorem check_llllrllrrlrllllrllrlrlrrll : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).l 0).l 4).ok := by
  apply Job.checked _ 13 0x14a1294212948529025280a52804129402294a1194a508805280412942528405290a508045280a22944029485114a229001080a5094a1014a3114a500ca5090a5008252948229445290012944529005288a42948008404294a0114a029400094a520045290a5204a5214a4094a110025280a229425104a5094a1080a521445290a2094a129420004052942529401008a5214a4080a5094a1014a1014a429481204a529005290a508025284a5080a5014a00840220445284a4294a008ca52840529065294252848029483094a229445288012940518ca528025114a22940510405280a501061014a5200a5014a0204a52902329405194a0214a4194a028ca5284042948308082294252846528c85294802948329485284a50900129405194a1214a428ca521461014a028ca52146129465290a3094a128c80080a52808529420094a5080a5010a5014652942020403294a1014a0214a42942518025280a329405184a5094a520405280a320405290a5004a529005280a30806410463
  decide +kernel

theorem check_llllrllrrlrllllrllrlrlrrlrlll : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).l 0).r 4).l 3).l 2).l 1).ok := by
  apply Job.checked _ 11 0x14a4294852902029485290a1004a52800529025284a5084a50944529020014a129420294052840528420080a5214a4094a5110a520405290a12948529020094a4288a52144129485114a129420080a521445290a2094a129400294210040429485194a5010a3094a128ca5214652942428c20214a129424294a1014a1194a128ca509465284a30808029485284a52840400ca5094a520485290a329405184a509465284a32940518404014a4294a4094a12942320061294a1014a129423214a128ca529005184a521465290a309005294a4080a501464194a128ca5094a128c0429405194a4194a42948029483094a428ca501461200a5094a1214a028ca50900309003
  decide +kernel

theorem check_llllrllrrlrllllrllrlrlrrlrllr : (((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).l 0).r 4).l 3).l 2).r 1).ok := by
  apply Job.checked _ 10 0x14a3294852902029465290a520401294252840529401014a429420114a129425110a5014452940128820080a5094a029421014a4294052840229402094a5004a5080a5214a1008a509445280a2014a4288a50944008404294a1014a1194a1294a1010a528403214a5090a5094a4100a5214a428803294a1214a129425180a5114a028824014a42942529420200612944528805280a3294a0008252948129425190a5014452940128820294a1014a028c8309003
  decide +kernel

theorem check_llllrllrrlrllllrllrlrlrrlrll : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).l 0).r 4).l 3).l 2).ok :=
  Job.join _ 1 check_llllrllrrlrllllrllrlrlrrlrlll check_llllrllrrlrllllrllrlrlrrlrllr

theorem check_llllrllrrlrllllrllrlrlrrlrlr : ((((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).l 0).r 4).l 3).r 2).ok := by
  apply Job.checked _ 6 0x14a5214a4294242948528403188a528ca5214a408065294252942018c81
  decide +kernel

theorem check_llllrllrrlrllllrllrlrlrrlrl : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).l 0).r 4).l 3).ok :=
  Job.join _ 2 check_llllrllrrlrllllrllrlrlrrlrll check_llllrllrrlrllllrllrlrlrrlrlr

theorem check_llllrllrrlrllllrllrlrlrrlrr : (((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).l 0).r 4).r 3).ok := by
  apply Job.checked _ 2 0x14a129421
  decide +kernel

theorem check_llllrllrrlrllllrllrlrlrrlr : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).l 0).r 4).ok :=
  Job.join _ 3 check_llllrllrrlrllllrllrlrlrrlrl check_llllrllrrlrllllrllrlrlrrlrr

theorem check_llllrllrrlrllllrllrlrlrrl : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).l 0).ok :=
  Job.join _ 4 check_llllrllrrlrllllrllrlrlrrll check_llllrllrrlrllllrllrlrlrrlr

theorem check_llllrllrrlrllllrllrlrlrrr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).r 0).ok := by
  apply Job.checked _ 11 0x14a129425080a5094a1094a12942029421000a528485284a508ca52840528464014a129425294242942100025284a5214a508020294252942020c6329425284a5080a528005290a2080a5094a1014a12942100445284a52840429485294802940528401294a4014a029420090402948529420294252846400ca501485284a509464294a4014a4194a521420094a1294252840029425284a508001200452942429425194a5080a508c8018464
  decide +kernel

theorem check_llllrllrrlrllllrllrlrlrr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).r 1).ok :=
  Job.join _ 0 check_llllrllrrlrllllrllrlrlrrl check_llllrllrrlrllllrllrlrlrrr

theorem check_llllrllrrlrllllrllrlrlr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).r 0).ok :=
  Job.join _ 1 check_llllrllrrlrllllrllrlrlrl check_llllrllrrlrllllrllrlrlrr

theorem check_llllrllrrlrllllrllrlrl : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).l 2).ok :=
  Job.join _ 0 check_llllrllrrlrllllrllrlrll check_llllrllrrlrllllrllrlrlr

theorem check_llllrllrrlrllllrllrlrr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).r 2).ok := by
  apply Job.checked _ 6 0x14a5080a5094a129401000a5094a4094a0280a520420294a50900529001
  decide +kernel

theorem check_llllrllrrlrllllrllrlr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).r 4).ok :=
  Job.join _ 2 check_llllrllrrlrllllrllrlrl check_llllrllrrlrllllrllrlrr

theorem check_llllrllrrlrllllrllrl : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).l 2).ok :=
  Job.join _ 4 check_llllrllrrlrllllrllrll check_llllrllrrlrllllrllrlr

theorem check_llllrllrrlrllllrllrr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).r 2).ok := by
  apply Job.checked _ 2 0x529404
  decide +kernel

theorem check_llllrllrrlrllllrllr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).r 2).ok :=
  Job.join _ 2 check_llllrllrrlrllllrllrl check_llllrllrrlrllllrllrr

theorem check_llllrllrrlrllllrll : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).l 3).ok :=
  Job.join _ 2 check_llllrllrrlrllllrlll check_llllrllrrlrllllrllr

theorem check_llllrllrrlrllllrlr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrrlrllllrl : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).l 0).ok :=
  Job.join _ 3 check_llllrllrrlrllllrll check_llllrllrrlrllllrlr

theorem check_llllrllrrlrllllrrl : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).r 0).l 2).ok := by
  apply Job.checked _ 17 0x14a5014202940129425290a52040529400094a129405080a5214a0194a528400094a02940508020190a5088a5094a1094a0284a5194a0094a50802029445284a2094a229441014a5190a528c012944528825294042940510c20094a110065294a1014a129425080a521425094a528405090a50840000c25280a5084a52900529480214a128865294202948528404294a4014a520083094a410ca5114a128825288a5114a200405114a528085290a520025284a2294252904510405290a52802528001294a10086529043080a52946429401294a1214a519424014a528004080a5214252940029401014a428ca5204a501445294a4200252944119440194a12942029405094a129420000a521465290a520c25280a2294a4014a520081294a208ca520803214a1294252940028400294a50000528025294a4014a5200852940128865294642946529483200252904301025290a52044018485290a520440
  decide +kernel

end StatePeaks.Proof.CorrectionProof.LowTree
