module

public import PeakReview.CorrectionProof.Cover

/-!
Low enclosure, leaves 80074 through 84794 of 138559.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.CorrectionProof.LowTree

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllrllrlrlrrlrrrr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).l 3).r 0).r 1).l 3).r 1).r 0).r 4).r 2).ok := by
  apply Job.checked _ 6 0x14a5214a4214a128ca519062294a429481280a5094a109041
  decide +kernel

theorem check_llllrllrlrlrrr : ((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).l 3).r 0).r 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrlrr : (((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrrllll : (((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).l 1).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrrlllrllll : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).l 4).l 0).ok := by
  apply Job.checked _ 21 0x14a5294a5004a02942529420094a1014a1004a501485204a5094250004529401280a528c65204a128083114a5214a4094a229405104a2014a4284a52800529020094a1114a32940129445280a2094402948529025290a42840129422214a5008a5114a2084a52804529402080a5208a50148528025284a0014a1290a02040529045284a5200a521400284a0094a1294252840029445114a029020288a5014252900129425280a1014a328405290a0090a5114a4094a129005114a428085290a4080a5208a50948500485284a50940129482294a411420288a1280a1014a010c45290a4290a4294a0290a1290a50948520ca5204a5214252142029485014850806220ca1280a1
  decide +kernel

theorem check_llllrllrrlllrlllrl : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).l 4).r 0).l 1).ok := by
  apply Job.checked _ 6 0x5294042948509400284a0
  decide +kernel

theorem check_llllrllrrlllrlllrrll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).l 4).r 0).r 1).l 2).l 4).ok := by
  apply Job.checked _ 15 0x14a029420294a4014a4094a428c6429425094a129405080a508405280a129425080a5014a1094a5004a5094a10040529420294a10106329462200a229425280a1014a0284a5004a52908529020004a509405284a5080a5094a1014a129420000a528025290a5014a400403194a5094a028405280a528c642940520403094a1114a5014a1014a029025280a428405290a52900129405214a4080a5094a100ca5094a1014a019065114a519483294012940508023014a1280a5094a028405284a5080a500c85280a32940418ca2294a0280a5014632946501061294a0280a12942518ca528c65080a5014811808529045290a5204a5204a521485080a52142500020
  decide +kernel

theorem check_llllrllrrlllrlllrrlr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).l 4).r 0).r 1).l 2).r 4).ok := by
  apply Job.checked _ 15 0x14a129405080a501425094a1284a50142508000294252940028405280a12940129405094a5010a500405280a1080852948529464014a0094a329485080a5094a429481010a5280052940429401004a52080529400294252940028400094a1114a129420294252802029425284a0014202942529401014a1294212942528425284a508400014a5004a5014a1080a5094a1094a129420294050840020ca229405094a0284a500405280a429485080a52040120c05114a0284a528005080a5280050942500020
  decide +kernel

theorem check_llllrllrrlllrlllrrl : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).l 4).r 0).r 1).l 2).ok :=
  Job.join _ 4 check_llllrllrrlllrlllrrll check_llllrllrrlllrlllrrlr

theorem check_llllrllrrlllrlllrrr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).l 4).r 0).r 1).r 2).ok := by
  apply Job.checked _ 19 0x5280a5014a029405294a0294a1014a128405080a5014a528404284a5014a50042529400080032940110c05280a0294a528c85080a1014a029405080a5014a028405284a10142029425094a1284a50142508005290a0284a5000a1010a5014a029405080a5094a028405280a528021014a5080a52806408045280a501420294a0094a42942518020194a0294a1014a508025284a5080a500ca1014a0294012948029463208a509405214a418c8329405280a400403208a529001014a52800529405090a1294a029480214a52102508005294a50000029485194a509465080a529480014a4190a5214a128c830106529400088a5014a5010a1280a1280a528405280a1294a001420014a129405080a50142528025280a518ca1000852948520025284a50142029485080a5204a5200a528c65210a1014a1284a509425284a5094202840029465214a3194a3180a528c05014a3214a42846418c45280a5014850942501405284a52142029425000a519483284a0294651946429465194a120c62214a0290a408082
  decide +kernel

theorem check_llllrllrrlllrlllrr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).l 4).r 0).r 1).ok :=
  Job.join _ 2 check_llllrllrrlllrlllrrl check_llllrllrrlllrlllrrr

theorem check_llllrllrrlllrlllr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).l 4).r 0).ok :=
  Job.join _ 1 check_llllrllrrlllrlllrl check_llllrllrrlllrlllrr

theorem check_llllrllrrlllrlll : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).l 4).ok :=
  Job.join _ 0 check_llllrllrrlllrllll check_llllrllrrlllrlllr

theorem check_llllrllrrlllrllr : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).r 4).ok := by
  apply Job.checked _ 21 0x5284a528005080a501425280a12940509420014a029405080a529400214a0094a5090a52940028480294a12040029405284a0004802948509401294a5014a5000a0014a129425080a521425294a0010a500405080a509445290a0094a2284a00142511405080a500845294a4014a528025080a509420294a009405280a50802528025280a128404108a529484014a0094a1284a52142528020294a0114a500825114a028020014a129485080a528025114a528004080a529005290a521420204a5088a5014a02802529480114a5080a511420094a1114a029425004a529002288a51144528025288a1014412008528045294a0010a128025284a50940129482294a411420288a1280a1014a0108831942501420
  decide +kernel

theorem check_llllrllrrlllrll : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).l 3).ok :=
  Job.join _ 4 check_llllrllrrlllrlll check_llllrllrrlllrllr

theorem check_llllrllrrlllrlr : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrrlllrl : ((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).l 3).ok :=
  Job.join _ 3 check_llllrllrrlllrll check_llllrllrrlllrlr

theorem check_llllrllrrlllrr : ((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrrlllr : (((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).r 1).ok :=
  Job.join _ 3 check_llllrllrrlllrl check_llllrllrrlllrr

theorem check_llllrllrrlll : ((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).l 0).ok :=
  Job.join _ 1 check_llllrllrrllll check_llllrllrrlllr

theorem check_llllrllrrllr : ((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).r 0).ok := by
  apply Job.checked _ 12 0x5294a500004294a0004a5284a50142029425280a1014a52800429401294a12940508085294a001020014a5080a529400214a408024180a529420214a5000a128001
  decide +kernel

theorem check_llllrllrrll : (((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).l 1).ok :=
  Job.join _ 0 check_llllrllrrlll check_llllrllrrllr

theorem check_llllrllrrlrllllllllll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).l 4).l 0).ok := by
  apply Job.checked _ 11 0x14a029442294a0114a0004a528045288a510025284a509442004a5008a52944528825284a228025280a409445280a428405284a0290a12942020c61
  decide +kernel

theorem check_llllrllrrlrlllllllllr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).l 4).r 0).ok := by
  apply Job.checked _ 16 0x5288a5100a528420288a5080a52842529045114a129421014a1004a529401094a5004a329485294810082528445284a229425288a508025104a5014452942128820014a5208a52802529480104a5088a528025114a2280a5114a1004a520820294a520825114a2294a00944100c8329402294052904511425014a22942529041288a5094a5004252844029445284a520825114a1288a52802510404294a0280252942010c65290452948529025284a228805290a029025284a4280a5210a1014a0288a50146528081288a5114a1014452802029425194a128c0329425194a42840528064194a410c25294a0114a229440094a5108a1014a5014a2008a529400114a5094420046528045284a528002288a521401294052142008c05280a5210a1280a528045114a22944128825284a22944528021014a12942028ca51906329462294a0290a12942029405214a018c61294a528002294a2100a229465014852900129425214011808528041
  decide +kernel

theorem check_llllrllrrlrlllllllll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).l 4).ok :=
  Job.join _ 0 check_llllrllrrlrllllllllll check_llllrllrrlrlllllllllr

theorem check_llllrllrrlrllllllllrl : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).r 4).l 0).ok := by
  apply Job.checked _ 12 0x14a519405214a0114a520ca429402094a1290a508803294a3290a501481294242948528025290a52048229485214a12948210061294a4088a52942528425280a50004529421288a128025284a5084a5214a4008a5114a4094250048529442284a1014a42948010c61
  decide +kernel

theorem check_llllrllrrlrllllllllrrll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).r 4).r 0).l 1).l 2).ok := by
  apply Job.checked _ 1 0x14a0
  decide +kernel

theorem check_llllrllrrlrllllllllrrlrl : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).r 4).r 0).l 1).r 2).l 0).ok := by
  apply Job.checked _ 11 0x529485194a329464114a02942500405280a02948529005284a520802094a520045294a0114a50082529401294a000825294a0094a4108a5014a12940500041014a520043094a42946528c82294a50084029425280a5010a5094a410041294a4008a529402294a0104a52802529400104a5284a501440114a2280a4080a52900218483
  decide +kernel

theorem check_llllrllrrlrllllllllrrlrr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).r 4).r 0).l 1).r 2).r 0).ok := by
  apply Job.checked _ 13 0x14a029482288a1280a5114a101465284a3014a1294a0008a500ca528020094a5204a5214652902010ca5290a5204a5094a4004a509445114a428420294a0114a101445080a5014a4114a029461294a10944009445280a51140129425290a50804129422014a02948229485014a229420094a0104a229405288a0094a12948528402094a110083184a5214a4088a5014a41144509405294822942529041288a5094a5004252844029445284a520825114a1294a0084a508804294a0280252942010c65290452948529025290a500425288a22948129485084052940229420288a1014a02948229485014a229420094a0104a229405288a0094a5008a528041094a1100a5114a3294a000425288a52842510405114a029445004a2294a0114a50082510404194a410c24
  decide +kernel

theorem check_llllrllrrlrllllllllrrlr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).r 4).r 0).l 1).r 2).ok :=
  Job.join _ 0 check_llllrllrrlrllllllllrrlrl check_llllrllrrlrllllllllrrlrr

theorem check_llllrllrrlrllllllllrrl : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).r 4).r 0).l 1).ok :=
  Job.join _ 2 check_llllrllrrlrllllllllrrll check_llllrllrrlrllllllllrrlr

theorem check_llllrllrrlrllllllllrrr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).r 4).r 0).r 1).ok := by
  apply Job.checked _ 11 0x5284a5104a2294a1094402942029445288a510425114a129421014a1004a5214a500425290a5208a3294a4014a520041094a1114a1294a4080a50148329425014a4194a029445004a5094a418021294052948008805294a0084a5094a500405290a5214a408041294222948528025194a1280a528045194a100425290a5290011008329402
  decide +kernel

theorem check_llllrllrrlrllllllllrr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).r 4).r 0).ok :=
  Job.join _ 1 check_llllrllrrlrllllllllrrl check_llllrllrrlrllllllllrrr

theorem check_llllrllrrlrllllllllr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).r 4).ok :=
  Job.join _ 0 check_llllrllrrlrllllllllrl check_llllrllrrlrllllllllrr

theorem check_llllrllrrlrllllllll : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).l 2).ok :=
  Job.join _ 4 check_llllrllrrlrlllllllll check_llllrllrrlrllllllllr

theorem check_llllrllrrlrlllllllrll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).r 2).l 2).l 4).ok := by
  apply Job.checked _ 11 0x14a42948528425284a508405284a508402294a0194a129424094a32946528c012942529401094a12942510400114a129424294052940028825284a5080a50946528041008832948528485284a1280a5094a1014a5084a508025284a5080a1014a5084a5014a500420294652804528c2018ca5290a329463194a129400114a5214a318c24104a5288a02942528041114a5094a028042294a0288a411401094a1290a429020
  decide +kernel

theorem check_llllrllrrlrlllllllrlr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).r 2).l 2).r 4).ok := by
  apply Job.checked _ 13 0x14a1294852902529425284a52842000863294a50948529401294a408062190a5014a0094a1214a0294012940528024094a129421014a5214a508045280a4188a5284a5080a500ca5280251904129405214a32902329425214a1194a02840528c65284a42948329405214a418420194a0290a5094a1004a5094a1000a501485194a028ca429483094a4284a520ca5214652948100403208a5094a02840529005284a429484214a4284a0284a0294a428ca5184a50146508045280a4194a3280a509401094a5000a5188a5094a100403294250940528ca5004a5014a128021294051142029445284a50802529480288a5214652804100c64104a5094a1094a12942129405110a5114a2080a5214a2014a02940511025288a510401114a5280a22942129425080a511420114a50944528802284a020c20
  decide +kernel

theorem check_llllrllrrlrlllllllrl : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).r 2).l 2).ok :=
  Job.join _ 4 check_llllrllrrlrlllllllrll check_llllrllrrlrlllllllrlr

theorem check_llllrllrrlrlllllllrr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).r 2).r 2).ok := by
  apply Job.checked _ 2 0x14a129404
  decide +kernel

theorem check_llllrllrrlrlllllllr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).r 2).ok :=
  Job.join _ 2 check_llllrllrrlrlllllllrl check_llllrllrrlrlllllllrr

theorem check_llllrllrrlrlllllll : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).l 3).ok :=
  Job.join _ 2 check_llllrllrrlrllllllll check_llllrllrrlrlllllllr

theorem check_llllrllrrlrllllllr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllrllrrlrllllll : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).l 0).ok :=
  Job.join _ 3 check_llllrllrrlrlllllll check_llllrllrrlrllllllr

theorem check_llllrllrrlrlllllrllll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).l 2).l 3).l 4).l 3).ok := by
  apply Job.checked _ 14 0x14a5204a5214a429484080a529025294802948528401014a5204a529005290a5290200808529041288a509445280a510405290a5080a529004294a22940009465290a521040094a520045284a5214a4080a5214a4094a028ca5214a0184012940529025284a5204a5214a12948008005284a5080a5094a1014a129420000a5094a1014a129420294252840001025280a5214a2004a2294a0094a5004a5014a500420014a5004a528025284a300081180a5284022940529401094a12940529021014a0294812940529025290a5094a1004002948528025290a5200a520405284a3294251808129422014a5004a5014a500420294a0094a5104a2014a1280a329404094401902528440
  decide +kernel

theorem check_llllrllrrlrlllllrlllr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).l 2).l 3).l 4).r 3).ok := by
  apply Job.checked _ 11 0x5290a5204a52840529480294a4010202948528025290a5080a5214a100405290a5290012948528405290a508020214a520041288a529005284a529020094a1294a4080a5214a4094a4294852908100405294802942529481004a5094a1014a5204a5214a42902008085290a508045284a5084a5094a1094a129421000a5214a0094a028425284a5080a5094a0080a1000a5094a1094a1294212942528420014a12942029405084a5094a1014a129420014200102528440
  decide +kernel

theorem check_llllrllrrlrlllllrlll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).l 2).l 3).l 4).ok :=
  Job.join _ 3 check_llllrllrrlrlllllrllll check_llllrllrrlrlllllrlllr

theorem check_llllrllrrlrlllllrllrl : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).l 2).l 3).r 4).l 0).ok := by
  apply Job.checked _ 15 0x14a5200a5290042942529481014a1294a40808129405290a0094a500045290a5204a5214a4080a509445284a5208a208020294852840229425114a429482014a5080a528404294852940129400094a429484100252948010ca5094a429481014a12948529020214a429481294a0214a501020094a4114a5214a4094a0294042948529081014a4284a0094a4294812940528085290a5210202948509401214a110c05290a5214a4080a5014a428ca521461004a521465290a520c25280a2294a4014a520081294a208c0529480114a3294a1004a50946528ca518420294a4014a520085294012886529480294a300ca529005290a508064094a010020294a1008a5194a429481014a42948129485194a42948308025290a5204a50144529480294a401025100a5214a4214a029404094a4294802948529004294a4014a520081014a520041294a0094a5104a2014a5204a529005290a529020080a529025294802948529481004042940208c05294201106129422
  decide +kernel

theorem check_llllrllrrlrlllllrllrr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).l 2).l 3).r 4).r 0).ok := by
  apply Job.checked _ 8 0x14a5204a529085280a529004080a5014a1014a4294012942529005280a108001294a4094a4294a10040529420294a1214a4294a02040008ca2
  decide +kernel

theorem check_llllrllrrlrlllllrllr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).l 2).l 3).r 4).ok :=
  Job.join _ 0 check_llllrllrrlrlllllrllrl check_llllrllrrlrlllllrllrr

theorem check_llllrllrrlrlllllrll : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).l 2).l 3).ok :=
  Job.join _ 4 check_llllrllrrlrlllllrlll check_llllrllrrlrlllllrllr

theorem check_llllrllrrlrlllllrlr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).l 2).r 3).ok := by
  apply Job.checked _ 8 0x14a4294812948529400080a528405280a1280012948529025290a5214a420405284a5014202940509400090a5088a5094a109420
  decide +kernel

theorem check_llllrllrrlrlllllrl : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).l 2).ok :=
  Job.join _ 3 check_llllrllrrlrlllllrll check_llllrllrrlrlllllrlr

theorem check_llllrllrrlrlllllrrllllll : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).l 0).l 3).l 1).ok := by
  apply Job.checked _ 15 0x5284a5094a508c0029405294a4108a528020094a509401014a029405080a5294022940528801114a5000a5094a328400080a501425280a12942528020014a5204a52802529480114a029405080a509445280a008022294a510825280a42940308c04294a0094a5088a5014a1080a5114a500025288a129424004a528025284a1080a5280a0094a528802294a0294251004129425290a008023114a5004a528445280a508405288a129480094a5004a1014a5014012940501485280a01846220025280a5200a5014a1014a5014a500401014a5280a0094a100405284a528020294a328c20294a328c2020462294252840529463214a0294a2114a5004012940529025288a529001294a1014a0204a5114a3094a3214a028ca501020114a429425200a52802528020184a5284a0094a0290a500ca5080a5194812946520c2029405294452940100825280a1294202940520ca501483094a50940129465184042940528005284a5080a0290a52146308c44
  decide +kernel

theorem check_llllrllrrlrlllllrrlllllr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).l 0).l 3).r 1).ok := by
  apply Job.checked _ 7 0x5284a5100a5094a528400004a50140528465290a508ca521460088a52844528c05294252948300825284a529021294a308044
  decide +kernel

theorem check_llllrllrrlrlllllrrlllll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).l 0).l 3).ok :=
  Job.join _ 1 check_llllrllrrlrlllllrrllllll check_llllrllrrlrlllllrrlllllr

theorem check_llllrllrrlrlllllrrllllrll : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).l 0).r 3).l 2).l 4).ok := by
  apply Job.checked _ 13 0x14a42942529401008a329425284202942029485284a508045194a0014a5214a4008a5290a2110a5280a008ca528420094a50840129485214a12142529085280a5080a5214412942529045080a528025114a5008a5194a2004a520825280a529002294a1094a42948010403294a0290a429425284022940229425284a5090012942529025114a229401014a029020184a5280252940229420094a2284a028425294212840029485284a501420114a5004a229405214a500465290412940529480114a5008a5114a208420194a5214a0284a02946429464194a129420294a00142010c2529401294a0114a1004a5280202948101041
  decide +kernel

theorem check_llllrllrrlrlllllrrllllrlr : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).l 0).r 3).l 2).r 4).ok := by
  apply Job.checked _ 12 0x5280a5204a5210a3294a0094a500405188a5094a1080a5080a529065214a1294201146528005290a42942528405284a2008a5280a008ca528420094a429421004a509425094a1280252840529480280a521025290a5080a5290012942529045080a528025114a0294a400805290a519420294a1094a52004008ca5094a028405284a5094202944529400094a0080012940528405280a500025284a5208a1014a5004a2294a0114a029440094a4104a5014a5200452942129485290020806529405280a52040529480094a129441294a0080a52900229405094a42800100c24294a5004a029425284a0094a1004a528845288a0094a1280050940118041
  decide +kernel

theorem check_llllrllrrlrlllllrrllllrl : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).l 0).r 3).l 2).ok :=
  Job.join _ 4 check_llllrllrrlrlllllrrllllrll check_llllrllrrlrlllllrrllllrlr

theorem check_llllrllrrlrlllllrrllllrr : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).l 0).r 3).r 2).ok := by
  apply Job.checked _ 3 0x5284a129484
  decide +kernel

theorem check_llllrllrrlrlllllrrllllr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).l 0).r 3).ok :=
  Job.join _ 2 check_llllrllrrlrlllllrrllllrl check_llllrllrrlrlllllrrllllrr

theorem check_llllrllrrlrlllllrrllll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).l 0).ok :=
  Job.join _ 3 check_llllrllrrlrlllllrrlllll check_llllrllrrlrlllllrrllllr

theorem check_llllrllrrlrlllllrrlllrl : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).r 0).l 1).ok := by
  apply Job.checked _ 13 0x14a5000a5014a028405280a5080a5014252940429401000a529420014a129425284a50040020ca521425294802940100405284a5014202942528025284a50942029421000a521485294a1004a5290a308065280a501480094a429401294852900529480080a5290252948029485294810040329465094a1294a001420004a5014a0094a4288a521441014a5204a529005290a52902008065284a50142029405094a0094a1284a5094a00800009040208a5284052846529425280a1014a129401294a0094a108005290a5014252942008062014a5200a518ca5014a128ca5014a429443094a5080a508c202948528425280a529480104a52900528461010a5214a1284a1014a5200a520c2310083
  decide +kernel

theorem check_llllrllrrlrlllllrrlllrr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).r 0).r 1).ok := by
  apply Job.checked _ 12 0x529425180a5214a4090a501425280a12942528420014a528400294a029045100a528085290a22948521443004a500ca5094a12942528400014a0294202942528805290a500820214a5280252944100861014a5080a52840428ca52900229425284a5094a008005280a528040184a50148528045280a4294a00082528065284a429425290a50040229425284a5214a008044294a5004a52882010c20208a52940528c8329401014a528c80294a029483194a5284052906308085294832948329485284a5214a520083180a528485284a520c05280a5200a528425290a5214a42006300443
  decide +kernel

theorem check_llllrllrrlrlllllrrlllr : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).r 0).ok :=
  Job.join _ 1 check_llllrllrrlrlllllrrlllrl check_llllrllrrlrlllllrrlllrr

theorem check_llllrllrrlrlllllrrlll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).l 3).ok :=
  Job.join _ 0 check_llllrllrrlrlllllrrllll check_llllrllrrlrlllllrrlllr

theorem check_llllrllrrlrlllllrrllr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).r 3).ok := by
  apply Job.checked _ 11 0x5280a429425294a0000a5094a1080a509485284a4090a529005290a50800529420294a0094a12942000022194a029420294a00142500025284a5084a1014a1294252842528485290a5200a5094a1000a5094a52040529401294252840000443294252842029405094a0294202840529402284a12800500482
  decide +kernel

theorem check_llllrllrrlrlllllrrll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).l 2).ok :=
  Job.join _ 3 check_llllrllrrlrlllllrrlll check_llllrllrrlrlllllrrllr

theorem check_llllrllrrlrlllllrrlr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).r 2).ok := by
  apply Job.checked _ 2 0x14a029480
  decide +kernel

theorem check_llllrllrrlrlllllrrl : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).l 4).ok :=
  Job.join _ 2 check_llllrllrrlrlllllrrll check_llllrllrrlrlllllrrlr

theorem check_llllrllrrlrlllllrrrllll : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).r 4).l 2).l 3).l 0).l 1).ok := by
  apply Job.checked _ 14 0x5294a02840029405284a500405280a129485280a52040529480080a5280a1004a5294012948029425290a0094a1004a5214a4284050142118045280a529480004a500ca5214a028025290a32940518405280a3180a5294650800529420294252840029425280002948329405280a329461014a5084a5080a50800100465280a5094202942528420294a3014a0094a1294a4008a5290a10040529480294012942529045080a52840529480094a0294a4008a5280252948010403214a02942029485094a5280042940100025294a009405284a50940129420094a5090a50942029425000a028423008a52900529480294a00802528065280a4294252900129483014a1294a4014a0080a52142529485284a5088052948508022010a529405004a5290a3114a1004a528020114a02940529484294a41004529404294a12948210025284a52802500402080a521405294a521000094a5280a0094a10040308c82
  decide +kernel

end StatePeaks.Proof.CorrectionProof.LowTree
