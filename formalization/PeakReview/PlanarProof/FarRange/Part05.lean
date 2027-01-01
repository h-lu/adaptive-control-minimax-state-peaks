module

public import PeakReview.PlanarProof.CurveCheck

/-!
FarRange enclosure, leaves 23492 through 28062 of 58247.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.FarRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrrrllrlllllrrlll : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).l 4).l 1).ok := by
  apply Job.checked _ 14 0x52942029405094a129484000a5014a02900529404284a029405094a3288a500485284a519065290a129485100a5014852804429485194a028c83294a1014a128085294602946418403114a528085290a5008a5004a50940029405004a521425284050142429405194a0094a428ca3014a32906528ca428c8310c052940529400294a3190052948528c6300ca5014a50000528001094a4290a501485094052948518ca5210a5214a0094a1294012942508002294252840528065280a320c6229485014a50148509405290a318c40294a4280a5014632942529005004a5094a100061208a5290a528ca5090a5004a5014212940509420188a5214a0288a509441294051142011060
  decide +kernel

theorem check_llllllrrrllrlllllrrllrl : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).l 4).r 1).l 0).ok := by
  apply Job.checked _ 13 0x841108084a5284a5280252940128c65284a501463214a1014a1280a5014051946329425284a3190222942528425290a319065290a52040529425094a521465214a418865284a509425214a318c2529401014a518ca509485004a50144020c22
  decide +kernel

theorem check_llllllrrrllrlllllrrllrrll : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).l 4).r 1).r 0).l 2).l 1).ok := by
  apply Job.checked _ 12 0x52948529405180a50146418ca528005290a2094a129421014a0294a1004a508ca5014a50802529401190a5094a128805294032940429402094a500ca5008a5014a0214a010485280a329485184a5194a028c2418062294a12942518c65290a5088a5094a1080a50948528485284a5094a500400114a429405204a501485280a408065280a329405184a50146418c442948528485284a509445288a501441094a1294212942528420014a1294212942528420014a0288a5080a50142029485014a42802528401214a5004a50146129405194a129420080a5014a5000232940528005280a3094a02846418c4529405214a029025280a4014a028ca318ca5280a429425004a509400294851946318480
  decide +kernel

theorem check_llllllrrrllrlllllrrllrrlr : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).l 4).r 1).r 0).l 2).r 1).ok := by
  apply Job.checked _ 11 0x52948529424294a50042018ca5094a1014a0290a508805290a52840129425284a508005290a22940529003080a529025280a5284012942519003188a5284a521463194a429405284022942529421014a0290a229485114a418405294012946528c2018c4429425214a1214a129425284a2014a02940429402094a4280a52140129485014a428021014a028ca501461294a001465280a428c2018ca5094a42942129425090a5014a0094a5080a5014a0084022942529401014a50006319045284a429425284a32942528401294252802029405094a1094a028404294051946528c8318880
  decide +kernel

theorem check_llllllrrrllrlllllrrllrrl : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).l 4).r 1).r 0).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrlllllrrllrrll check_llllllrrrllrlllllrrllrrlr

theorem check_llllllrrrllrlllllrrllrrr : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).l 4).r 1).r 0).r 2).ok := by
  apply Job.checked _ 5 0x5284a1294252802041500094a509028405080150408400
  decide +kernel

theorem check_llllllrrrllrlllllrrllrr : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).l 4).r 1).r 0).ok :=
  Job.join _ 2 check_llllllrrrllrlllllrrllrrl check_llllllrrrllrlllllrrllrrr

theorem check_llllllrrrllrlllllrrllr : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).l 4).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrlllllrrllrl check_llllllrrrllrlllllrrllrr

theorem check_llllllrrrllrlllllrrll : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).l 4).ok :=
  Job.join _ 1 check_llllllrrrllrlllllrrlll check_llllllrrrllrlllllrrllr

theorem check_llllllrrrllrlllllrrlrll : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).l 1).l 0).ok := by
  apply Job.checked _ 17 0x5290a529485290a029485004a5014a0090a528405194a028c8329405280a3194a02942518c8129405094a028ca3194a12940518c852940518ca5280a31902029425290a5204a5080a501483194a429420280202948529005280a4014a4094a0290a101401294052802528485284a4094a0290a1014a12942029405190a501483194a1280a5090a520405290a51948528c630904529424094a5010a1014a1284a501420284a521480280a52146518ca51948528c65010a5084a50142020c62
  decide +kernel

theorem check_llllllrrrllrlllllrrlrlr : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).l 1).r 0).ok := by
  apply Job.checked _ 17 0x529485080a52940029401014a129405080a52946429401294a10142529420284a50946320060214a52948508080094a5014a4214a129425284a3180a528401294a1014a0284a52848518c052940508024294a1214a129405090a520c65290a029485094a4194a5010a528081294a020405290a5204a520c63014a429425080a50942029425194a12942518085280a32942029405190a50940528081014a12942429405194a320063214a5214a1194a0294a0190a528081014a4284a528c032948528c652902020c20114a4290a528405290a229481014a128ca5094a02848528c60194a0288a5004a511485080a5214a028c0528063214a4284a5094a4284a508c6029425014a129425200a500c64094a2290a129485080a5194a0094a028c85280a4284a501483014a028ca50106329485094a1014a128ca501485290202940518c64294a0290a5204a52142029405214a418c6100883294a02840529404294852900029481014a5210a5214a4000a501481294852148020402
  decide +kernel

theorem check_llllllrrrllrlllllrrlrl : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrlllllrrlrll check_llllllrrrllrlllllrrlrlr

theorem check_llllllrrrllrlllllrrlrrllll : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).l 2).l 1).l 0).ok := by
  apply Job.checked _ 6 0x529421294252902129425214a4094a1204a52902529024
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrlllrll : (((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).l 2).l 1).r 0).l 3).l 4).ok := by
  apply Job.checked _ 11 0x14a429425094a0290a5084a5014832940518ca5094a1094a128c60194a5094a1014a428c63014a1284a5194a1094a1014a1014a128c63214a12942528425284a508405284a50040528405280a0290a508c6329425284a5004a5080a02946319022
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrlllrlr : (((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).l 2).l 1).r 0).l 3).r 4).ok := by
  apply Job.checked _ 13 0x14a12942429425284a2294051944129405114a229441080a50146528c83194a511405288a0094a029401214a028ca519063014a5194a3014a429480094a128ca5094a100085284a329464194a2280a5004a5014a0090a50146528c8300c25284a50944528405280a3214a0284a509005280a42940318ca528ca5184a501464294252808029405194a020c61214a528ca5008a5000a528c65280a500041114a12942029405214a018ca5014a0094a120025284a5084a50946528483294a0094a12902020c052948529005290a520025290a02948500485284a32942519065280a5004a5090a501465280a320c03294a429480294852900129485014a428024294a009465280a320ca5014a0094a5004a3194a12940518c80184a5280a5004a5014642940518ca5094a0214a128c60194a5014a0094a028485290a3194a0290a52146300c24294a02940518ca5280a3190a5014252848029425290a5204a520c65284a50100129405014a1094a501485290a0094a41886418022
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrlllrl : ((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).l 2).l 1).r 0).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrlllllrrlrrlllrll check_llllllrrrllrlllllrrlrrlllrlr

theorem check_llllllrrrllrlllllrrlrrlllrr : ((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).l 2).l 1).r 0).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrlllr : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).l 2).l 1).r 0).ok :=
  Job.join _ 3 check_llllllrrrllrlllllrrlrrlllrl check_llllllrrrllrlllllrrlrrlllrr

theorem check_llllllrrrllrlllllrrlrrlll : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).l 2).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrlllllrrlrrllll check_llllllrrrllrlllllrrlrrlllr

theorem check_llllllrrrllrlllllrrlrrllr : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).l 2).r 1).ok := by
  apply Job.checked _ 15 0x5294252848529421294a428c652946329402008a528c65290a5214a418ca5284a3194a010041294652948518ca5114a2080452942129485290a3194a42944518c02090a5290a029483194a4294812948029425010202948529045014a5204a5284052948128802294a42948510043194a2284a5114a028825288a510405294022946418ca52940529480088a50146528c831802529482280a5014a5080a509440114a028ca50106329425094a5014a0008a5094a029400104a50148528063184852946528c25284052948529065290a520825294810082528ca5184a5194a3280252900120c01114a1290a5094a0280a3194a1294a428c43294a128c60094a02940518ca5094a0280a318485280a42942528081014a1294012942029485194a329404094a5004a501481014a0290a500c632940528025280a5004a501464294a008c64294a329465004a519485280a42802118022214a1290a5214a4094a120403
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrll : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrlllllrrlrrlll check_llllllrrrllrlllllrrlrrllr

theorem check_llllllrrrllrlllllrrlrrlr : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).r 2).ok := by
  apply Job.checked _ 3 0x21012942828481
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrl : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).l 0).ok :=
  Job.join _ 2 check_llllllrrrllrlllllrrlrrll check_llllllrrrllrlllllrrlrrlr

theorem check_llllllrrrllrlllllrrlrrrlll : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).r 0).l 2).l 1).l 4).ok := by
  apply Job.checked _ 13 0x14a529423014a5284a300c832942528405284a508405284a528404294a120ca5094a3288052948508025284a3194a1294252840029425284a50800129425284a300c80188a5214a4094a429421214a1294a0114a029400094a0294212942528420014a0294012942528480294052802529004094a5080a5094a520400294252840529480294a400401114a5200a520ca52840329425194a12942429423004a50146528485290a32948518405284a529020194a028ca52146129485280a4094a029060294a4094a028c0308063294252942529401008a5214a4080a5014a0094a1014a429481204a528405284a508005284a5080a5014a0080222942529481014a0194a429425180a500c25280a329405184a5280232942529401014a029065280a31840319040
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrrllr : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).r 0).l 2).l 1).r 4).ok := by
  apply Job.checked _ 14 0x5280a5204a5214a52848029483194a4294a428480080a5290a5214a4094a4294a1014a120063194a5094a429481014a428c63294a129485080a52800518c61294a5110a5204a5094a1214a118ca5014a021445284a509025294202942329425194a128ca509461010a5094a508083180a5214a4094a1294a0090a508c65284a5090a528405284a509460214a50906329425280a329425280a3010a5014a320c610046029425290a5204a5288852902029425290a300ca521445290a2014a4288a5114a220025294202946528c2429425194a028c852942028ca509464080a529401014a028c83180a521425290a520405290a52848518065290a2294052888029485114a1004a509465284a509460214a028ca508ca509464294252840528065280a320405284a5090a5014652848018c0119040
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrrll : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).r 0).l 2).l 1).ok :=
  Job.join _ 4 check_llllllrrrllrlllllrrlrrrlll check_llllllrrrllrlllllrrlrrrllr

theorem check_llllllrrrllrlllllrrlrrrlrl : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).r 0).l 2).r 1).l 4).ok := by
  apply Job.checked _ 12 0x14a02948529025294a4080a520ca50948529401180632942528405294002948510405284a52802429483294a1014a129420094a5080652942029425284012940528c2320065284a5014a50082528045280a5004a2194a5008a52804129402294a129424014a418c25280a5008a5014a0104a5114a229440094a028c6329485114a2014a4288a511480094a5004a229445280a2080a5094a100c6100ca5094a02940129402294a029420114a0104a528045288a520025288a5200a51148529001080a528405194a02940429403094a1294a4080a500ca509445284a3014a01840319002
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrrlrr : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).r 0).l 2).r 1).r 4).ok := by
  apply Job.checked _ 13 0x14a5194052908529480294a42942429485284031006329485094a5010a528081014a5090a508ca5194a3094a5080a508c85284a509060194a5094a429481014a028c65284a5014a1080a5094a128c03214a129420294a0080a5094a1008a52848528465290a5184a52902200ca52802528405284a508045288a5100a501465294001046400ca5284a5214a4080a528c0329485280a50804528045284a509460190a5094a128885280a2294a009441014a5090a508ca5094a128c05288a501441214a1294a101060194a4294802940229485114a428801294a0094a128c85290a2294a409441014a028ca50146118c8018402
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrrlr : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).r 0).l 2).r 1).ok :=
  Job.join _ 4 check_llllllrrrllrlllllrrlrrrlrl check_llllllrrrllrlllllrrlrrrlrr

theorem check_llllllrrrllrlllllrrlrrrl : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).r 0).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrlllllrrlrrrll check_llllllrrrllrlllllrrlrrrlr

theorem check_llllllrrrllrlllllrrlrrrr : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).r 0).r 2).ok := by
  apply Job.checked _ 4 0x52942029425284a500400
  decide +kernel

theorem check_llllllrrrllrlllllrrlrrr : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).r 0).ok :=
  Job.join _ 2 check_llllllrrrllrlllllrrlrrrl check_llllllrrrllrlllllrrlrrrr

theorem check_llllllrrrllrlllllrrlrr : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrlllllrrlrrl check_llllllrrrllrlllllrrlrrr

theorem check_llllllrrrllrlllllrrlr : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrlllllrrlrl check_llllllrrrllrlllllrrlrr

theorem check_llllllrrrllrlllllrrl : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).l 2).ok :=
  Job.join _ 4 check_llllllrrrllrlllllrrll check_llllllrrrllrlllllrrlr

theorem check_llllllrrrllrlllllrrr : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).r 2).ok := by
  apply Job.checked _ 2 0x529404
  decide +kernel

theorem check_llllllrrrllrlllllrr : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).r 2).ok :=
  Job.join _ 2 check_llllllrrrllrlllllrrl check_llllllrrrllrlllllrrr

theorem check_llllllrrrllrllllr : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrlllrlllll : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).l 0).l 1).l 3).l 4).ok := by
  apply Job.checked _ 14 0x14a5284a8410601a4a9484404a52100525014094a420125212a52110024294a14a5200084528c65294a1094a31a5204a404108204a4090a5290912948001025204a429481210012949121004a5025214a420294a00a44012521324203180409001294a00940528c65284a509401294202942501463094a9480454a40208926224c430406304c4004a528025284c5004202952900846300c4098c1300252940140404080454208820ca5194a4094694a4014a409484202942948045488a50a44108045290a34a5200a5204a4210252149806204a9118c408002225214a426304804a426310012a446098c1018c0218c03102032426018c1218c0098c040404094a5004a3294052842528401294652842031826020080a081008824a4294840949129204294912920529225244a48008409485290812902524085290a5204a4210a5214a4204a42949021001290a521025244a520004094852608129098062002402442
  decide +kernel

theorem check_llllllrrrllrlllrllllr : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).l 0).l 1).l 3).r 4).ok := by
  apply Job.checked _ 13 0x152901429484a14a48909520080052942529403194a5004a501463494a1014a0284012944528425290a229405184a518c6010929024294a4244a421014a5094a0014632a425284052840100405294a1001294900948025294294a404108a528c034a521225214a4094902400409491214a4090a5290112908400094a5004a5000a50146518ca5094a12802528405284a5000a318529094a0494010252922420094a22940129429280a0084052942948529080422a529000a9124c408041294a0094a1294250140108081008824a4894a4040a5244a4814a489490210252920529480094a40008129225240a529001294840101129225240a52920129025202040949129205290a521225204a404080814a42201442
  decide +kernel

theorem check_llllllrrrllrlllrllll : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).l 0).l 1).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrlllrlllll check_llllllrrrllrlllrllllr

theorem check_llllllrrrllrlllrlllr : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).l 0).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrlllrlll : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).l 0).l 1).ok :=
  Job.join _ 3 check_llllllrrrllrlllrllll check_llllllrrrllrlllrlllr

theorem check_llllllrrrllrlllrllrl : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).l 0).r 1).l 4).ok := by
  apply Job.checked _ 15 0x14a5094a5014a4094a4214694a401108a5094a1080a5194a308c624a4022950840025284a518c424a52100860294a840463294a428ca508c694a4014a4252840010849480452a10129425188494a42010c04294a528463294a520ca428d29208a5000a518c652948521469485292004529421014a318c221252908045294a8404032940528425280a318849485294802010c0529425294851a5244a40948081108a508ca5194a3014a329425184201892948402294a84046528ca509461109290a5290040218081
  decide +kernel

theorem check_llllllrrrllrlllrllrr : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).l 0).r 1).r 4).ok := by
  apply Job.checked _ 13 0x5294a5000a5080a5214a129400190694852902420294a1294212944329463180a52940229445290012942529420114a029063180a5290a3294231a5204a4214a4894852920020114a5094a1094a318c094a4814a48529401080452942528485280a428c63010424a4094808948529081292252408002294a50012922524094a50152500425280a318c094852908129484894a404080a5280a5284212948518c60208494912948001114a5280a5284042948529005294a0008a500c65294022944518ca5214a428ca500c60094a4294052800129405214a0194a018c82125244a4814a48949029491292040010c01
  decide +kernel

theorem check_llllllrrrllrlllrllr : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).l 0).r 1).ok :=
  Job.join _ 4 check_llllllrrrllrlllrllrl check_llllllrrrllrlllrllrr

theorem check_llllllrrrllrlllrll : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).l 0).ok :=
  Job.join _ 1 check_llllllrrrllrlllrlll check_llllllrrrllrlllrllr

theorem check_llllllrrrllrlllrlr : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).r 0).ok := by
  apply Job.checked _ 15 0x94a4804a4014a52022529080294a4244a409085294812122529090200012922425481214a52102520090014a52122529010294a4244a5212052948529080894a424080054a429481210252908129484014a429484084a4224a52100404025244a4814a429480294a4244a52020400094a84200118ca5094a0290a50148128ca8310631a5204a420108a5284a528025284a508002114a509485284851a5214a40949020108c6214c620c03184824a4894a40008809481290852902529080094a42009129480094852922520080094852922524080254a4090a52901129004052a520485290a5214840029485225204a401118c419062009290092902521025244a4c420129018c42040120024
  decide +kernel

theorem check_llllllrrrllrlllrl : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).ok :=
  Job.join _ 0 check_llllllrrrllrlllrll check_llllllrrrllrlllrlr

theorem check_llllllrrrllrlllrr : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).r 4).ok := by
  apply Job.checked _ 16 0x2525094204a4292a4804a401024a9224200912549005480254a529000894a420294a3024494a5210002400d2948409481214a5204848000409484a9024294a520010a9004000a52901129085294a42022525011220a5214a52120020294a529005284a528440294a5090052906329425284a529020114a128ca5214a1114a41806410ca529129014a1014a0284a528c652940008005294a4014a0294a00002229425194a5080a509464294a120c0320861125244a409490214a489490294a4044a4894900108040295204852948405480244a429484a5024494802002529224200a5214a42948521000a5214a0294651906949045281222a44528522000204a4890a520485290a42548929004000048018480
  decide +kernel

theorem check_llllllrrrllrlllr : (((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrlllrl check_llllllrrrllrlllrr

theorem check_llllllrrrllrllr : ((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrlrllll : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).l 3).l 0).l 4).l 1).ok := by
  apply Job.checked _ 15 0x14a8410a52802528405280a501461194a1290a50146320845284a520d2228845414a500ca52846528401108a5094a520409114422a0a5014a428022114a129420288a211005420252942229405200a5284a5014a208045280a318ca501485280a428c64108a528025284a508009114422a0a5094a1014a5004a5080a5014832946318845284a5214a40812228845414a12940521463108a5094a5204091144220025414a02948528c621092948409280a501441288022a0a5194a000845280a500122288442a100294a0014a4294631084529401288a5014a00a44028845414a3414401092902521014a0288a200881214a5094a42948142020294a4094a1214a2004422942528405284a508005280a500485288a2294052040529425114a1014a128c65284a3488832942521440094a01090840428405080a081094a429481294202942528825288012940211003
  decide +kernel

theorem check_llllllrrrllrlrlllr : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).l 3).l 0).l 4).r 1).ok := by
  apply Job.checked _ 12 0x52a0a509425194a329460094a3294610084928125004a509465284a5184002884329505280a5004a5280232942528464108a5094a121445108a82948529065290a02940408845284a5080a5214a4080a2100612950529100414a128041108a5014a0094a128885290a52040528045290a50148129485280a4080a5114a209440094a0108604182622520119223200910408405042942528405108052a0a5194a30a0a508802114a128ca2294a0094a500400288430a108084a5094a011445280a5204a50802910804
  decide +kernel

theorem check_llllllrrrllrlrlll : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).l 3).l 0).l 4).ok :=
  Job.join _ 1 check_llllllrrrllrlrllll check_llllllrrrllrlrlllr

theorem check_llllllrrrllrlrllrllll : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).l 3).l 0).r 4).l 1).l 3).l 0).l 4).ok := by
  apply Job.checked _ 11 0x1508094a1290a5214a4094a4204a5080a5284a518ca5094042946528c25284a509463094a429481280811844229405214a029005280a42940520425280a429405200a501485280a408405284a4294022942521445284a2004a2014a5094a508425284a508405284a5084a5094a108005284a329405284212940528005280a408083294a009405114a12940228825290a029485004851002548042
  decide +kernel

end StatePeaks.Proof.PlanarProof.FarRangeTree
