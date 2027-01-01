module

public import PeakReview.PlanarProof.CurveCheck

/-!
FarRange enclosure, leaves 9535 through 14197 of 58247.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.FarRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrrlrrlllllrl : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).l 4).l 1).r 3).l 4).ok := by
  apply Job.checked _ 11 0x25014a4c0081290a52900409481290052948406304c408020420294a42102520498214982630020010a9008a5094a1018c8005041a4a908045118c0310a9118c0004c601122018c0310c6004c431806218c00988031806218c0098c03040630080098c0318014106042023
  decide +kernel

theorem check_llllllrrlrrlllllrr : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).l 4).l 1).r 3).r 4).ok := by
  apply Job.checked _ 16 0x25290052902529004204a5200a529085290252049020025214a4204a5210a5214a42948401001290a52102529085290a5214a42008004080a90092948409490a9184a50986002449485290a52908400294a1198c600469100294a420298c0180c3488a9300c419865114a140d2200485114a5004c600ca501446180a51a520114a329442018c0310612942529401020694852948020110a50080948129205292142509869100a5095220a445488a502441018c118529088a5015222802630069115222a520104a5488452a4a00a442080c608d2908820294a130c694804528522318863100109869484452a445005222a4a910049118c0310c601880084c30112229425194a5084a5488a91044500426405041a5290052948020114a0284a50a442418432a52111522304061840528529008a948045488c1000c331806218c4098c430406304c0004892942010020420263050340d04018c13010341003
  decide +kernel

theorem check_llllllrrlrrlllllr : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).l 4).l 1).r 3).ok :=
  Job.join _ 4 check_llllllrrlrrlllllrl check_llllllrrlrrlllllrr

theorem check_llllllrrlrrllllr : (((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).l 4).r 1).ok := by
  apply Job.checked _ 15 0x94a4014a5200a5204a520084004a4294840948129205290a5244a48100408304c44a4023200949040488a5214c1288c44244620122198c0310610244948529480202a529080661a5290052501426180204a5200a529080a6300661840429485114c62802520ca500066300c4194a32946129485290003180620c2029402081094a40140c063050440c034a5200a5290052948420025214a52009880318c0098c1018804a52009889304c6080c4018c1310c4318c009880004084006442003
  decide +kernel

theorem check_llllllrrlrrlllrl : (((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).l 3).ok := by
  apply Job.checked _ 4 0x84202042004421040210141001
  decide +kernel

theorem check_llllllrrlrrlllrrlll : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).l 3).ok := by
  apply Job.checked _ 12 0x6498014a42631029480c6204c9304063048100129018c40a4c0310c93002630081010c601886300c431880098c0310c601881018c0310c60988131806218c03102031886300c4098c43180620400098c0310c6080c601886300c40048031826310c6084c63040630486310c620420018c6080c601886304c408086300c0310c60188131826218c13100031806218c4098c13100131806218c4098c0310c620406304c6080c60102031806218c031006304c4318000900149521008c601886300c431026304c431826200063182031820318243180630026200263050341064
  decide +kernel

theorem check_llllllrrlrrlllrrllrll : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).l 4).l 1).ok := by
  apply Job.checked _ 14 0x9491292052909523014a14a52000c204a42948529084052940128d294802948526204034a40200529088a5094a1014a0284a3014a01a5214a4814a429490094912920420298c0310c4194a629063098c0310601a445280a328d25488022940519469490a92802910041298c0310c620465284a1018c03182418d29088204a40949029484a9180a50a52418409280a9104a52802518129484024a42630406304830a521114a5004a5080a349806098c03040630083488a5094a1014694a4012a4454940148820118c131820318241a52110404488a501485280252806528065284a0284a1280c6098c1018c020c694a420114a5084a028ca3295222a44111405184a6304c418d290a52100825284a329485080a500ca6304c0310634a4294840229465014a818c69485294902010405284a328ca619425018c018d2948402294a10946529409108a5080a0095031a5204a420104a509405194a0094a140c6948529085290a52108040224a508040
  decide +kernel

theorem check_llllllrrlrrlllrrllrlr : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).l 4).r 1).ok := by
  apply Job.checked _ 14 0x9481294802049523015232a521180054a403294694912949001181220812949029491290252400405284a5094a508400294a008d294802948129204094a401298c41986029429300c4310663106100c05480414a4094a40102529080a501924180a528c09300c4194410252900529225204a480080a5014852846930129018c0004c6300241a440090a229405194a1214a01a521310a63106129426304c4180a6310653180620c203182620c69114a0290a500ca500ca6300c4194a128026300c418c05280a3294052146129423298c1310653180621883098c131065298a418ca5084c60188300d29008a501465194c329860194a028ca3298c0300634a402080252940128cc6018c0098c020ca501465114c33142030c602940521466300c601801318241a520114a5004a32944229425018630048548040
  decide +kernel

theorem check_llllllrrlrrlllrrllrl : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).l 4).ok :=
  Job.join _ 1 check_llllllrrlrrlllrrllrll check_llllllrrlrrlllrrllrlr

theorem check_llllllrrlrrlllrrllrrlll : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).l 1).l 2).ok := by
  apply Job.checked _ 2 0x929420
  decide +kernel

theorem check_llllllrrlrrlllrrllrrllrl : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).l 1).r 2).l 0).ok := by
  apply Job.checked _ 13 0x528ca429465204a5094852902029405214a018ca509405280a3194a029403200a501465280832944229465094a3014a328085280a4014a0290a500c652884129425284a129420284c6098863008329406304c431060298c1310c4298a4180611a445280a6300c4310c62142131806218850806300ca50148529005280a4194a3290a500025280a428c65298c031065098c1310653180620c031a5212a46910044294052142528405280a42940129403194a0294250142500c69484a50a440114a1280a5014632942501425284034a4252852200881
  decide +kernel

theorem check_llllllrrlrrlllrrllrrllrrl : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).l 1).r 2).r 0).l 4).ok := by
  apply Job.checked _ 10 0x5280a329405184a501465280a3080a509465284a3010a50146528083294250142509406304c6080c6010c6018c0204c6098c1018c0218c0310203180630026300c1010634a521008a5214a12802529065284a02952210425284a428405284a028c65318262188531803094c60188300c694852908041
  decide +kernel

theorem check_llllllrrlrrlllrrllrrllrrrl : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).l 1).r 2).r 0).r 4).l 1).ok := by
  apply Job.checked _ 12 0x14a02a445004a508ca5014a1094642940528465284a3200a5014652808329405214a4195222a441114a3194a0290a520c0129405298a431063280c60188620ca5098c031061298c1310a62906018065280a6300c431804318850940018c234a42948402
  decide +kernel

theorem check_llllllrrlrrlllrrllrrllrrrr : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).l 1).r 2).r 0).r 4).r 1).ok := by
  apply Job.checked _ 17 0x52942029425184a5014a3094a5004a3080a5094a1014a029065280a3194a028ca5010a500c20294a0094a128c05280a328c25284a329425180a5014651840429425194a028c05280a028c832942501425094a1025204a4214a429484294852902521084004a4094842948129204053188330ca50986530c0130c09284a0284a0318063008330c2910129025210a5214a4204a48930021019243188131826204c6218c4094c330c20011294840530ca6184c3014c600cc3094c6018862802331823018c6080c6090a619861298c030466180812a4222986530c26194c32986130c053180620cc3094c6098a0098c12840331823018c0310c6218c1004a630066184a6304c5080663006022445284a1280c601883298c0310600812901889304c4024c0310c601026304c431826200c60188620406300c431806204c601886300c408026300c431804298c019861298c031066300602942509405018c01840418d2948402
  decide +kernel

theorem check_llllllrrlrrlllrrllrrllrrr : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).l 1).r 2).r 0).r 4).ok :=
  Job.join _ 1 check_llllllrrlrrlllrrllrrllrrrl check_llllllrrlrrlllrrllrrllrrrr

theorem check_llllllrrlrrlllrrllrrllrr : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).l 1).r 2).r 0).ok :=
  Job.join _ 4 check_llllllrrlrrlllrrllrrllrrl check_llllllrrlrrlllrrllrrllrrr

theorem check_llllllrrlrrlllrrllrrllr : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).l 1).r 2).ok :=
  Job.join _ 0 check_llllllrrlrrlllrrllrrllrl check_llllllrrlrrlllrrllrrllrr

theorem check_llllllrrlrrlllrrllrrll : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).l 1).ok :=
  Job.join _ 2 check_llllllrrlrrlllrrllrrlll check_llllllrrlrrlllrrllrrllr

theorem check_llllllrrlrrlllrrllrrlrl : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).l 2).ok := by
  apply Job.checked _ 1 0x1520
  decide +kernel

theorem check_llllllrrlrrlllrrllrrlrrll : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).r 2).l 1).l 4).ok := by
  apply Job.checked _ 13 0x14a5004a50146029405194a028c0129405194a028c2429405194a020ca5280a12a4294a421018c431881018c031083194a1280a500405294c0310c418ca5094252840129425080a508026304c6010c6018803180630026300863180131804004c6018c0018c031800090634a40229405194a028c05280a32940518025280a32940518485280a329404194a0284c60188631801018c0318043180620026300c60180120c694852908040
  decide +kernel

theorem check_llllllrrlrrlllrrllrrlrrlrl : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).r 2).l 1).r 4).l 0).ok := by
  apply Job.checked _ 13 0x52940128ca509465180a509465194a128c002940519465280a328c04294051946528ca32946518025280a028ca50146528401014a0294012940329405280251808129405194a028c25280a50048329409108a5014a0098c0310a629066184a6300c41986029406300c4194c601883018c031061298c419865284c3094c329861000a6300c4194c62802620c26304c4194a629063294213182620c05280a1318063002630083004c601886310c620026300c4318062040530cc331880298c031066184a501426300600906948043
  decide +kernel

theorem check_llllllrrlrrlllrrllrrlrrlrr : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).r 2).l 1).r 4).r 0).ok := by
  apply Job.checked _ 14 0x5290a5094a4000a5094a128c05280a328c802940528c25290a501461014a4294802948329485280a4014a028c61004a501465280a3094a029405184832a5244a489490202a524194a1094a1000652952049129214a10806329405280200a445284a029401015292252120ca50942129405094a1080a509420294200a5244a521005290a520490294a4014a40949021001290a52900406300c431806200094a4014a4064902031806218c43182008029300c43182031806218c031001200a5009290a5204a421025214a429484014a5200a52900529025210802002529004c948029300804a52102529005260988000489481290188131889300c4080a50186530c261812601886304c4094c32986130c05280c60188330c013182630086304c609006300c6004c6010c6098c10002401520105290a52900409480c44980620406310c60188131886300c408009480c44a429300c4004c601886318013102031806218c131026300c43180620400090634a402
  decide +kernel

theorem check_llllllrrlrrlllrrllrrlrrlr : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).r 2).l 1).r 4).ok :=
  Job.join _ 0 check_llllllrrlrrlllrrllrrlrrlrl check_llllllrrlrrlllrrllrrlrrlrr

theorem check_llllllrrlrrlllrrllrrlrrl : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).r 2).l 1).ok :=
  Job.join _ 4 check_llllllrrlrrlllrrllrrlrrll check_llllllrrlrrlllrrllrrlrrlr

theorem check_llllllrrlrrlllrrllrrlrrrl : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).r 2).r 1).l 4).ok := by
  apply Job.checked _ 13 0x5290a52146029405280a4014a0290612942518d2948029485294802001529014c3014a04980620c2331823014a04a5200a524298a4184033180620ca5280c609883194a128406300c41812900829485290a521000a6300c4198602a4c0195260188309865318262840330c0120d29008a521465280a428c25290a32940519461014a028c65280a1280a5004a5000a50940131806300063180131800098c03180120c6548c40
  decide +kernel

theorem check_llllllrrlrrlllrrllrrlrrrr : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).r 2).r 1).r 4).ok := by
  apply Job.checked _ 14 0x529401294052842029425284a3014a1294802940520c2029425280a3014a028c832a524194a90248309529225240a5242a52418403014a9490694912920405314834a4824880329529024894912920403194a1280a500401488052812922524015294800949083025242a5241812922520225242942008023488a54a48949023194a028425280a129401014a1284000a5214a524081290a52900406304c8024410244048929480294a4014a5210800948129205290a52031020319000a44912521310c60988008009105290252102521310c609880025290052902524080c601886310c6200200906329485284a2014a22944101445280a42940520065284a3294a0094602940519465280a328c002940519465280a328c04094a028ca5014612940519065280a1280a5004a5000a509401318c10a4484890910405121290252920022488084a402488c609886304c4005060a446400c6205220812242529000484052902529000020a4400a1223012231806218c03100131826218c131006304c4318062000120c604a40548c02
  decide +kernel

theorem check_llllllrrlrrlllrrllrrlrrr : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).r 2).r 1).ok :=
  Job.join _ 4 check_llllllrrlrrlllrrllrrlrrrl check_llllllrrlrrlllrrllrrlrrrr

theorem check_llllllrrlrrlllrrllrrlrr : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).r 2).ok :=
  Job.join _ 1 check_llllllrrlrrlllrrllrrlrrl check_llllllrrlrrlllrrllrrlrrr

theorem check_llllllrrlrrlllrrllrrlr : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).r 1).ok :=
  Job.join _ 2 check_llllllrrlrrlllrrllrrlrl check_llllllrrlrrlllrrllrrlrr

theorem check_llllllrrlrrlllrrllrrl : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).l 0).ok :=
  Job.join _ 1 check_llllllrrlrrlllrrllrrll check_llllllrrlrrlllrrllrrlr

theorem check_llllllrrlrrlllrrllrrrl : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).r 0).l 2).ok := by
  apply Job.checked _ 1 0x1521
  decide +kernel

theorem check_llllllrrlrrlllrrllrrrrll : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).r 0).r 2).l 1).l 0).ok := by
  apply Job.checked _ 15 0x14a428ca50146129405194a028c25290a5094a1004a509463001290a5240a5244a4814a48949021015290a52401529225244a48100c094912921129225240a524280a1000234a4854a483014a102524280a0085290a5214a42948420018c4324c101926080800a5214a429481290840032521498010252131820204834a42200ca5214a4094a11a529001214a4090a529090054988308069484452948029483294a1014a028c812948518ca9125292002229425098c0304c6098c608086310a61842031886304c4018c6080c60102418c014a521088a5214a0094a129425180a509464014a028ca501069485290a521080a9481290812902524014a901883080694a420294204940500429484c60188031806300811a4404a5200a5214a421025204a481294a13188319860294c601883198c018404194a429405204a508ca62a4044a485284201a4a0280a1098c4498013182418d2949022294851952211465290a328d292252400825284a131806218c0098c120c600a52908444
  decide +kernel

theorem check_llllllrrlrrlllrrllrrrrlr : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).r 0).r 2).l 1).r 0).ok := by
  apply Job.checked _ 9 0x948529015230252548c80081294a409080014a48949029484a9180a50a5290006102524484a91a4254a4232a52018409100244a422
  decide +kernel

theorem check_llllllrrlrrlllrrllrrrrl : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).r 0).r 2).l 1).ok :=
  Job.join _ 0 check_llllllrrlrrlllrrllrrrrll check_llllllrrlrrlllrrllrrrrlr

theorem check_llllllrrlrrlllrrllrrrrr : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).r 0).r 2).r 1).ok := by
  apply Job.checked _ 14 0x94852922524081290a5244a481011290a5244a524004094a4814a520025244a480080814a42229409490654a483094a34a42948529200032a524194a34a4894812408c01014a0284a5214a428c204a42948409481290852902489491292042000c85280a5184a5094a3094a329425184004a521025244a520004294852922521490204a42949129204044a489485292002949129225240812922524225244a489480800840102529080432940528c25280a329465284a30040948129484014a42949129204094a4014a5200a5214a5200840008129025214a52408009481290a5214a40948420000244a521008640a52920440
  decide +kernel

theorem check_llllllrrlrrlllrrllrrrr : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).r 0).r 2).ok :=
  Job.join _ 1 check_llllllrrlrrlllrrllrrrrl check_llllllrrlrrlllrrllrrrrr

theorem check_llllllrrlrrlllrrllrrr : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).r 0).ok :=
  Job.join _ 2 check_llllllrrlrrlllrrllrrrl check_llllllrrlrrlllrrllrrrr

theorem check_llllllrrlrrlllrrllrr : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).r 4).ok :=
  Job.join _ 0 check_llllllrrlrrlllrrllrrl check_llllllrrlrrlllrrllrrr

theorem check_llllllrrlrrlllrrllr : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).r 3).ok :=
  Job.join _ 4 check_llllllrrlrrlllrrllrl check_llllllrrlrrlllrrllrr

theorem check_llllllrrlrrlllrrll : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).l 1).ok :=
  Job.join _ 3 check_llllllrrlrrlllrrlll check_llllllrrlrrlllrrllr

theorem check_llllllrrlrrlllrrlrl : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).l 2).ok := by
  apply Job.checked _ 3 0x25214a48949020
  decide +kernel

theorem check_llllllrrlrrlllrrlrrl : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).l 4).ok := by
  apply Job.checked _ 14 0x949129484014a409225244a4810a5244a40920529024894912901021000a5018c6085221a129008a848861014a01152921803488a54a40600c69104a229448488a5004691002840529008c631029119004a402004a900866400a6185222a12218122294051a529004a6094402a122180a21850511809304c431820094a010c804a4294a4200a52920529484054a48348c204a4294a401025212a46029409490610040948529480214a42948529080294912948401294291952900c21000894a420114a1284a5080a5014a3080a50944528069101290a529004064244102448488c8024410244329425284a3014a1194a028ca5010a3025214a4814a429484c4081080a445114a03188330c20318c00a446488053180620cc600c2029402184a5094252840529401014a029403018c1310c601880194a0294232940518126018c0098c0218c131003090014a5210a4c031821018c1318c008406318013182040c83
  decide +kernel

theorem check_llllllrrlrrlllrrlrrrlll : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).r 4).l 1).l 0).l 3).ok := by
  apply Job.checked _ 7 0x948126004c609109121220812249826218c131006304c431826200013182630006304c600024
  decide +kernel

theorem check_llllllrrlrrlllrrlrrrllrl : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).r 4).l 1).l 0).r 3).l 1).ok := by
  apply Job.checked _ 14 0x5280a329405184a5214a029420094a128c6029425114a500405114a128ca2294452882028825284a329425180604a4294a4810252430129218c400522025214a48949020299001a06948049115292212200d0910d220802948529080c60252430029101290a5244a481014c608cc3299001a069480414a402004894a401114c6018882912520823488a6300c620522180a641129008a830469114a100469114a02840142520114483052202129008c6001080a52042440105290082300d2948002294a0094a1294a008005280a500465288a0288a521465290a3004a50148302529080c940029101290a52920409490c04202948041488014a5200a0c14880948529081280252430029100244a42242520121223200910429120c1488a50986530c01018c1301222a12230122198c0184801a52900044
  decide +kernel

theorem check_llllllrrlrrlllrrlrrrllrr : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).r 4).l 1).l 0).r 3).r 1).ok := by
  apply Job.checked _ 11 0x5284a5184a521465290a3080a5094652940229403094a5004404a42949029491290a52400406400c44a482324c00a0c1225241052202129208c820109480484a402098c141824005290a5210080329425094a1014a3294051840528ca2294051944102520491290a52400509120c148829100c6018c600429121223200910400191292252049002
  decide +kernel

theorem check_llllllrrlrrlllrrlrrrllr : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).r 4).l 1).l 0).r 3).ok :=
  Job.join _ 1 check_llllllrrlrrlllrrlrrrllrl check_llllllrrlrrlllrrlrrrllrr

theorem check_llllllrrlrrlllrrlrrrll : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).r 4).l 1).l 0).ok :=
  Job.join _ 3 check_llllllrrlrrlllrrlrrrlll check_llllllrrlrrlllrrlrrrllr

theorem check_llllllrrlrrlllrrlrrrlr : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).r 4).l 1).r 0).ok := by
  apply Job.checked _ 10 0x25244a52400529484094a42020529225240a5214a481294291952900c291800948529080a9490691a52129429180261808949125024612a4654a4030952908ca9490610012922529080252852920ca91952908c01011294a48101929004830812948402
  decide +kernel

theorem check_llllllrrlrrlllrrlrrrl : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).r 4).l 1).ok :=
  Job.join _ 0 check_llllllrrlrrlllrrlrrrll check_llllllrrlrrlllrrlrrrlr

theorem check_llllllrrlrrlllrrlrrrr : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).r 4).r 1).ok := by
  apply Job.checked _ 13 0x94a4204a524005290a5244a481025214a48949020225214a521025204a404081290a521491294840101029484402a1012a402194a61a4464012200c2630126018811a529004452812601889490c6200233250008d29008853200820d034a48948124008a53140520c68410694912902480104054a489490232a485014a0084a5014a0094a5010204a489481290802630508224414880329425114a0284a508066400c6218014a520088602952920d29224a00846542443488a501421014a0288a509405094a100c0830522318c008122419000a520100640a5214a4894902012129009060a44848801488c601886300c409060
  decide +kernel

theorem check_llllllrrlrrlllrrlrrr : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).r 4).ok :=
  Job.join _ 1 check_llllllrrlrrlllrrlrrrl check_llllllrrlrrlllrrlrrrr

theorem check_llllllrrlrrlllrrlrr : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).r 2).ok :=
  Job.join _ 4 check_llllllrrlrrlllrrlrrl check_llllllrrlrrlllrrlrrr

theorem check_llllllrrlrrlllrrlr : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).r 1).ok :=
  Job.join _ 2 check_llllllrrlrrlllrrlrl check_llllllrrlrrlllrrlrr

theorem check_llllllrrlrrlllrrl : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).l 0).ok :=
  Job.join _ 1 check_llllllrrlrrlllrrll check_llllllrrlrrlllrrlr

theorem check_llllllrrlrrlllrrr : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).r 0).ok := by
  apply Job.checked _ 12 0x252140d290a5210812948029485290a52100409484a900529480294842948529205290a5214840100029304c60a0614a520098c608103090604a5200a4a149429484000a1011a529081290a5244a48100529480294a4204a4894a40008409491290052922529080294912920529480894a404084000a4414a4094a420098c131886310204208308c04
  decide +kernel

theorem check_llllllrrlrrlllrr : (((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).r 3).ok :=
  Job.join _ 0 check_llllllrrlrrlllrrl check_llllllrrlrrlllrrr

theorem check_llllllrrlrrlllr : ((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).r 4).ok :=
  Job.join _ 3 check_llllllrrlrrlllrl check_llllllrrlrrlllrr

theorem check_llllllrrlrrllr : (((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).r 0).ok := by
  apply Job.checked _ 8 0x2101420882252140d03295200206818400420284208822104201082210409004
  decide +kernel

theorem check_llllllrrlrrlrll : ((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).r 1).l 0).l 4).ok := by
  apply Job.checked _ 13 0x94a4202a4294a401005290a0a202529081080a440094494852949020319040a4404a4294912902481018c1311080a446304014a402004a5008202a4063050402069484c6081034200408ca948009301080a441288094a4204a408288093008948129081064002910029100284046442023
  decide +kernel

end StatePeaks.Proof.PlanarProof.FarRangeTree
